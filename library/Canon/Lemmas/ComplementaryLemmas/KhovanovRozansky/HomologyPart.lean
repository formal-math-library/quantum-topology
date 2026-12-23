import Canon.Topology.Knot.KhovanovRozansky.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The homology of a complex of graded factorizations, one degree at a time

An element of the module of a complex of graded factorizations has a part in each cohomological
degree, parity and internal degree, and both differentials respect the parts. So an element of
fixed degrees that is a boundary is the boundary of an element of fixed degrees. This gives the
dimension of the homology in fixed degrees when it has one generator.

## Main definitions

* `ComplementaryLemmas.FactorizationComplex.part`: the part of an element in given degrees.

## Main results

* `ComplementaryLemmas.FactorizationComplex.nonempty_homologyPiece_equiv`: the homology in fixed degrees of
  a complex whose homology there has one generator.
* `ComplementaryLemmas.FactorizationComplex.subsingleton_homologyPiece`: a criterion for it to vanish.
* `ComplementaryLemmas.FactorizationComplex.nonempty_homologyPiece_equiv_of_reindex`: the homology does not
  depend on the names of the basis vectors.
-/

universe u

namespace ComplementaryLemmas.FactorizationComplex

section Part

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜] {δ : ℤ} {w : R} (C : FactorizationComplex 𝒜 δ w)

/-- The part of an element in the cohomological degree `h`, the parity `s` and the internal
degree `m`. -/
def part (h : ℤ) (s : ZMod 2) (m : ℤ) (u : C.ι → R) : C.ι → R :=
  fun b => if C.hdeg b = h ∧ C.parity b = s then GradedRing.proj 𝒜 (m - C.deg b) (u b) else 0

variable {h : ℤ} {s : ZMod 2} {m : ℤ}

theorem part_mem (u : C.ι → R) : part C h s m u ∈ C.gradedPart h s m := by
  refine Submodule.mem_pi.2 fun b _ => ?_
  rw [part]
  split_ifs
  · exact SetLike.coe_mem _
  · exact zero_mem _

variable {C}

theorem part_of_mem {u : C.ι → R} (hu : u ∈ C.gradedPart h s m) : part C h s m u = u := by
  funext b
  have hb := Submodule.mem_pi.1 hu b (Set.mem_univ b)
  rw [part]
  split_ifs at hb ⊢
  · exact DirectSum.decompose_of_mem_same _ hb
  · exact ((Submodule.mem_bot k).1 hb).symm

theorem part_add (u v : C.ι → R) : part C h s m (u + v) = part C h s m u + part C h s m v := by
  funext b
  rw [Pi.add_apply, part, part, part, Pi.add_apply]
  split_ifs
  · exact map_add _ _ _
  · exact (add_zero 0).symm

theorem part_smul {c : ℤ} {g : C.ι → R} (hg : g ∈ C.gradedPart h s c) (r : R) :
    part C h s m (r • g) = GradedRing.proj 𝒜 (m - c) r • g := by
  funext b
  have hb := Submodule.mem_pi.1 hg b (Set.mem_univ b)
  rw [part]
  split_ifs at hb ⊢
  · have := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (i := m - c) (a := r) hb
    rw [sub_add_sub_cancel] at this
    exact this
  · rw [Pi.smul_apply, (Submodule.mem_bot k).1 hb, smul_zero]

/-- The parts of the image of an element under a homogeneous matrix. -/
theorem part_toLin' {A : Matrix C.ι C.ι R} {a c : ℤ} {e : ZMod 2}
    (h₀ : ∀ i j, C.hdeg i ≠ C.hdeg j + a ∨ C.parity i ≠ C.parity j + e → A i j = 0)
    (h₁ : ∀ i j, A i j ∈ 𝒜 (C.deg j - C.deg i + c)) (u : C.ι → R) :
    part C (h + a) (s + e) (m + c) (Matrix.toLin' A u) = Matrix.toLin' A (part C h s m u) := by
  funext b
  rw [part, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct]
  split_ifs with hb
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [part]
    split_ifs with hi
    · have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (j := m - C.deg i) (b := u i) (h₁ b i)
      rw [show C.deg i - C.deg b + c + (m - C.deg i) = m + c - C.deg b by ring] at this
      exact this
    · rw [h₀ b i (by
        by_contra hn
        rw [not_or, not_not, not_not] at hn
        exact hi ⟨by rw [hn.1] at hb; exact add_right_cancel hb.1,
          by rw [hn.2] at hb; exact add_right_cancel hb.2⟩), zero_mul, map_zero, zero_mul]
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [part]
    split_ifs with hi
    · rw [h₀ b i (by
        by_contra hn
        rw [not_or, not_not, not_not] at hn
        exact hb ⟨by rw [hn.1, hi.1], by rw [hn.2, hi.2]⟩), zero_mul]
    · rw [mul_zero]

/-- The differential `d` of the factorizations respects the parts. -/
theorem part_d (u : C.ι → R) :
    part C h s m (Matrix.toLin' C.d u) = Matrix.toLin' C.d (part C h (s + 1) (m - δ) u) := by
  have := part_toLin' (C := C) (A := C.d) (a := 0) (c := δ) (e := 1) (h := h) (s := s + 1)
    (m := m - δ) (fun i j h => h.elim (fun h => C.d_hdeg i j (by rwa [add_zero] at h))
      (C.d_odd i j)) C.d_mem u
  rwa [add_zero, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero, sub_add_cancel] at this

/-- The differential `D` of the complex respects the parts. -/
theorem part_D (u : C.ι → R) :
    part C (h + 1) s m (Matrix.toLin' C.D u) = Matrix.toLin' C.D (part C h s m u) := by
  have := part_toLin' (C := C) (A := C.D) (a := 1) (c := 0) (e := 0) (h := h) (s := s) (m := m)
    (fun i j h => C.D_eq_zero i j (by rwa [add_zero] at h)) (fun i j => by
      rw [add_zero]
      exact C.D_mem i j) u
  rwa [add_zero, add_zero] at this

/-- The parts of a cycle of `d` are cycles of `d`. -/
theorem d_part_eq_zero {v : C.ι → R} (hv : Matrix.toLin' C.d v = 0) :
    Matrix.toLin' C.d (part C h s m v) = 0 := by
  have e := part_d (C := C) (h := h) (s := s + 1) (m := m + δ) v
  rw [hv, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero, add_sub_cancel_right] at e
  rw [← e]
  funext b
  rw [part]
  split_ifs
  · exact map_zero _
  · rfl

variable {i : ℤ} {e : ZMod 2} {j : ℤ}

/-- An element of fixed degrees that is a sum of boundaries is one of boundaries of elements of
fixed degrees. -/
theorem mem_boundaries {x u v : C.ι → R} (hx : x ∈ C.gradedPart i e j)
    (hv : Matrix.toLin' C.d v = 0) (h : x = Matrix.toLin' C.d u + Matrix.toLin' C.D v) :
    x ∈ (C.gradedPart i (e + 1) (j - δ)).map ((Matrix.toLin' C.d).restrictScalars k) ⊔
      (C.gradedPart (i - 1) e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k)).map
        ((Matrix.toLin' C.D).restrictScalars k) := by
  have e₁ := part_D (C := C) (h := i - 1) (s := e) (m := j) v
  rw [sub_add_cancel] at e₁
  rw [← part_of_mem hx, h, part_add, part_d, e₁]
  exact Submodule.add_mem_sup ⟨_, part_mem C u, rfl⟩ ⟨_, ⟨part_mem C v, d_part_eq_zero hv⟩, rfl⟩

/-- An element of fixed degrees that is a boundary of `d` is one of an element of fixed degrees. -/
theorem mem_map_d {x u : C.ι → R} (hx : x ∈ C.gradedPart i e j) (h : x = Matrix.toLin' C.d u) :
    x ∈ (C.gradedPart i (e + 1) (j - δ)).map ((Matrix.toLin' C.d).restrictScalars k) := by
  rw [← part_of_mem hx, h, part_d]
  exact ⟨_, part_mem C u, rfl⟩

/-- The differential `D` raises the cohomological degree by one and keeps the other degrees. -/
theorem D_mem_gradedPart {x : C.ι → R} (hx : x ∈ C.gradedPart i e j) :
    Matrix.toLin' C.D x ∈ C.gradedPart (i + 1) e j := by
  rw [← part_of_mem hx, ← part_D]
  exact part_mem C _

/-- The homology in fixed degrees vanishes if every cycle there is a boundary, degrees apart. The
functions `d'` and `D'` are the two differentials. -/
theorem subsingleton_homologyPiece {d' D' : (C.ι → R) → C.ι → R}
    (hd : ∀ u, Matrix.toLin' C.d u = d' u) (hD : ∀ u, Matrix.toLin' C.D u = D' u)
    (H : ∀ x ∈ C.gradedPart i e j, d' x = 0 → (∃ u, D' x = d' u) →
      ∃ u v, d' v = 0 ∧ x = d' u + D' v) : Subsingleton (C.homologyPiece i e j) := by
  obtain rfl : (fun u => Matrix.toLin' C.d u) = d' := funext hd
  obtain rfl : (fun u => Matrix.toLin' C.D u) = D' := funext hD
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  rintro ⟨x, ⟨hx, hdx⟩, ⟨u, -, hu⟩⟩
  obtain ⟨u', v, hv, hx'⟩ := H x hx hdx ⟨u, hu.symm⟩
  exact mem_boundaries hx hv hx'

/-- A subquotient that is the image of a module. -/
theorem nonempty_quotient_equiv {P V : Type*} [AddCommGroup P] [Module k P] [AddCommGroup V]
    [Module k V] {S T : Submodule k V} {K : Submodule k P} (φ : P →ₗ[k] V) (hφ : ∀ p, φ p ∈ S)
    (hK : ∀ p, p ∈ K ↔ φ p ∈ T) (h : ∀ x ∈ S, ∃ p, x - φ p ∈ T) :
    Nonempty ((P ⧸ K) ≃ₗ[k] (↥S ⧸ T.comap S.subtype)) := by
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (LinearMap.quotKerEquivOfSurjective
    ((T.comap S.subtype).mkQ.comp (φ.codRestrict S hφ)) ?_)⟩
  · ext p
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hK p
  · intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨p, hp⟩ := h x hx
    refine ⟨p, ((Submodule.Quotient.eq (T.comap S.subtype)).2 ?_).symm⟩
    exact hp

/-- The homology in fixed degrees of a complex whose homology in the same cohomological degree and
parity has one generator `g`, of the internal degree `c`, with the relations `I`: it is the piece of
`R ⧸ I` of the degree `j - c`. -/
theorem nonempty_homologyPiece_equiv {c : ℤ} {g : C.ι → R} (hg : g ∈ C.gradedPart i e c)
    (hdg : Matrix.toLin' C.d g = 0) (hDg : ∃ u, Matrix.toLin' C.D g = Matrix.toLin' C.d u)
    (I : Ideal R) (hI : ∀ r : R, (∃ u v, Matrix.toLin' C.d v = 0 ∧
      r • g = Matrix.toLin' C.d u + Matrix.toLin' C.D v) ↔ r ∈ I)
    (H : ∀ x ∈ C.gradedPart i e j, Matrix.toLin' C.d x = 0 →
      (∃ u, Matrix.toLin' C.D x = Matrix.toLin' C.d u) → ∃ (r : R) (u v : C.ι → R),
        Matrix.toLin' C.d v = 0 ∧ x = r • g + (Matrix.toLin' C.d u + Matrix.toLin' C.D v)) :
    Nonempty ((𝒜 (j - c) ⧸ (I.restrictScalars k).comap (𝒜 (j - c)).subtype) ≃ₗ[k]
      C.homologyPiece i e j) := by
  obtain ⟨u₀, hu₀⟩ := hDg
  have hmem : ∀ r ∈ 𝒜 (j - c), r • g ∈ C.gradedPart i e j := by
    intro r hr
    refine Submodule.mem_pi.2 fun b _ => ?_
    have hb := Submodule.mem_pi.1 hg b (Set.mem_univ b)
    split_ifs at hb ⊢
    · have := SetLike.GradedMul.mul_mem hr hb
      rwa [sub_add_sub_cancel] at this
    · rw [Pi.smul_apply, (Submodule.mem_bot k).1 hb, smul_zero]
      exact zero_mem _
  refine nonempty_quotient_equiv
    (((LinearMap.toSpanSingleton R (C.ι → R) g).restrictScalars k).comp (𝒜 (j - c)).subtype)
    (fun r => ⟨⟨hmem r.1 r.2, ?_⟩, mem_map_d (D_mem_gradedPart (hmem r.1 r.2)) (u := r.1 • u₀) ?_⟩)
    (fun r => (hI r.1).symm.trans ⟨?_, ?_⟩) fun x hx => ?_
  · change Matrix.toLin' C.d (r.1 • g) = 0
    rw [map_smul, hdg, smul_zero]
  · change Matrix.toLin' C.D (r.1 • g) = Matrix.toLin' C.d (r.1 • u₀)
    rw [map_smul, map_smul, hu₀]
  · rintro ⟨u, v, hv, h⟩
    exact mem_boundaries (hmem r.1 r.2) hv h
  · intro h
    obtain ⟨_, ⟨u, -, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.1 h
    exact ⟨u, v, hv.2, huv.symm⟩
  · obtain ⟨⟨hx, hdx⟩, u, -, hu⟩ := hx
    obtain ⟨r, u', v, hv, h⟩ := H x hx hdx ⟨u, hu.symm⟩
    refine ⟨⟨GradedRing.proj 𝒜 (j - c) r, SetLike.coe_mem _⟩, ?_⟩
    have e₁ : x - GradedRing.proj 𝒜 (j - c) r • g =
        Matrix.toLin' C.d (part C i (e + 1) (j - δ) u') +
          Matrix.toLin' C.D (part C (i - 1) e j v) := by
      have e₂ := part_D (C := C) (h := i - 1) (s := e) (m := j) v
      rw [sub_add_cancel] at e₂
      rw [sub_eq_iff_eq_add', ← part_of_mem hx, h, part_add, part_smul hg, part_add, part_d, e₂]
    exact mem_boundaries (sub_mem hx (hmem _ (SetLike.coe_mem _))) (d_part_eq_zero hv) e₁

/-- The dimension of the homology in fixed degrees of a complex whose homology has one generator,
where the functions `d'` and `D'` are its two differentials. -/
theorem finrank_homologyPiece {d' D' : (C.ι → R) → C.ι → R} (hd : ∀ u, Matrix.toLin' C.d u = d' u)
    (hD : ∀ u, Matrix.toLin' C.D u = D' u) {c : ℤ} {g : C.ι → R} (hg : g ∈ C.gradedPart i e c)
    (hdg : d' g = 0) (hDg : ∃ u, D' g = d' u) (I : Ideal R)
    (hI : ∀ r : R, (∃ u v, d' v = 0 ∧ r • g = d' u + D' v) ↔ r ∈ I)
    (H : ∀ x ∈ C.gradedPart i e j, d' x = 0 → (∃ u, D' x = d' u) → ∃ (r : R) (u v : C.ι → R),
      d' v = 0 ∧ x = r • g + (d' u + D' v)) :
    Module.finrank k (C.homologyPiece i e j) =
      Module.finrank k (𝒜 (j - c) ⧸ (I.restrictScalars k).comap (𝒜 (j - c)).subtype) := by
  obtain rfl : (fun u => Matrix.toLin' C.d u) = d' := funext hd
  obtain rfl : (fun u => Matrix.toLin' C.D u) = D' := funext hD
  exact (nonempty_homologyPiece_equiv hg hdg hDg I hI H).elim fun f => f.finrank_eq.symm

end Part

section Reindex

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  {δ : ℤ} {w w' : R}

/-- Images of corresponding submodules under corresponding maps correspond. -/
theorem mem_map_iff_of_equiv {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (φ : V ≃ₗ[k] V') {p : Submodule k V} {p' : Submodule k V'} {A : V →ₗ[k] V}
    {A' : V' →ₗ[k] V'} (hp : ∀ x, φ x ∈ p' ↔ x ∈ p) (hA : ∀ x, A' (φ x) = φ (A x)) (x : V) :
    φ x ∈ p'.map A' ↔ x ∈ p.map A := by
  constructor
  · rintro ⟨y, hy, hx⟩
    refine ⟨φ.symm y, (hp _).1 (by rwa [φ.apply_symm_apply]), φ.injective ?_⟩
    rw [← hA, φ.apply_symm_apply, hx]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨φ y, (hp y).2 hy, hA y⟩

/-- The homology of a complex of factorizations does not depend on the names of the basis
vectors. -/
theorem nonempty_homologyPiece_equiv_of_reindex {C : FactorizationComplex 𝒜 δ w}
    {C' : FactorizationComplex 𝒜 δ w'} (f : C'.ι ≃ C.ι)
    (hh : ∀ a, C'.hdeg a = C.hdeg (f a)) (hp : ∀ a, C'.parity a = C.parity (f a))
    (hm : ∀ a, C'.deg a = C.deg (f a)) (hd : ∀ a b, C'.d a b = C.d (f a) (f b))
    (hD : ∀ a b, C'.D a b = C.D (f a) (f b)) (i : ℤ) (e : ZMod 2) (j : ℤ) :
    Nonempty (C.homologyPiece i e j ≃ₗ[k] C'.homologyPiece i e j) := by
  let φ : (C.ι → R) ≃ₗ[k] (C'.ι → R) := LinearEquiv.funCongrLeft k R f
  have hφ : ∀ {h s m} x, φ x ∈ C'.gradedPart h s m ↔ x ∈ C.gradedPart h s m := by
    intro h s m x
    rw [FactorizationComplex.gradedPart, FactorizationComplex.gradedPart, Submodule.mem_pi,
      Submodule.mem_pi]
    refine Iff.trans (forall_congr' fun a => ?_) f.surjective.forall.symm
    rw [hh, hp, hm]
    rfl
  have hφA : ∀ {A : Matrix C.ι C.ι R} {A' : Matrix C'.ι C'.ι R}
      (_ : ∀ a b, A' a b = A (f a) (f b)) x,
      (Matrix.toLin' A').restrictScalars k (φ x) = φ ((Matrix.toLin' A).restrictScalars k x) := by
    intro A A' hA x
    funext a
    change (A'.mulVec fun b => x (f b)) a = A.mulVec x (f a)
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Fintype.sum_equiv f _ _ fun b => by rw [hA]
  have hker : ∀ x, φ x ∈ LinearMap.ker ((Matrix.toLin' C'.d).restrictScalars k) ↔
      x ∈ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k) := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hφA hd, LinearEquiv.map_eq_zero_iff]
  have hS : ∀ x, φ x ∈ C'.gradedPart i e j ⊓
        LinearMap.ker ((Matrix.toLin' C'.d).restrictScalars k) ⊓
        ((C'.gradedPart (i + 1) (e + 1) (j - δ)).map
          ((Matrix.toLin' C'.d).restrictScalars k)).comap
          ((Matrix.toLin' C'.D).restrictScalars k) ↔
      x ∈ C.gradedPart i e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k) ⊓
        ((C.gradedPart (i + 1) (e + 1) (j - δ)).map
          ((Matrix.toLin' C.d).restrictScalars k)).comap
          ((Matrix.toLin' C.D).restrictScalars k) := by
    intro x
    refine and_congr (and_congr (hφ x) (hker x)) ?_
    have h := mem_map_iff_of_equiv φ (hφ (h := i + 1) (s := e + 1) (m := j - δ)) (hφA hd)
      ((Matrix.toLin' C.D).restrictScalars k x)
    rw [← hφA hD] at h
    exact h
  have hT : ∀ x, φ x ∈ (C'.gradedPart i (e + 1) (j - δ)).map
        ((Matrix.toLin' C'.d).restrictScalars k) ⊔
        (C'.gradedPart (i - 1) e j ⊓ LinearMap.ker ((Matrix.toLin' C'.d).restrictScalars k)).map
          ((Matrix.toLin' C'.D).restrictScalars k) ↔
      x ∈ (C.gradedPart i (e + 1) (j - δ)).map ((Matrix.toLin' C.d).restrictScalars k) ⊔
        (C.gradedPart (i - 1) e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k)).map
          ((Matrix.toLin' C.D).restrictScalars k) := by
    intro x
    have h₁ := mem_map_iff_of_equiv φ (hφ (h := i) (s := e + 1) (m := j - δ)) (hφA hd)
    have h₂ := mem_map_iff_of_equiv φ (p := C.gradedPart (i - 1) e j ⊓
      LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k)) (p' := C'.gradedPart (i - 1) e j ⊓
      LinearMap.ker ((Matrix.toLin' C'.d).restrictScalars k))
      (fun x => and_congr (hφ x) (hker x)) (hφA hD)
    rw [Submodule.mem_sup, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, h⟩
      refine ⟨φ.symm y, (h₁ _).1 (by rwa [φ.apply_symm_apply]), φ.symm z,
        (h₂ _).1 (by rwa [φ.apply_symm_apply]), φ.injective ?_⟩
      rw [map_add, φ.apply_symm_apply, φ.apply_symm_apply, h]
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨φ y, (h₁ y).2 hy, φ z, (h₂ z).2 hz, (map_add φ y z).symm⟩
  refine nonempty_quotient_equiv (φ.toLinearMap.comp (Submodule.subtype _))
    (fun x => (hS x.1).2 x.2) (fun x => (hT x.1).symm) fun x hx => ?_
  refine ⟨⟨φ.symm x, (hS _).1 (by rwa [φ.apply_symm_apply])⟩, ?_⟩
  change x - φ (φ.symm x) ∈ _
  rw [φ.apply_symm_apply, sub_self]
  exact zero_mem _

/-- The homology of a tensor product with a single factor is that of the factor. -/
theorem nonempty_tensorList_homologyPiece_equiv {ι : Type} {w : ι → R} [SetLike.GradedMonoid 𝒜]
    (M : ∀ a, FactorizationComplex 𝒜 δ (w a)) (a : ι) (i : ℤ) (e : ZMod 2) (j : ℤ) :
    Nonempty ((M a).homologyPiece i e j ≃ₗ[k]
      (FactorizationComplex.tensorList w M [a]).homologyPiece i e j) := by
  refine nonempty_homologyPiece_equiv_of_reindex (Equiv.prodUnique (M a).ι Unit)
    (fun b => add_zero _) (fun b => add_zero _) (fun b => add_zero _) (fun b c => ?_)
    (fun b c => ?_) i e j
  · change (M a).d b.1 c.1 * (1 : Matrix Unit Unit R) () () + (M a).sign b.1 c.1 * 0 = _
    rw [Matrix.one_apply_eq, mul_one, mul_zero, add_zero]
    rfl
  · change (M a).D b.1 c.1 * (1 : Matrix Unit Unit R) () () + (M a).hsign b.1 c.1 * 0 = _
    rw [Matrix.one_apply_eq, mul_one, mul_zero, add_zero]
    rfl

/-- The dimension of a product whose second factor vanishes. -/
theorem finrank_prod_of_subsingleton {V W V' W' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (hW : Subsingleton W) (hV : Nonempty (V ≃ₗ[k] V')) (hW' : Nonempty (W ≃ₗ[k] W')) :
    Module.finrank k (V' × W') = Module.finrank k V := by
  obtain ⟨f⟩ := hV
  obtain ⟨g⟩ := hW'
  let _ : Unique W := uniqueOfSubsingleton 0
  exact ((f.prodCongr g).symm.trans LinearEquiv.prodUnique).finrank_eq

end Reindex

end ComplementaryLemmas.FactorizationComplex
