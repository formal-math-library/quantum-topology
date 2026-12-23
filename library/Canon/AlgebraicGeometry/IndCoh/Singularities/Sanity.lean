import Canon.AlgebraicGeometry.IndCoh.Singularities
import Canon.Lemmas.ComplementaryLemmas.IndCoh.AffineSpace
import Canon.Lemmas.PDG.Derived.Compact
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

universe u w w'

open CategoryTheory Limits MvPolynomial DirectSum

namespace AlgebraicGeometry.QuasiSmooth

section Sing

variable {k : Type u} [Field k]

/-- A `k`-point `v = (x, ξ)` of `𝔸^σ × 𝔸^τ` with `f(x) = 0` and `ξ ∘ df_x = 0` is a
`k`-point of `Sing(Z)`: evaluation at `v` as a ring map `𝒪(Sing Z) → k`. -/
noncomputable def evalPoint {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k)
    (v : σ ⊕ τ → k) (hf : ∀ j, aeval (v ∘ Sum.inl) (f j) = 0)
    (hJ : ∀ i, ∑ j, aeval (v ∘ Sum.inl) (pderiv i (f j)) * v (Sum.inr j) = 0) :
    SingRing f →+* k :=
  Ideal.Quotient.lift _ (aeval v).toRingHom fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (aeval v).toRingHom)).mpr ?_ ha
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change aeval v (rename Sum.inl (f j)) = 0
      rw [aeval_rename]
      exact hf j
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change aeval v (∑ j, rename Sum.inl (pderiv i (f j)) * X (Sum.inr j)) = 0
      simp only [map_sum, map_mul, aeval_rename, aeval_X]
      exact hJ i

/-- `evalPoint` on the class of a polynomial is evaluation at `v`. -/
theorem evalPoint_algebraMap {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k)
    (v : σ ⊕ τ → k) (hf : ∀ j, aeval (v ∘ Sum.inl) (f j) = 0)
    (hJ : ∀ i, ∑ j, aeval (v ∘ Sum.inl) (pderiv i (f j)) * v (Sum.inr j) = 0)
    (p : MvPolynomial (σ ⊕ τ) k) :
    evalPoint f v hf hJ (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p) = aeval v p :=
  rfl

/-- The point of `Sing(Z)` cut out by `evalPoint`, the kernel of evaluation at `v`. -/
noncomputable def evalPrime {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k)
    (v : σ ⊕ τ → k) (hf : ∀ j, aeval (v ∘ Sum.inl) (f j) = 0)
    (hJ : ∀ i, ∑ j, aeval (v ∘ Sum.inl) (pderiv i (f j)) * v (Sum.inr j) = 0) :
    PrimeSpectrum (SingRing f) :=
  ⟨RingHom.ker (evalPoint f v hf hJ), RingHom.ker_isPrime _⟩

/-- The class of `p` vanishes at `evalPrime f v` exactly when `p(v) = 0`. -/
theorem algebraMap_mem_evalPrime_iff {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k)
    (v : σ ⊕ τ → k) (hf : ∀ j, aeval (v ∘ Sum.inl) (f j) = 0)
    (hJ : ∀ i, ∑ j, aeval (v ∘ Sum.inl) (pderiv i (f j)) * v (Sum.inr j) = 0)
    (p : MvPolynomial (σ ⊕ τ) k) :
    algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p ∈ (evalPrime f v hf hJ).asIdeal ↔
      aeval v p = 0 := by
  change _ ∈ RingHom.ker _ ↔ _
  rw [RingHom.mem_ker, evalPoint_algebraMap]

/-- The derived self-intersection `{0} ×^L_{𝔸¹} {0}`, the zero function on `𝔸⁰`. -/
noncomputable abbrev selfIntersection : Unit → MvPolynomial Empty k := fun _ => 0

/-- The smooth point `{x = 0} ⊆ 𝔸¹`. -/
noncomputable abbrev smoothPoint : Unit → MvPolynomial Unit k := fun _ => X ()

/-- The fat point `{x² = 0} ⊆ 𝔸¹`, `Z = Spec k[x]/(x²)`. -/
noncomputable abbrev fatPoint : Unit → MvPolynomial Unit k := fun _ => X () ^ 2

/-- `Sing({0} ×^L_{𝔸¹} {0}) = 𝔸¹` is not its zero section (the point `ξ = 1`). -/
theorem zeroSection_ne_univ_selfIntersection :
    zeroSection (selfIntersection (k := k)) ≠ Set.univ := by
  intro h
  have hp : evalPrime (selfIntersection (k := k)) (Sum.elim Empty.elim fun _ => 1) (by simp)
      (fun i => i.elim) ∈ zeroSection (selfIntersection (k := k)) := h ▸ Set.mem_univ _
  have := (algebraMap_mem_evalPrime_iff _ _ _ _ _).mp
    (SetLike.mem_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hp ⟨(), rfl⟩))
  simp at this

/-- Degenerate case: for the smooth `Z = {x = 0} ⊆ 𝔸¹`, `Sing(Z)` is the zero section. -/
theorem zeroSection_eq_univ_smoothPoint :
    zeroSection (smoothPoint (k := k)) = Set.univ := by
  rw [zeroSection, PrimeSpectrum.zeroLocus_eq_univ_iff]
  rintro _ ⟨⟨⟩, rfl⟩
  have h : algebraMap (MvPolynomial (Unit ⊕ Unit) k) (SingRing (smoothPoint (k := k)))
      (X (Sum.inr ())) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span (Or.inr ⟨(), ?_⟩)
    simp
  simp only [h]
  exact zero_mem _

/-- `Sing(Spec k[x]/(x²))` lies over `Z^cl = {0}`: `x` is nilpotent on it. -/
theorem isNilpotent_x_fatPoint :
    IsNilpotent (algebraMap (MvPolynomial (Unit ⊕ Unit) k) (SingRing (fatPoint (k := k)))
      (X (Sum.inl ()))) := by
  refine ⟨2, ?_⟩
  rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨(), by simp⟩)

/-- `Sing(Spec k[x]/(x²)) = 𝔸¹` is not its zero section (the point `x = 0, ξ = 1`). -/
theorem zeroSection_ne_univ_fatPoint :
    zeroSection (fatPoint (k := k)) ≠ Set.univ := by
  intro h
  have hp : evalPrime (fatPoint (k := k)) (Sum.elim (fun _ => 0) fun _ => 1) (by simp)
      (fun i => by simp) ∈ zeroSection (fatPoint (k := k)) :=
    h ▸ Set.mem_univ _
  have := (algebraMap_mem_evalPrime_iff _ _ _ _ _).mp
    (SetLike.mem_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hp ⟨(), rfl⟩))
  simp at this

/-- The zero section of `Sing(Z)` is conical Zariski-closed. -/
theorem isConicalClosed_zeroSection {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k) :
    IsConicalClosed f (zeroSection f) :=
  ⟨Set.range fun j => X (Sum.inr j), by rintro _ ⟨j, rfl⟩; exact ⟨_, isWeightedHomogeneous_X k _ _⟩,
    by rw [zeroSection, ← Set.range_comp]; rfl⟩

/-- Non-instance: in `Sing({0} ×^L_{𝔸¹} {0}) = 𝔸¹` the closed point `ξ = 1` is not conical. -/
theorem not_isConicalClosed_translate :
    ¬ IsConicalClosed (selfIntersection (k := k)) (PrimeSpectrum.zeroLocus
      {algebraMap (MvPolynomial (Empty ⊕ Unit) k) (SingRing (selfIntersection (k := k)))
        (X (Sum.inr ()) - 1)}) := by
  rintro ⟨s, hs, hN⟩
  have hw : ∀ i : Empty ⊕ Unit, (Sum.elim (fun _ => 0) fun _ => 1 : Empty ⊕ Unit → ℕ) i ≠ 0 := by
    rintro (e | _)
    · exact e.elim
    · exact one_ne_zero
  have h₁ : evalPrime (selfIntersection (k := k)) (Sum.elim Empty.elim fun _ => 1) (by simp)
      (fun i => i.elim) ∈ PrimeSpectrum.zeroLocus
        (algebraMap (MvPolynomial (Empty ⊕ Unit) k)
          (SingRing (selfIntersection (k := k))) '' s) := by
    rw [← hN, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
      algebraMap_mem_evalPrime_iff]
    simp
  have h₀ : evalPrime (selfIntersection (k := k)) 0 (by simp) (fun i => i.elim) ∈
      PrimeSpectrum.zeroLocus
        (algebraMap (MvPolynomial (Empty ⊕ Unit) k)
          (SingRing (selfIntersection (k := k))) '' s) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    rintro _ ⟨p, hp, rfl⟩
    have hp₁ := (algebraMap_mem_evalPrime_iff _ _ _ _ _).mp
      (SetLike.mem_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp h₁ ⟨p, hp, rfl⟩))
    rw [SetLike.mem_coe, algebraMap_mem_evalPrime_iff]
    obtain ⟨m, hm⟩ := hs p hp
    rcases eq_or_ne m 0 with rfl | hm0
    · have hC : p = C (coeff 0 p) :=
        hm.weightedHomogeneousComponent_same.symm.trans (weightedHomogeneousComponent_zero p hw)
      rw [hC] at hp₁ ⊢
      simpa using hp₁
    · rw [aeval_zero, constantCoeff_eq,
        hm.coeff_eq_zero 0 (by rw [map_zero]; exact hm0.symm), map_zero]
  rw [← hN, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
    algebraMap_mem_evalPrime_iff] at h₀
  simp at h₀

/-- `∅ ⊆ Sing(Z)` as a conical Zariski-closed subset (the zero locus of `1`). -/
def emptyConical {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k) :
    {N // IsConicalClosed f N} :=
  ⟨∅, {1}, by rintro p rfl; exact ⟨0, isWeightedHomogeneous_one k _⟩,
    by rw [Set.image_singleton, map_one, PrimeSpectrum.zeroLocus_singleton_one]⟩

/-- `Sing(Z)` itself as a conical Zariski-closed subset (the zero locus of nothing). -/
def univConical {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k) :
    {N // IsConicalClosed f N} :=
  ⟨Set.univ, ∅, by simp, by rw [Set.image_empty, PrimeSpectrum.zeroLocus_empty]⟩

end Sing

section Operators

variable {k : Type u} [Field k] {σ τ : Type} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ] (d : CohomologicalOperators f E)

namespace CohomologicalOperators

/-- `SingSupp(M) = ∅` exactly when `M = 0` (the zero sheaf, and only it, has empty singular
support). -/
theorem singSupp_eq_empty_iff (M : d.isCoh.FullSubcategory) :
    d.singSupp M = ∅ ↔ IsZero M.obj := by
  let inst := d.endModule M.obj
  show Module.support (SingRing f) (GradedEnd M.obj) = ∅ ↔ _
  rw [Module.support_eq_empty_iff]
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero]
    have h0 : (shiftFunctorZero E ℤ).inv.app M.obj = 0 :=
      DirectSum.of_injective (β := fun n : ℤ => M.obj ⟶ M.obj⟦n⟧) 0 (@Subsingleton.elim _ h _ _)
    have := (shiftFunctorZero E ℤ).inv_hom_id_app M.obj
    rw [h0, zero_comp] at this
    exact this.symm
  · intro h
    exact ⟨fun x y => DirectSum.ext fun n => h.eq_of_src _ _⟩

/-- An additive map between graded endomorphism modules commuting with the generators
`x_i`, `y_j` of `𝒪(Sing Z)` (on each `Hom(M, M[n])`) is `𝒪(Sing Z)`-linear. -/
theorem map_smul_of_generators {M N : E} (g : GradedEnd M →+ GradedEnd N)
    (hC : ∀ (a : MvPolynomial σ k) (n : ℤ) (φ : ShiftedHom M M n),
      letI := d.endModule M; letI := d.endModule N
      g (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl a) •
          DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ) =
        algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl a) •
          g (DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ))
    (hX : ∀ (j : τ) (n : ℤ) (φ : ShiftedHom M M n),
      letI := d.endModule M; letI := d.endModule N
      g (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X (Sum.inr j)) •
          DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ) =
        algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X (Sum.inr j)) •
          g (DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ))
    (r : SingRing f) (x : GradedEnd M) :
    letI := d.endModule M; letI := d.endModule N
    g (r • x) = r • g x := by
  let _ := d.endModule M; let _ := d.endModule N
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change g (algebraMap _ (SingRing f) p • x) = algebraMap _ (SingRing f) p • g x
  suffices h : ∀ x, g (algebraMap _ (SingRing f) p • x) = algebraMap _ (SingRing f) p • g x from
    h x
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro x
    have hc : (C c : MvPolynomial (σ ⊕ τ) k) = rename Sum.inl (C c) := (rename_C _ _).symm
    rw [hc]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n φ => exact hC _ n φ
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | add p q hp hq => intro x; rw [map_add, add_smul, map_add, hp, hq, add_smul]
  | mul_X p i hp =>
    intro x
    rw [map_mul, mul_smul, mul_smul]
    have hi : ∀ y : GradedEnd M, g (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X i) • y) =
        algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X i) • g y := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of n φ =>
        rcases i with i | j
        · have := hC (X i) n φ
          rw [rename_X] at this
          exact this
        · exact hX j n φ
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    rw [hp, hi]

/-- Conjugation by an isomorphism `e : M ≅ N` identifies `End^*(M)` with `End^*(N)`
as `𝒪(Sing Z)`-modules. -/
noncomputable def gradedEndIso {M N : E} (e : M ≅ N) :
    letI := d.endModule M; letI := d.endModule N
    GradedEnd M ≃ₗ[SingRing f] GradedEnd N :=
  letI := d.endModule M; letI := d.endModule N
  let g : (n : ℤ) → ShiftedHom M M n ≃+ ShiftedHom N N n := fun n =>
    { toFun := fun φ => e.inv ≫ φ ≫ e.hom⟦n⟧'
      invFun := fun ψ => e.hom ≫ ψ ≫ e.inv⟦n⟧'
      left_inv := fun φ => by simp [← Functor.map_comp]
      right_inv := fun ψ => by simp [← Functor.map_comp]
      map_add' := fun φ ψ => by simp }
  let G : GradedEnd M ≃+ GradedEnd N := DFinsupp.mapRange.addEquiv g
  { G with
    map_smul' := fun r x => by
      refine d.map_smul_of_generators G.toAddMonoidHom ?_ ?_ r x
      · intro a n φ
        have hG : ∀ n (φ : ShiftedHom M M n), G (DirectSum.of _ n φ) = DirectSum.of _ n (g n φ) :=
          fun n φ => DFinsupp.mapRange_single (hf := fun n => map_zero (g n))
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, d.smul_C, hG]
        congr 1
        have := (d.scalar a).naturality (e.hom⟦n⟧')
        dsimp at this
        simp [g, this]
      · intro j n φ
        have hG : ∀ n (φ : ShiftedHom M M n), G (DirectSum.of _ n φ) = DirectSum.of _ n (g n φ) :=
          fun n φ => DFinsupp.mapRange_single (hf := fun n => map_zero (g n))
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, d.smul_X, hG]
        congr 1
        have h1 := (d.op j).naturality (e.hom⟦n⟧')
        have h2 := (shiftFunctorAdd' E n 2 (n + 2) rfl).inv.naturality e.hom
        dsimp at h1 h2
        simp [g, reassoc_of% h1, h2] }

omit [Preadditive E] in
/-- Coherence of the shift isomorphisms, moving `[a]` past `[n][2] ≅ [n + 2]`. -/
theorem shift_shiftFunctorAdd'_inv_comp_comm (M : E) (n a : ℤ) :
    ((shiftFunctorAdd' E n 2 (n + 2) rfl).inv.app M)⟦a⟧' ≫
        (shiftFunctorComm E (n + 2) a).hom.app M =
      (shiftFunctorComm E 2 a).hom.app (M⟦n⟧) ≫ ((shiftFunctorComm E n a).hom.app M)⟦2⟧' ≫
        (shiftFunctorAdd' E n 2 (n + 2) rfl).inv.app (M⟦a⟧) := by
  have L := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app a n (2 : ℤ) M
  simp only [shiftFunctorAdd'_eq_shiftFunctorAdd, ← shiftFunctorComm_symm E a, Iso.symm_hom]
  rw [← cancel_epi ((shiftFunctorComm E a (n + 2)).hom.app M ≫
    ((shiftFunctorAdd E n 2).hom.app M)⟦a⟧')]
  conv_rhs => rw [L]
  simp [← Functor.map_comp_assoc]

/-- The shift `[a]` identifies `End^*(M)` with `End^*(M[a])` as `𝒪(Sing Z)`-modules. -/
noncomputable def gradedEndShift (M : E) (a : ℤ) [(shiftFunctor E a).Additive] :
    letI := d.endModule M; letI := d.endModule (M⟦a⟧)
    GradedEnd M ≃ₗ[SingRing f] GradedEnd (M⟦a⟧) :=
  letI := d.endModule M; letI := d.endModule (M⟦a⟧)
  let g : (n : ℤ) → ShiftedHom M M n ≃+ ShiftedHom (M⟦a⟧) (M⟦a⟧) n := fun n =>
    { toFun := fun φ => φ⟦a⟧' ≫ (shiftFunctorComm E n a).hom.app M
      invFun := fun ψ => (shiftFunctor E a).preimage (ψ ≫ (shiftFunctorComm E n a).inv.app M)
      left_inv := fun φ => by simp
      right_inv := fun ψ => by simp
      map_add' := fun φ ψ => by simp }
  let G : GradedEnd M ≃+ GradedEnd (M⟦a⟧) := DFinsupp.mapRange.addEquiv g
  have hG : ∀ n (φ : ShiftedHom M M n), G (DirectSum.of _ n φ) = DirectSum.of _ n (g n φ) :=
    fun n φ => DFinsupp.mapRange_single (hf := fun n => map_zero (g n))
  { G with
    map_smul' := fun r x => by
      refine d.map_smul_of_generators G.toAddMonoidHom ?_ ?_ r x
      · intro p n φ
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, d.smul_C, hG]
        congr 1
        have := (d.scalar p).naturality ((shiftFunctorComm E n a).hom.app M)
        dsimp at this
        simp only [g, AddEquiv.coe_mk, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc, this]
        rw [d.scalar_app_shift p (M⟦n⟧) a]
      · intro j n φ
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, d.smul_X, hG]
        congr 1
        have h1 := (d.op j).naturality ((shiftFunctorComm E n a).hom.app M)
        dsimp at h1
        simp only [g, AddEquiv.coe_mk, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]
        rw [reassoc_of% h1, d.op_app_shift j (M⟦n⟧) a, Category.assoc,
          ← shift_shiftFunctorAdd'_inv_comp_comm] }

/-- Shift invariance: `SingSupp(M[a]) = SingSupp(M)`, in particular `SingSupp(M[1]) = SingSupp(M)`
(the cohomological operators commute with the shift). -/
theorem singSupp_shift [∀ n : ℤ, (shiftFunctor E n).Additive] (M M' : d.isCoh.FullSubcategory)
    (a : ℤ) (e : M'.obj ≅ M.obj⟦a⟧) : d.singSupp M' = d.singSupp M := by
  let _ := d.endModule M.obj; let _ := d.endModule M'.obj; let _ := d.endModule (M.obj⟦a⟧)
  exact ((d.gradedEndShift M.obj a).trans (d.gradedEndIso e.symm)).support_eq.symm

/-- A polynomial of `y`-degree `m` (weight `0` on the `x_i`, `1` on the `y_j`) sends
`Hom(M, M[n])` into `Hom(M, M[n + 2m])`. -/
theorem smul_apply_eq_zero_of_isWeightedHomogeneous (M : E) {p : MvPolynomial (σ ⊕ τ) k} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1 : σ ⊕ τ → ℕ) m)
    (n : ℤ) (x : GradedEnd M) (hx : ∀ n' ≠ n, x n' = 0) (n' : ℤ) (hn' : n' ≠ n + 2 * m) :
    letI := d.endModule M
    (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p • x) n' = 0 := by
  let inst := d.endModule M
  set w : σ ⊕ τ → ℕ := Sum.elim (fun _ => 0) fun _ => 1
  let S : SingRing f → ℕ → Prop := fun r m => ∀ (n : ℤ) (x : GradedEnd M),
    (∀ n' ≠ n, x n' = 0) → ∀ n' ≠ n + 2 * (m : ℤ), (r • x) n' = 0
  have hof : ∀ n (x : GradedEnd M), (∀ n' ≠ n, x n' = 0) →
      x = DirectSum.of (fun n : ℤ => ShiftedHom M M n) n (x n) := by
    intro n x hx
    ext n'
    by_cases h : n' = n
    · subst h; rw [DirectSum.of_eq_same]
    · rw [hx n' h, DirectSum.of_eq_of_ne _ _ _ h]
  have hmul : ∀ r s a b, S r a → S s b → S (r * s) (a + b) := by
    intro r s a b hr hs n x hx n' hn'
    rw [mul_smul]
    exact hr (n + 2 * b) _ (hs n x hx) n' (by push_cast at hn' ⊢; omega)
  have hadd : ∀ r s m, S r m → S s m → S (r + s) m := by
    intro r s m hr hs n x hx n' hn'
    rw [add_smul, DirectSum.add_apply, hr n x hx n' hn', hs n x hx n' hn', add_zero]
  have hC : ∀ a : MvPolynomial σ k,
      S (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl a)) 0 := by
    intro a n x hx n' hn'
    rw [hof n x hx, d.smul_C, DirectSum.of_eq_of_ne _ _ _ (by simpa using hn')]
  have hX : ∀ i, S (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X i)) (w i) := by
    rintro (i | j) n x hx n' hn'
    · rw [← rename_X Sum.inl i]
      exact hC (X i) n x hx n' (by simpa [w] using hn')
    · rw [hof n x hx, d.smul_X, DirectSum.of_eq_of_ne]
      simp [w] at hn'
      omega
  have hpow : ∀ i (e : ℕ),
      S (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X i ^ e)) (e * w i) := by
    intro i e
    induction e with
    | zero =>
      have h1 := hC 1
      rw [map_one, map_one] at h1
      rw [pow_zero, zero_mul, map_one]
      exact h1
    | succ e ih =>
      rw [pow_succ, map_mul, Nat.succ_mul]
      exact hmul _ _ _ _ ih (hX i)
  have hmono : ∀ (d : σ ⊕ τ →₀ ℕ) (c : k),
      S (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (monomial d c)) (Finsupp.weight w d) := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
      intro c
      rw [monomial_zero', map_zero]
      have h := hC (C c)
      rwa [rename_C] at h
    | single_add i e d _ _ ih =>
      intro c
      rw [monomial_single_add, map_mul, map_add, Finsupp.weight_single, smul_eq_mul]
      exact hmul _ _ _ _ (hpow i e) (ih c)
  have hp' : S (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p) m := by
    rw [p.as_sum, map_sum]
    refine Finset.sum_induction _ (S · m) (fun r s hr hs => hadd r s m hr hs) ?_ ?_
    · intro n x _ n' _
      exact congrArg (fun y : GradedEnd M => y n') (zero_smul (SingRing f) x)
    · intro d hd
      rw [← hp (mem_support_iff.mp hd)]
      exact hmono d _
  exact hp' n x hx n' hn'

/-- The annihilator of `End^*(M)` is homogeneous: with `p`, it contains (the class of)
each `y`-homogeneous component of `p`. -/
theorem weightedHomogeneousComponent_mem_annihilator (M : E) (p : MvPolynomial (σ ⊕ τ) k)
    (hp : letI := d.endModule M
      algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p ∈
        Module.annihilator (SingRing f) (GradedEnd M)) (m : ℕ) :
    letI := d.endModule M
    algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f)
        (weightedHomogeneousComponent (Sum.elim (fun _ => 0) fun _ => 1 : σ ⊕ τ → ℕ) m p) ∈
      Module.annihilator (SingRing f) (GradedEnd M) := by
  let inst := d.endModule M
  set w : σ ⊕ τ → ℕ := Sum.elim (fun _ => 0) fun _ => 1
  have hT : (Function.support fun m => weightedHomogeneousComponent w m p).Finite :=
    weightedHomogeneousComponent_finsupp p
  have hsum : p = ∑ m ∈ hT.toFinset, weightedHomogeneousComponent w m p := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w p, finsum_eq_sum _ hT]
  rw [Module.mem_annihilator] at hp ⊢
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact smul_zero _
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  | of n φ =>
    have hy : ∀ n' ≠ n, DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ n' = 0 :=
      fun n' h => DirectSum.of_eq_of_ne _ _ _ h
    have hc : ∀ m' : ℕ, ∀ n' ≠ n + 2 * (m' : ℤ), (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f)
        (weightedHomogeneousComponent w m' p) • DirectSum.of _ n φ) n' = 0 := fun m' =>
      d.smul_apply_eq_zero_of_isWeightedHomogeneous M
        (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) m' p) n _ hy
    ext n'
    rw [DirectSum.zero_apply]
    by_cases hn' : n' = n + 2 * (m : ℤ)
    · have h0 := congrArg (fun y : GradedEnd M => y n') (hp (DirectSum.of _ n φ))
      simp only [DirectSum.zero_apply] at h0
      rw [← h0]
      conv_rhs => rw [hsum, map_sum, Finset.sum_smul, DFinsupp.finsetSum_apply]
      rw [Finset.sum_eq_single m]
      · intro m' _ hm'
        exact hc m' n' (by omega)
      · intro hm
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
        rw [hm, map_zero]
        exact congrArg (fun y : GradedEnd M => y n') (zero_smul (SingRing f) _)
    · exact hc m n' hn'

/-- `SingSupp(M)` is a conical Zariski-closed subset of `Sing(Z)` (Gulliksen's finiteness of
`End^*(M)` makes it the zero locus of the annihilator, which is homogeneous in the `y_j`). -/
theorem isConicalClosed_singSupp [Finite σ] (M : d.isCoh.FullSubcategory) :
    IsConicalClosed f (d.singSupp M) := by
  let inst := d.endModule M.obj
  have := d.finite_endModule M.obj M.property (Field.toIsField k) inferInstance
  set w : σ ⊕ τ → ℕ := Sum.elim (fun _ => 0) fun _ => 1
  let A := Module.annihilator (SingRing f) (GradedEnd M.obj)
  refine ⟨{p | (∃ m, p.IsWeightedHomogeneous w m) ∧
    algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p ∈ A}, fun p hp => hp.1, ?_⟩
  have hA : Ideal.span (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) ''
      {p | (∃ m, p.IsWeightedHomogeneous w m) ∧
        algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p ∈ A}) = A := by
    refine le_antisymm (Ideal.span_le.mpr ?_) fun r hr => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.2
    · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hT : (Function.support fun m => weightedHomogeneousComponent w m p).Finite :=
        weightedHomogeneousComponent_finsupp p
      change algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p ∈ _
      change algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) p ∈ A at hr
      rw [← sum_weightedHomogeneousComponent w p, finsum_eq_sum _ hT, map_sum]
      refine Ideal.sum_mem _ fun m _ => Ideal.subset_span ⟨_, ⟨⟨m,
        weightedHomogeneousComponent_isWeightedHomogeneous m p⟩,
        d.weightedHomogeneousComponent_mem_annihilator M.obj p hr m⟩, rfl⟩
  change Module.support (SingRing f) (GradedEnd M.obj) = _
  rw [Module.support_eq_zeroLocus]
  conv_rhs => rw [← PrimeSpectrum.zeroLocus_span, hA]

/-- The equations `f_j` of `Z` act by zero on `IndCoh(Z)` (on every `Hom(M, M[n])`): the action
of the functions on `𝔸^σ` factors through `H⁰(𝒪_Z)`. -/
theorem comp_scalar_eq_zero (M : E) (j : τ) (n : ℤ) (φ : M ⟶ M⟦n⟧) :
    φ ≫ (d.scalar (f j)).app (M⟦n⟧) = 0 := by
  let inst := d.endModule M
  have h0 : algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl (f j)) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)
  apply DirectSum.of_injective (β := fun n : ℤ => M ⟶ M⟦n⟧) n
  rw [← d.smul_C, map_zero, h0]
  exact zero_smul (SingRing f) (DirectSum.of (fun n : ℤ => M ⟶ M⟦n⟧) n φ)

/-- `Coh_∅(Z) = 0`: a coherent sheaf lies in `Coh_∅(Z)` exactly when it is zero. -/
theorem cohWithSupport_empty_iff (M : d.isCoh.FullSubcategory) :
    d.cohWithSupport (emptyConical f) M ↔ IsZero M.obj := by
  rw [← d.singSupp_eq_empty_iff]
  exact Set.subset_empty_iff

/-- `Coh_{Sing Z}(Z) = Coh(Z)`: every coherent sheaf has singular support in `Sing(Z)`. -/
theorem cohWithSupport_univ (M : d.isCoh.FullSubcategory) :
    d.cohWithSupport (univConical f) M :=
  Set.subset_univ _

/-- `N ⊆ N'` implies `Coh_N(Z) ⊆ Coh_{N'}(Z)`. -/
theorem cohWithSupport_mono {N N' : {N // IsConicalClosed f N}} (h : N.1 ⊆ N'.1) :
    d.cohWithSupport N ≤ d.cohWithSupport N' :=
  fun _ hM => hM.trans h

variable [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- `Coh_N(Z) ⊆ IndCoh_N(Z)`. -/
theorem indCohWithSupport_of_coh (N : {N // IsConicalClosed f N}) (M : d.isCoh.FullSubcategory)
    (hM : d.cohWithSupport N M) : d.indCohWithSupport N M.obj :=
  fun _ _ _ _ h => h M hM

/-- `IndCoh_N(Z)` is closed under coproducts (it is the ind-completion, not only the
triangulated hull, of `Coh_N(Z)`). -/
theorem indCohWithSupport_sigma (N : {N // IsConicalClosed f N}) {ι : Type w'} (F : ι → E)
    [HasCoproduct F] (hF : ∀ i, d.indCohWithSupport N (F i)) :
    d.indCohWithSupport N (∐ F) := by
  intro P h₁ h₂ h₃ h₄
  have := h₃ ι
  exact P.prop_colimit (Discrete.functor F) fun i => hF i.as P h₁ h₂ h₃ h₄

/-- `N ⊆ N'` implies `IndCoh_N(Z) ⊆ IndCoh_{N'}(Z)`. -/
theorem indCohWithSupport_mono {N N' : {N // IsConicalClosed f N}} (h : N.1 ⊆ N'.1) :
    d.indCohWithSupport N ≤ d.indCohWithSupport N' :=
  fun _ hF P h₁ h₂ h₃ h₄ => hF P h₁ h₂ h₃ fun M hM => h₄ M (d.cohWithSupport_mono h M hM)

/-- `IndCoh_{Sing Z}(Z) = IndCoh(Z)`: when `Coh(Z)` generates, every object lies in
`IndCoh_{Sing Z}(Z)`. -/
theorem indCohWithSupport_univ (hd : d.CohGenerates) (F : E) :
    d.indCohWithSupport (univConical f) F :=
  fun P h₁ h₂ h₃ h₄ => hd.generates P h₁ h₂ h₃ (fun X hX => h₄ ⟨X, hX⟩ (Set.subset_univ _)) F

open ZeroObject in
/-- `IndCoh_∅(Z) = 0`: every object of `IndCoh_∅(Z)` is zero. -/
theorem isZero_of_indCohWithSupport_empty (F : E) (hF : d.indCohWithSupport (emptyConical f) F) :
    IsZero F := by
  refine hF (fun X => IsZero X) ⟨fun e h => h.of_iso e.symm⟩
    { exists_zero := ⟨0, isZero_zero E, isZero_zero E⟩
      isStableUnderShiftBy := fun a => ⟨fun X hX => (shiftFunctor E a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ => ObjectProperty.le_isoClosure _ _
        (Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃) }
    (fun ι => ⟨fun X ⟨c⟩ => by
      rw [IsZero.iff_id_eq_zero]
      exact c.isColimit.hom_ext fun j => (c.prop_diag_obj j).eq_of_src _ _⟩)
    fun M hM => (d.cohWithSupport_empty_iff M).mp hM

end CohomologicalOperators

end Operators

end AlgebraicGeometry.QuasiSmooth

namespace ComplementaryLemmas.CohomologicalOperators

open AlgebraicGeometry.QuasiSmooth

section General

variable {k : Type u} [Field k] {σ τ : Type} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ]

/-- `Coh(Z)` is determined by `IndCoh(Z)`: any two systems of operators on the same category have
the same coherent objects. One cannot declare only some of the coherent sheaves coherent. -/
theorem isCoh_eq (d d' : CohomologicalOperators f E) : d.isCoh = d'.isCoh :=
  funext fun M => propext ((d.isCoh_iff_isCompact M).trans (d'.isCoh_iff_isCompact M).symm)

/-- Every compact object of `IndCoh(Z)` whose singular support lies in `N` belongs to
`IndCoh_N(Z)`. -/
theorem indCohWithSupport_of_isCompact [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated E] (d : CohomologicalOperators f E) (N : {N // IsConicalClosed f N}) (M : E)
    (hM : PDG.IsCompact.{w'} M) (hN : ∀ h : d.isCoh M, d.singSupp ⟨M, h⟩ ⊆ N.1) :
    d.indCohWithSupport N M :=
  d.indCohWithSupport_of_coh N ⟨M, (d.isCoh_iff_isCompact M).2 hM⟩ (hN _)

end General

section AffineSpace

variable (k σ : Type) [Field k] [Finite σ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (MvPolynomial σ k))]

/-- The cohomological operators of affine space `𝔸^σ`, which has no equations: `IndCoh` is the
derived category of modules over the polynomial ring, the coherent objects are its compact ones,
and functions act by multiplication. -/
noncomputable def affineSpace : CohomologicalOperators (k := k) (σ := σ) (Empty.elim : Empty → _)
    (DerivedCategory (ModuleCat.{0} (MvPolynomial σ k))) where
  isCoh := PDG.IsCompact.{0}
  isClosedUnderIsomorphisms_isCoh := ⟨fun e h => PDG.IsCompact.of_iso h e⟩
  scalar := AffineSpace.multiplication
  scalar_app_shift := AffineSpace.multiplication_app_shift
  op := Empty.elim
  op_app_shift j := j.elim
  endModule := AffineSpace.endModule _
  smul_C := AffineSpace.endModule_smul _
  smul_X _ j := j.elim
  finite_endModule _ hM _ _ := AffineSpace.finite_endModule _ hM
  isCoh_iff_isCompact _ := Iff.rfl

end AffineSpace

section Line

variable (k : Type) [Field k] [HasDerivedCategory.{0} (ModuleCat.{0} (MvPolynomial PUnit.{1} k))]

/-- The skyscraper sheaf at the origin of the line is coherent. -/
noncomputable def skyscraper : (affineSpace k PUnit).isCoh.FullSubcategory :=
  ⟨AffineSpace.skyscraper k, AffineSpace.isCompact_skyscraper⟩

/-- The singular support of the skyscraper sheaf at the origin of the line is the origin. -/
theorem singSupp_skyscraper :
    (affineSpace k PUnit).singSupp (skyscraper k) = {AffineSpace.origin _} :=
  AffineSpace.support_gradedEnd_skyscraper _

/-- On the line, the ind-coherent sheaves supported at the origin are not all zero: the skyscraper
sheaf is one of them. -/
theorem exists_indCohWithSupport_origin :
    ∃ N : {N // IsConicalClosed (Empty.elim : Empty → MvPolynomial PUnit.{1} k) N},
      N.1 = {AffineSpace.origin _} ∧
        ∃ F, (affineSpace k PUnit).indCohWithSupport N F ∧ ¬ IsZero F :=
  ⟨⟨_, (affineSpace k PUnit).isConicalClosed_singSupp (skyscraper k)⟩, singSupp_skyscraper k, _,
    (affineSpace k PUnit).indCohWithSupport_of_coh _ (skyscraper k) subset_rfl,
    AffineSpace.not_isZero_skyscraper⟩

end Line

end ComplementaryLemmas.CohomologicalOperators

namespace RefinedNotions.SingRing

universe v

open AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] [DecidableEq τ]
  {f : τ → MvPolynomial σ k}
  {A : Type w} {V : Type w'} [CommRing A] [AddCommGroup V] [Module A V] {c : MvPolynomial σ k →+* A}

/-- `𝒪(Sing Z)` is the symmetric algebra on the cokernel of the Jacobian matrix, for every ring `A`
presented by the polynomials and the relations `f_j` and every copy `V` of the cokernel. -/
theorem exists_equiv_symmetricAlgebra (hc : Function.Surjective c)
    (hker : RingHom.ker c = Ideal.span (Set.range f))
    (g : ((τ → A) ⧸ Submodule.span A (Set.range fun i j => c (pderiv i (f j)))) ≃ₗ[A] V) :
    ∃ e : SingRing f ≃+* SymmetricAlgebra A V,
      (∀ a, e (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a)) = algebraMap A _ (c a)) ∧
      ∀ j, e (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr j))) =
        SymmetricAlgebra.ι A V (g (Submodule.Quotient.mk (Pi.single j 1))) := by
  let y (j : τ) : V := g (Submodule.Quotient.mk (Pi.single j 1))
  have hy (v : τ → A) : ∑ j, v j • y j = g (Submodule.Quotient.mk v) := by
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [← Submodule.mkQ_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, ← Submodule.mkQ_apply, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  let φ₀ : MvPolynomial (σ ⊕ τ) k →+* SymmetricAlgebra A V :=
    eval₂Hom ((algebraMap A _).comp (c.comp C)) (Sum.elim (fun i => algebraMap A _ (c (X i)))
      fun j => SymmetricAlgebra.ι A V (y j))
  have hφ₀ (a) : φ₀ (rename Sum.inl a) = algebraMap A _ (c a) :=
    RingHom.congr_fun (f := φ₀.comp (rename Sum.inl).toRingHom) (g := (algebraMap A _).comp c)
      (MvPolynomial.ringHom_ext (fun r => by simp [φ₀]) fun i => by simp [φ₀]) a
  have hX (j) : φ₀ (X (Sum.inr j)) = SymmetricAlgebra.ι A V (y j) := by simp [φ₀]
  let φ : SingRing f →+* SymmetricAlgebra A V := Ideal.Quotient.lift _ φ₀ fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker φ₀)).2 ?_ ha
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · have hj : c (f j) = 0 := hker.ge (Ideal.subset_span ⟨j, rfl⟩)
      exact (hφ₀ (f j)).trans (by rw [hj, map_zero])
    · have hi : ∑ j, c (pderiv i (f j)) • y j = 0 :=
        (hy _).trans ((congrArg g ((Submodule.Quotient.mk_eq_zero _).2
          (Submodule.subset_span ⟨i, rfl⟩))).trans (map_zero g))
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sum, map_mul, hφ₀, hX, ← Algebra.smul_def,
        ← map_smul]
      rw [← map_sum, hi, map_zero]
  let ψ₀ : A →+* SingRing f := RingHom.liftOfSurjective c hc
    ⟨(algebraMap (MvPolynomial (σ ⊕ τ) k) _).comp (rename Sum.inl).toRingHom, by
      rw [hker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨j, rfl⟩))⟩
  have hψ₀ (a) : ψ₀ (c a) = algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a) :=
    RingHom.liftOfSurjective_comp_apply _ hc _ a
  let _ : Algebra A (SingRing f) := ψ₀.toAlgebra
  let y' : (τ → A) →ₗ[A] SingRing f :=
    Fintype.linearCombination A fun j => algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr j))
  let ψ : SymmetricAlgebra A V →ₐ[A] SingRing f := SymmetricAlgebra.lift
    ((Submodule.liftQ _ y' (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      refine (Fintype.linearCombination_apply ..).trans ?_
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hψ₀, ← map_mul, ← map_sum]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨i, rfl⟩))))).comp
        g.symm.toLinearMap)
  have hψ (j) : ψ (SymmetricAlgebra.ι A V (y j)) =
      algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr j)) := by
    refine (SymmetricAlgebra.lift_ι_apply _ _).trans ?_
    simp [y, y', Fintype.linearCombination_apply_single]
  have hψφ (a) : ψ (φ (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a))) =
      algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a) :=
    (congrArg ψ (hφ₀ a)).trans ((ψ.commutes _).trans (hψ₀ a))
  let φ' : SingRing f →ₐ[A] SymmetricAlgebra A V :=
    { φ with
      commutes' := fun r => by
        obtain ⟨a, rfl⟩ := hc r
        exact (congrArg φ (hψ₀ a)).trans (hφ₀ a) }
  refine ⟨RingEquiv.ofRingHom φ ψ.toRingHom ?_ ?_, hφ₀, hX⟩
  · refine congrArg AlgHom.toRingHom (SymmetricAlgebra.algHom_ext (F := φ'.comp ψ)
      (G := AlgHom.id A _) (LinearMap.ext fun v => ?_))
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (g.symm v)
    rw [← g.apply_symm_apply v, ← hw, ← hy, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    exact congrArg (w j • ·) ((congrArg φ (hψ j)).trans (hX j))
  · refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) ?_)
    · have h := hψφ (C r)
      rwa [rename_C] at h
    · rintro (i | j)
      · have h := hψφ (X i)
        rwa [rename_X] at h
      · exact (congrArg ψ (hX j)).trans (hψ j)

end RefinedNotions.SingRing

namespace RefinedNotions.CohomologicalOperators

open AlgebraicGeometry.QuasiSmooth ComplementaryLemmas ComplementaryLemmas.CohomologicalOperators

section Twist

/-- A module is finite over `R` if it is finite over `S` and `R` acts through an isomorphism. -/
theorem finite_compHom {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M]
    (e : R ≃+* S) [Module.Finite S M] :
    letI := Module.compHom M e.toRingHom; Module.Finite R M := by
  let _ := Module.compHom M e.toRingHom
  let _ := e.toRingHom.toAlgebra
  have : IsScalarTower R S M := ⟨fun r a m => mul_smul (e r) a m⟩
  have : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) e.surjective
  exact Module.Finite.trans S M

/-- The support of a module on which `R` acts through an isomorphism with `S`. -/
theorem mem_support_compHom {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M]
    (e : R ≃+* S) (p : PrimeSpectrum S) :
    (letI := Module.compHom M e.toRingHom; PrimeSpectrum.comap e.toRingHom p ∈ Module.support R M) ↔
      p ∈ Module.support S M := by
  let _ := Module.compHom M e.toRingHom
  simp_rw [Module.mem_support_iff']
  refine exists_congr fun m => ⟨fun h r hr => ?_, fun h r hr => h (e r) hr⟩
  obtain ⟨r, rfl⟩ := e.surjective r
  exact h r hr

variable {k : Type u} [Field k] {σ τ : Type} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ]

/-- The operators composed with an automorphism `e` of the functions on the stack of singularities
that takes functions on `𝔸^σ` to such functions and permutes the generators `y_j`. -/
noncomputable def twist (d : CohomologicalOperators f E) (e : SingRing f ≃+* SingRing f)
    (α : MvPolynomial σ k → MvPolynomial σ k) (s : τ → τ)
    (hα : ∀ a, e (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a)) =
      algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl (α a)))
    (hs : ∀ j, e (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr j))) =
      algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr (s j)))) :
    CohomologicalOperators f E where
  isCoh := d.isCoh
  isClosedUnderIsomorphisms_isCoh := d.isClosedUnderIsomorphisms_isCoh
  scalar a := d.scalar (α a)
  scalar_app_shift a := d.scalar_app_shift (α a)
  op j := d.op (s j)
  op_app_shift j := d.op_app_shift (s j)
  endModule M := letI := d.endModule M; Module.compHom _ e.toRingHom
  smul_C M a n φ :=
    letI := d.endModule M
    (congrArg (· • DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ) (hα a)).trans
      (d.smul_C M (α a) n φ)
  smul_X M j n φ :=
    letI := d.endModule M
    (congrArg (· • DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ) (hs j)).trans
      (d.smul_X M (s j) n φ)
  finite_endModule M hM hk hσ :=
    letI := d.endModule M
    haveI := d.finite_endModule M hM hk hσ
    finite_compHom e
  isCoh_iff_isCompact := d.isCoh_iff_isCompact

variable (d : CohomologicalOperators f E) (e : SingRing f ≃+* SingRing f)
    (α : MvPolynomial σ k → MvPolynomial σ k) (s : τ → τ)
    (hα : ∀ a, e (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl a)) =
      algebraMap (MvPolynomial (σ ⊕ τ) k) _ (rename Sum.inl (α a)))
    (hs : ∀ j, e (algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr j))) =
      algebraMap (MvPolynomial (σ ⊕ τ) k) _ (X (Sum.inr (s j))))

/-- The automorphism `e` moves the singular supports. -/
theorem comap_mem_singSupp_twist (M : d.isCoh.FullSubcategory) (p : PrimeSpectrum (SingRing f)) :
    PrimeSpectrum.comap e.toRingHom p ∈ (twist d e α s hα hs).singSupp M ↔ p ∈ d.singSupp M :=
  letI := d.endModule M.obj
  mem_support_compHom e p

end Twist

section Line

variable (k : Type) [Field k]

/-- The translation by one of the affine line, on the functions on its stack of singularities. -/
noncomputable def translation :
    SingRing (Empty.elim : Empty → MvPolynomial PUnit.{1} k) ≃+*
      SingRing (Empty.elim : Empty → MvPolynomial PUnit.{1} k) :=
  Ideal.quotientEquiv _ _ (AlgEquiv.ofAlgHom
      (aeval fun i => X i + 1 : MvPolynomial (PUnit.{1} ⊕ Empty) k →ₐ[k] _)
      (aeval fun i => X i - 1) (by ext; simp) (by ext; simp)).toRingEquiv (by
    have h : Ideal.span (Set.range (fun j : Empty => rename Sum.inl (Empty.elim j)) ∪
        Set.range fun i : PUnit.{1} => ∑ j : Empty, rename Sum.inl (pderiv i (Empty.elim j)) *
          X (Sum.inr j)) = (⊥ : Ideal (MvPolynomial (PUnit.{1} ⊕ Empty) k)) := by
      rw [Ideal.span_eq_bot]
      rintro _ (⟨j, -⟩ | ⟨i, rfl⟩)
      · exact j.elim
      · simp
    rw [h, Ideal.map_bot])

/-- The translation on the functions of the line. -/
theorem translation_algebraMap (a : MvPolynomial PUnit.{1} k) :
    translation k (algebraMap (MvPolynomial (PUnit.{1} ⊕ Empty) k) _ (rename Sum.inl a)) =
      algebraMap (MvPolynomial (PUnit.{1} ⊕ Empty) k) _
        (rename Sum.inl (aeval (fun i => X i + 1) a)) := by
  have h : (aeval fun i => X i + 1 : MvPolynomial (PUnit.{1} ⊕ Empty) k →ₐ[k] _).comp
      (rename Sum.inl) = (rename Sum.inl).comp (aeval fun i => X i + 1) := by ext; simp
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun h a)

variable [HasDerivedCategory.{0} (ModuleCat.{0} (MvPolynomial PUnit.{1} k))]

/-- **The laws do not determine the operators**: on the derived category of the affine line there
are two systems for which the singular supports of the skyscraper sheaf at the origin differ. -/
theorem exists_singSupp_ne :
    ∃ d : CohomologicalOperators (Empty.elim : Empty → MvPolynomial PUnit.{1} k)
        (DerivedCategory (ModuleCat.{0} (MvPolynomial PUnit.{1} k))),
      ∃ h : d.isCoh (AffineSpace.skyscraper k),
        d.singSupp ⟨_, h⟩ ≠ (affineSpace k PUnit).singSupp (skyscraper k) := by
  refine ⟨twist (affineSpace k PUnit) (translation k) _ id (translation_algebraMap k) (·.elim),
    (skyscraper k).2, fun h => ?_⟩
  have h0 : AffineSpace.origin _ ∈ (affineSpace k PUnit).singSupp (skyscraper k) :=
    (singSupp_skyscraper k).ge rfl
  have h1 : PrimeSpectrum.comap (translation k).toRingHom (AffineSpace.origin _) =
      AffineSpace.origin _ := (singSupp_skyscraper k).le
    (h.le ((comap_mem_singSupp_twist _ _ _ _ _ _ (skyscraper k) _).2 h0))
  have hX (a : MvPolynomial PUnit.{1} k) :
      algebraMap (MvPolynomial (PUnit.{1} ⊕ Empty) k) _ (rename Sum.inl a) ∈
        (AffineSpace.origin (Empty.elim : Empty → MvPolynomial PUnit.{1} k)).asIdeal ↔
          a ∈ Ideal.span {X PUnit.unit} :=
    (congrArg (· ∈ Ideal.span {X PUnit.unit}) (AffineSpace.coordinates_rename _ a)).to_iff
  have h2 : X PUnit.unit ∈ Ideal.span {X (R := k) PUnit.unit} := Ideal.subset_span rfl
  have h3 : X PUnit.unit + 1 ∈ Ideal.span {X (R := k) PUnit.unit} := by
    rw [← aeval_X (R := k) (fun i => X i + 1) PUnit.unit, ← hX, ← translation_algebraMap]
    exact h1.ge ((hX _).2 h2)
  rw [Ideal.add_mem_iff_right _ h2] at h3
  exact (AffineSpace.isMaximal_span_X k).ne_top ((Ideal.eq_top_iff_one _).2 h3)

end Line

end RefinedNotions.CohomologicalOperators

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities

/-- The type of the operators in the example file `Canon.RT.Witnesses` of this module: that file
gives the operators of a point and its finite complexes, and leaves out the law that these are the
compact objects. -/
abbrev CohomologicalOperators
    {k : Type u} [CommRing k] {σ τ : Type} [Fintype τ] (f : τ → MvPolynomial σ k)
    (E : Type w) [Category.{w'} E] [Preadditive E] [HasShift E ℤ] :=
  ComplementaryLemmas.CohomologicalOperatorData f E

end RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities
