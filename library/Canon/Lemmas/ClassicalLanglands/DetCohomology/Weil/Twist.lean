import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Hom

/-!
# The trivial line bundle, twists by multiples of the poles, and maps given by sections

The twist of a line bundle by `a` times the fibre of the coordinate at infinity keeps the sections
on the first chart and multiplies those on the second by the `a`-th power of the coordinate; the
inclusion is bijective along the zeros. A global section of a line bundle gives a map from the
trivial one.

## Main definitions

* `DetCohomology.Weil.Map.comp`, `DetCohomology.Weil.Twisted.trivial`,
  `DetCohomology.Weil.Twisted.shift`, `DetCohomology.Weil.Twisted.toShift`,
  `DetCohomology.Weil.Twisted.sectionMap`, with their changes of base.
-/

open Module

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {Q : Charts R P}
  {E : Bundle Q r}

/-- The composite of two maps of products. -/
def TripleHom.comp {S : Setting P r} {T T' T'' : Triple S} (σ : TripleHom T T')
    (σ' : TripleHom T' T'') : TripleHom T T'' where
  Y := σ'.Y.comp σ.Y
  X := σ'.X.comp σ.X
  Z := σ'.Z.comp σ.Z
  map_β v y := by simp [σ.map_β, σ'.map_β]
  map_γ z y := by simp [σ.map_γ, σ'.map_γ]

/-- The composite of two maps of line bundles. -/
def Map.comp {L L' L'' : Twisted E} (f : Map L L') (f' : Map L' L'') : Map L L'' where
  σ := f.σ.comp f'.σ
  mapsTo₀ y hy := f'.mapsTo₀ _ (f.mapsTo₀ y hy)
  mapsTo₁ y hy := f'.mapsTo₁ _ (f.mapsTo₁ y hy)

theorem Map.Good₀.comp {L L' L'' : Twisted E} {f : Map L L'} {f' : Map L' L''} (hf : f.Good₀)
    (hf' : f'.Good₀) : (f.comp f').Good₀ := fun y hy ↦ by
  obtain ⟨x, hx, z, hz, rfl⟩ := hf' y hy
  obtain ⟨w, hw, z', hz', rfl⟩ := hf x hx
  refine ⟨w, hw, f'.σ.Y z' + z, add_mem (f'.mapsTo₀ _ hz') hz, ?_⟩
  rw [map_add, map_smul, smul_add, ← add_assoc]
  rfl

section Trivial

/-- The products of the functions on the overlap with a bundle. -/
abbrev Triple.trivial (S : Setting P r) : Triple S :=
  ⟨⟨P⟩, S.E, S.K, (LinearMap.lsmul P S.E.carrier).flip, (LinearMap.lsmul P S.K.carrier).flip⟩

/-- Common frames of the trivial line bundle, from those of another one. -/
def TripleCover.trivial {S : Setting P r} {T : Triple S} {A : Subalgebra R P}
    {SE : Submodule A S.E.carrier} {SY : Submodule A T.Y.carrier} (K : TripleCover T SE SY) :
    TripleCover (Triple.trivial S) SE (Submodule.span A {(1 : P)}) where
  coverE := K.coverE
  l _ := (1 : P)
  l_mem _ := Submodule.mem_span_singleton_self (1 : P)
  ψ k := (LinearMap.mul P P (K.coverE.f k : P) : P →ₗ[P] P)
  ψ_mem k y hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    show (K.coverE.f k : P) * ((a : P) * 1) ∈ A
    rw [mul_one]
    exact mul_mem (K.coverE.f k).2 a.2
  ψ_l k := mul_one _
  smul_eqY k y := by
    show (K.coverE.f k : P) * y = (K.coverE.f k : P) * y * 1
    rw [mul_one]
  ξ k j := (K.coverE.f k : P) • K.coverE.φ k j
  ξ_β k j v y := by
    show (K.coverE.f k : P) * K.coverE.φ k j ((y : P) • v) =
      K.coverE.φ k j v * ((K.coverE.f k : P) * y)
    rw [map_smul, smul_eq_mul]
    ring
  smul_eqX k x := by
    rw [pow_two, mul_smul, K.coverE.smul_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    show _ = ((K.coverE.f k : P) * K.coverE.φ k j x) • ((1 : P) • K.coverE.e k j)
    rw [one_smul, map_smul, smul_eq_mul]
  η := K.η
  η_α := K.η_α
  smul_eqK := K.smul_eqK
  ζ k := (K.coverE.f k : P) • K.η k
  ζ_γ k z y := by
    show (K.coverE.f k : P) * K.η k ((y : P) • z) = K.η k z * ((K.coverE.f k : P) * y)
    rw [map_smul, smul_eq_mul]
    ring
  smul_eqZ k z := by
    show _ = ((K.coverE.f k : P) * K.η k z) • ((1 : P) • S.α (K.coverE.e k))
    rw [one_smul, pow_succ', mul_smul, K.smul_eqK, mul_smul]

/-- The trivial line bundle, with frames taken from those of another one. -/
abbrev Twisted.trivial (L : Twisted E) : Twisted E where
  T := Triple.trivial E.S
  Y₀ := Submodule.span Q.zero.ring {(1 : P)}
  Y₁ := Submodule.span Q.infty.ring {(1 : P)}
  cover₀ := L.cover₀.trivial
  cover₁ := L.cover₁.trivial

/-- A global section gives a map from the trivial line bundle. -/
def Twisted.sectionMap (L : Twisted E) {M : Twisted E} (v : M.T.Y.carrier) (h₀ : v ∈ M.Y₀)
    (h₁ : v ∈ M.Y₁) : Map L.trivial M where
  σ :=
    { Y := (LinearMap.toSpanSingleton P _ v : P →ₗ[P] M.T.Y.carrier)
      X := M.T.β.flip v
      Z := M.T.γ.flip v
      map_β := fun x p ↦ by
        show M.T.β ((p : P) • x) v = M.T.β x ((p : P) • v)
        rw [map_smul, map_smul]
        rfl
      map_γ := fun z p ↦ by
        show M.T.γ ((p : P) • z) v = M.T.γ z ((p : P) • v)
        rw [map_smul, map_smul]
        rfl }
  mapsTo₀ y hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    show ((a : P) * 1) • v ∈ M.Y₀
    rw [mul_one]
    exact M.Y₀.smul_mem a h₀
  mapsTo₁ y hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    show ((a : P) * 1) • v ∈ M.Y₁
    rw [mul_one]
    exact M.Y₁.smul_mem a h₁

/-- The map of a section is bijective along the zeros when it generates there. -/
theorem Twisted.good₀_sectionMap (L : Twisted E) {M : Twisted E} {v : M.T.Y.carrier}
    (h₀ : v ∈ M.Y₀) (h₁ : v ∈ M.Y₁)
    (h : ∀ y ∈ M.Y₀, ∃ p : Q.zero.ring, ∃ z ∈ M.Y₀, y = (p : P) • v + (Q.t : P) • z) :
    (L.sectionMap v h₀ h₁).Good₀ := fun y hy ↦ by
  obtain ⟨p, z, hz, rfl⟩ := h y hy
  exact ⟨(p : P), Submodule.mem_span_singleton.2 ⟨p, mul_one (p : P)⟩, z, hz, rfl⟩

/-- The map of a section is bijective along the poles when it generates there. -/
theorem Twisted.good₁_sectionMap (L : Twisted E) {M : Twisted E} {v : M.T.Y.carrier}
    (h₀ : v ∈ M.Y₀) (h₁ : v ∈ M.Y₁)
    (h : ∀ y ∈ M.Y₁, ∃ p : Q.infty.ring, ∃ z ∈ M.Y₁,
      y = (p : P) • v + ((Q.t⁻¹ : Pˣ) : P) • z) :
    (L.sectionMap v h₀ h₁).Good₁ := fun y hy ↦ by
  obtain ⟨p, z, hz, rfl⟩ := h y hy
  exact ⟨(p : P), Submodule.mem_span_singleton.2 ⟨p, mul_one (p : P)⟩, z, hz, rfl⟩

end Trivial

section Shift

variable (L : Twisted E)

/-- The sections on the second chart of a twist. -/
def Twisted.shiftY₁ (a : ℕ) : Submodule Q.infty.ring L.T.Y.carrier :=
  L.Y₁.map ((LinearMap.lsmul P L.T.Y.carrier ((Q.t : P) ^ a)).restrictScalars Q.infty.ring)

theorem Twisted.mem_shiftY₁ {a : ℕ} {y : L.T.Y.carrier} :
    y ∈ L.shiftY₁ a ↔ ∃ x ∈ L.Y₁, (Q.t : P) ^ a • x = y :=
  Iff.rfl

/-- The twist of a line bundle by `a` times the fibre at infinity. -/
def Twisted.shift (a : ℕ) : Twisted E where
  T := L.T
  Y₀ := L.Y₀
  Y₁ := L.shiftY₁ a
  cover₀ := L.cover₀
  cover₁ :=
    { coverE := L.cover₁.coverE
      l := fun k ↦ (Q.t : P) ^ a • L.cover₁.l k
      l_mem := fun k ↦ ⟨_, L.cover₁.l_mem k, rfl⟩
      ψ := fun k ↦ ((Q.t⁻¹ : Pˣ) : P) ^ a • L.cover₁.ψ k
      ψ_mem := fun k y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        show ((Q.t⁻¹ : Pˣ) : P) ^ a • L.cover₁.ψ k ((Q.t : P) ^ a • x) ∈ Q.infty.ring
        rw [map_smul, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
        exact L.cover₁.ψ_mem k x hx
      ψ_l := fun k ↦ by
        rw [LinearMap.smul_apply, map_smul, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul,
          L.cover₁.ψ_l]
      smul_eqY := fun k y ↦ by
        rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, mul_smul, smul_smul (((Q.t⁻¹ : Pˣ) : P) ^ a),
          ← mul_pow, Units.inv_mul, one_pow, one_smul, L.cover₁.smul_eqY]
      ξ := fun k j ↦ ((Q.t⁻¹ : Pˣ) : P) ^ a • L.cover₁.ξ k j
      ξ_β := fun k j v y ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, L.cover₁.ξ_β]
        ring
      smul_eqX := fun k x ↦ by
        rw [L.cover₁.smul_eqX]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_right_comm, ← mul_pow,
          Units.inv_mul, one_pow, one_mul]
      η := L.cover₁.η
      η_α := L.cover₁.η_α
      smul_eqK := L.cover₁.smul_eqK
      ζ := fun k ↦ ((Q.t⁻¹ : Pˣ) : P) ^ a • L.cover₁.ζ k
      ζ_γ := fun k z y ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, L.cover₁.ζ_γ]
        ring
      smul_eqZ := fun k z ↦ by
        rw [L.cover₁.smul_eqZ, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul,
          mul_right_comm, ← mul_pow, Units.inv_mul, one_pow, one_mul] }

theorem Twisted.mem_shiftY₁_of_mem {y : L.T.Y.carrier} (hy : y ∈ L.Y₁) (a : ℕ) :
    y ∈ L.shiftY₁ a :=
  ⟨((Q.t⁻¹ : Pˣ) : P) ^ a • y, Cover.smul_mem_of_mem (Q.infty.pow_mem a) hy, by
    show (Q.t : P) ^ a • ((Q.t⁻¹ : Pˣ) : P) ^ a • y = y
    rw [smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]⟩

theorem Twisted.shiftY₁_mono {a b : ℕ} (hab : a ≤ b) {y : L.T.Y.carrier} (hy : y ∈ L.shiftY₁ a) :
    y ∈ L.shiftY₁ b := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  refine ⟨((Q.t⁻¹ : Pˣ) : P) ^ c • x, Cover.smul_mem_of_mem (Q.infty.pow_mem c) hx, ?_⟩
  show (Q.t : P) ^ (a + c) • ((Q.t⁻¹ : Pˣ) : P) ^ c • x = (Q.t : P) ^ a • x
  rw [smul_smul, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]

/-- The inclusion in a twist. -/
def Twisted.toShift (a : ℕ) : Map L (L.shift a) where
  σ := ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mapsTo₀ _ hy := hy
  mapsTo₁ _ hy := L.mem_shiftY₁_of_mem hy a

/-- The inclusion of a twist in a larger one. -/
def Twisted.shiftLE {a b : ℕ} (hab : a ≤ b) : Map (L.shift a) (L.shift b) where
  σ := ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mapsTo₀ _ hy := hy
  mapsTo₁ _ hy := L.shiftY₁_mono hab hy

theorem Twisted.good₀_toShift (a : ℕ) : (L.toShift a).Good₀ :=
  fun y hy ↦ ⟨y, hy, 0, zero_mem _, by rw [smul_zero, add_zero]; rfl⟩

theorem Twisted.good₀_shiftLE {a b : ℕ} (hab : a ≤ b) : (L.shiftLE hab).Good₀ :=
  fun y hy ↦ ⟨y, hy, 0, zero_mem _, by rw [smul_zero, add_zero]; rfl⟩

theorem Twisted.toShift_comp_shiftLE {a b : ℕ} (hab : a ≤ b) :
    (L.toShift a).comp (L.shiftLE hab) = L.toShift b :=
  rfl

theorem Twisted.sectionMap_comp_shiftLE {a b : ℕ} (hab : a ≤ b) {v : L.T.Y.carrier}
    (h₀ : v ∈ L.Y₀) (h₁ : v ∈ L.shiftY₁ a) :
    (L.sectionMap (M := L.shift a) v h₀ h₁).comp (L.shiftLE hab) =
      L.sectionMap (M := L.shift b) v h₀ (L.shiftY₁_mono hab h₁) :=
  rfl

end Shift

section Hom

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L : Twisted E} {L' : Twisted E'} (m : Twisted.Hom g L L')

/-- The change of base of a free module of rank one with a given generator. -/
def BaseMap.ofEquiv (h : Q.Hom S Q') {M : Obj P} {M' : Obj P'} (e : P ≃ₗ[P] M.carrier)
    (e' : P' ≃ₗ[P'] M'.carrier) : BaseMap S h.φ M M' where
  toLin := (e'.toLinearMap.restrictScalars R).comp
    (h.φ.toLinearMap.comp (e.symm.toLinearMap.restrictScalars R))
  map_smul p m := by
    show e' (h.φ (e.symm (p • m))) = h.φ p • e' (h.φ (e.symm m))
    rw [_root_.map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, _root_.map_smul]
  isBaseChange :=
    (IsBaseChange.iff_of_equiv_comm (e.restrictScalars R) (e'.restrictScalars S)
      (LinearMap.ext fun x ↦ by
        show e' (h.φ (e.symm (e x))) = e' (h.φ x)
        rw [LinearEquiv.symm_apply_apply])).1 h.isBaseChange

/-- The change of base of the functions on the overlap, as a module. -/
def BaseMap.ring (h : Q.Hom S Q') : BaseMap S h.φ (⟨P⟩ : Obj P) (⟨P'⟩ : Obj P') :=
  BaseMap.ofEquiv h (LinearEquiv.refl P P) (LinearEquiv.refl P' P')

/-- A change of base carrying a generator to one carries its multiples to elements spanning
those of the image. -/
theorem BaseMap.spans_span_singleton {φ : P →ₐ[R] P'} {A : Subalgebra R P} {A' : Subalgebra S P'}
    (hA : Spans S φ (A : Set P) (A' : Set P')) {M : Obj P} {M' : Obj P'} (b : BaseMap S φ M M')
    {x : M.carrier} {x' : M'.carrier} (hx : b.toLin x = x') :
    Spans S b.toLin (Submodule.span A {x} : Set M.carrier)
      (Submodule.span A' {x'} : Set M'.carrier) where
  mapsTo y hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hA.mapsTo _ a.2⟩, by
      rw [← hx]
      exact (b.map_smul (a : P) x).symm⟩
  mem_span y hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Spans.smul_mem b.map_smul hA (Submodule.span A {x}) a.2
      (Submodule.subset_span ⟨x, Submodule.mem_span_singleton_self x, hx⟩)

/-- The change of base of the trivial line bundle. -/
def Twisted.Hom.trivial : Twisted.Hom g L.trivial L'.trivial where
  mapY := BaseMap.ring h
  mapX := g.mapE
  mapZ := g.mapK
  map_β v y := g.mapE.map_smul y v
  map_γ z y := g.mapK.map_smul y z
  zero := BaseMap.spans_span_singleton h.zero (BaseMap.ring h) (map_one h.φ)
  infty := BaseMap.spans_span_singleton h.infty (BaseMap.ring h) (map_one h.φ)

theorem Twisted.Hom.map_t_pow_smul (a : ℕ) (x : L.T.Y.carrier) :
    m.mapY.toLin ((Q.t : P) ^ a • x) = (Q'.t : P') ^ a • m.mapY.toLin x := by
  rw [m.mapY.map_smul, map_pow, h.map_t]

/-- The change of base of a twist. -/
def Twisted.Hom.shift (a : ℕ) : Twisted.Hom g (L.shift a) (L'.shift a) where
  mapY := m.mapY
  mapX := m.mapX
  mapZ := m.mapZ
  map_β := m.map_β
  map_γ := m.map_γ
  zero := m.zero
  infty :=
    { mapsTo := fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨_, m.infty.mapsTo x hx, (m.map_t_pow_smul a x).symm⟩
      mem_span := fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        have hx' := m.infty.mem_span x hx
        clear hx
        show (Q'.t : P') ^ a • x ∈ _
        induction hx' using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨z, hz, rfl⟩ := hx
          exact Submodule.subset_span ⟨_, ⟨z, hz, rfl⟩, m.map_t_pow_smul a z⟩
        | zero => rw [smul_zero]; exact zero_mem _
        | add x z _ _ hx hz => rw [smul_add]; exact add_mem hx hz
        | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx }

theorem Twisted.Hom.comm_toShift (a : ℕ) :
    Map.Comm m (m.shift a) (L.toShift a) (L'.toShift a) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem Twisted.Hom.comm_shiftLE {a b : ℕ} (hab : a ≤ b) :
    Map.Comm (m.shift a) (m.shift b) (L.shiftLE hab) (L'.shiftLE hab) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem Twisted.Hom.comm_sectionMap (L : Twisted E) (L' : Twisted E') {M : Twisted E}
    {M' : Twisted E'} (mM : Twisted.Hom g M M')
    {v : M.T.Y.carrier} (h₀ : v ∈ M.Y₀) (h₁ : v ∈ M.Y₁) :
    Map.Comm (Twisted.Hom.trivial (g := g) (L := L) (L' := L')) mM (L.sectionMap v h₀ h₁)
      (L'.sectionMap (mM.mapY.toLin v) (mM.zero.mapsTo v h₀) (mM.infty.mapsTo v h₁)) :=
  ⟨fun x ↦ mM.mapY.map_smul x v, fun x ↦ mM.map_β x v, fun x ↦ mM.map_γ x v⟩

end Hom

end DetCohomology.Weil
