import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.BraidGroupAction
import Canon.CategoryTheory.Dagger.Monoidal
import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

section DaggerBasic

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- A composite of unitary morphisms is unitary.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem isUnitary_comp_of_isUnitary {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsUnitary f]
    [IsUnitary g] : IsUnitary (f ≫ g) where
  hom_dagger_id := by
    simp only [DaggerCategory.dagger_comp, Category.assoc]
    rw [reassoc_of% (IsUnitary.hom_dagger_id (f := g)), IsUnitary.hom_dagger_id]
  dagger_hom_id := by
    simp only [DaggerCategory.dagger_comp, Category.assoc]
    rw [reassoc_of% (IsUnitary.dagger_hom_id (f := f)), IsUnitary.dagger_hom_id]

/-- The inverse of an isomorphism with unitary forward map is unitary.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem isUnitary_inv_of_isUnitary {X Y : C} (e : X ≅ Y) [IsUnitary e.hom] :
    IsUnitary e.inv := by
  have h : e.hom† = e.inv := by
    rw [← Category.id_comp e.hom†, ← e.inv_hom_id, Category.assoc, IsUnitary.hom_dagger_id,
      Category.comp_id]
  have h' : e.inv† = e.hom := by rw [← h, DaggerCategory.dagger_dagger]
  exact ⟨by rw [h', e.inv_hom_id], by rw [h', e.hom_inv_id]⟩

end DaggerBasic

section DaggerMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [IsDaggerMonoidal C]

/-- A unitary endomorphism whiskered on the right is unitary.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem isUnitary_whiskerRight_of_isUnitary {Y : C} (f : Y ⟶ Y) (X : C) [IsUnitary f] :
    IsUnitary (f ▷ X) := by
  have h : (f ▷ X)† = f† ▷ X := by
    rw [← tensorHom_id, ← tensorHom_id, IsDaggerMonoidal.dagger_tensorHom,
      DaggerCategory.dagger_id]
  exact ⟨by rw [h, ← comp_whiskerRight, IsUnitary.hom_dagger_id, id_whiskerRight],
    by rw [h, ← comp_whiskerRight, IsUnitary.dagger_hom_id, id_whiskerRight]⟩

/-- A unitary endomorphism whiskered on the left is unitary.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem isUnitary_whiskerLeft_of_isUnitary (Y : C) {X : C} (f : X ⟶ X) [IsUnitary f] :
    IsUnitary (Y ◁ f) := by
  have h : (Y ◁ f)† = Y ◁ f† := by
    rw [← id_tensorHom, ← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom,
      DaggerCategory.dagger_id]
  exact ⟨by rw [h, ← MonoidalCategory.whiskerLeft_comp, IsUnitary.hom_dagger_id,
      MonoidalCategory.whiskerLeft_id],
    by rw [h, ← MonoidalCategory.whiskerLeft_comp, IsUnitary.dagger_hom_id,
      MonoidalCategory.whiskerLeft_id]⟩

/-- The crossings `braidAt c n i` of a unitary `c` are unitary.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem isUnitary_braidAt_hom {X : C} (c : X ⊗ X ≅ X ⊗ X) [IsUnitary c.hom] :
    ∀ (n i : ℕ), IsUnitary (braidAt c n i).hom
  | 0, _ => ⟨by simp [braidAt], by simp [braidAt]⟩
  | 1, _ => ⟨by simp [braidAt], by simp [braidAt]⟩
  | n + 2, i => by
    by_cases h : i = n
    · subst h
      rw [braidAt_hom_top]
      have := isUnitary_whiskerLeft_of_isUnitary (tensorPow X i) c.hom
      have := isUnitary_inv_of_isUnitary (α_ (tensorPow X i) X X)
      have h2 := isUnitary_comp_of_isUnitary (tensorPow X i ◁ c.hom) (α_ (tensorPow X i) X X).inv
      exact @isUnitary_comp_of_isUnitary _ _ _ _ _ _ _ _
        (IsDaggerMonoidal.isUnitary_associator _ _ _) h2
    · rw [braidAt_hom_of_ne c n i h]
      have := isUnitary_braidAt_hom c (n + 1) i
      exact isUnitary_whiskerRight_of_isUnitary _ X

end DaggerMonoidal

section Form

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C]

/-- The form (Hermitian only where † is conjugate-linear) on the ground state manifold
`V = Hom(t, X^{⊗n})`:
`⟨f, f'⟩ = f ≫ f'† ∈ End(t)` (for an absolutely simple `t` an element of `End(t) ≅ ℂ`; see
`anyonInner`). The source only states that `V` is a Hilbert space. This is the form of a dagger
category on its hom spaces. † is not required to be conjugate-linear here, so the form is
sesquilinear, and the group is unitary only where it is.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.1, unnumbered, p. 10.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def anyonForm (X t : C) (n : ℕ) (f f' : anyonSpace X t n) : t ⟶ t :=
  f ≫ f'†

/-- The unitary group `U(V)` of `V = Hom(t, X^{⊗n})`: the linear automorphisms `u` of `V` with
`⟨u f, u f'⟩ = ⟨f, f'⟩` for the form `anyonForm`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def anyonUnitaryGroup (X t : C) (n : ℕ) :
    Subgroup (anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) where
  carrier := {u | ∀ f f' : anyonSpace X t n,
    anyonForm X t n (u f) (u f') = anyonForm X t n f f'}
  one_mem' _ _ := rfl
  mul_mem' {u w} hu hw f f' := by
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    exact (hu (w f) (w f')).trans (hw f f')
  inv_mem' {u} hu f f' := by
    have e : ∀ x, u (u⁻¹ x) = x := fun x => by
      rw [← LinearEquiv.mul_apply, mul_inv_cancel]
      rfl
    have := hu (u⁻¹ f) (u⁻¹ f')
    rw [e, e] at this
    exact this.symm

/-- Membership in `anyonUnitaryGroup`: preserving the form.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem mem_anyonUnitaryGroup {X t : C} {n : ℕ}
    {u : anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n} :
    u ∈ anyonUnitaryGroup X t n ↔
      ∀ f f', anyonForm X t n (u f) (u f') = anyonForm X t n f f' :=
  Iff.rfl

/-- For an absolutely simple total charge `t`, the form `anyonForm` read as a complex number
through `End(t) ≅ ℂ`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def anyonInner (X t : C) (n : ℕ) [IsAbsolutelySimple ℂ t] (f f' : anyonSpace X t n) : ℂ :=
  IsAbsolutelySimple.scalar ℂ (anyonForm X t n f f')

/-- An element of `anyonUnitaryGroup` preserves the scalar form `anyonInner`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem anyonInner_of_mem {X t : C} {n : ℕ} [IsAbsolutelySimple ℂ t]
    {u : anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n} (hu : u ∈ anyonUnitaryGroup X t n)
    (f f' : anyonSpace X t n) : anyonInner X t n (u f) (u f') = anyonInner X t n f f' := by
  rw [anyonInner, anyonInner, hu f f']

/-- A homomorphism out of `B_n` lands in a subgroup once every generator `σ_i` does.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidGroup_map_mem_of_sigma {G : Type*} [Group G] {n : ℕ} (φ : BraidGroup n →* G)
    (H : Subgroup G) (h : ∀ i, φ (BraidGroup.sigma i) ∈ H) (g : BraidGroup n) : φ g ∈ H := by
  have htop : Subgroup.closure (Set.range (BraidGroup.sigma (n := n))) = ⊤ :=
    PresentedGroup.closure_range_of _
  have hle : Subgroup.closure (Set.range (BraidGroup.sigma (n := n))) ≤ H.comap φ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hle (by rw [htop]; exact Subgroup.mem_top g)

variable [BraidedCategory C] [IsDaggerBraided C]

/-- Each generator `σ_i` of `B_n` acts on `Hom(t, X^{⊗n})` by a unitary.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidGroupStatistics_sigma_mem (X t : C) (n : ℕ) (i : Fin (n - 1)) :
    braidGroupStatistics X t n (BraidGroup.sigma i) ∈ anyonUnitaryGroup X t n := by
  rw [mem_anyonUnitaryGroup]
  intro f f'
  rw [braidGroupStatistics_sigma]
  have := isUnitary_braidAt_hom (β_ X X) n i
  simp only [anyonForm, braidStatistics, braidRep, FreeGroup.lift_apply_of,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, DaggerCategory.dagger_comp,
    Category.assoc]
  rw [reassoc_of% (IsUnitary.hom_dagger_id (f := (braidAt (β_ X X) n i).hom))]

/-- In a dagger braided category, `ρ_{X,n}(g)` is unitary for every braid `g ∈ B_n`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidGroupStatistics_mem_anyonUnitaryGroup (X t : C) (n : ℕ) (g : BraidGroup n) :
    braidGroupStatistics X t n g ∈ anyonUnitaryGroup X t n :=
  braidGroup_map_mem_of_sigma _ _ (braidGroupStatistics_sigma_mem X t n) g

/-- The braid statistics `ρ_{X,n} : B_n → U(V(D²; X, …, X, t))` of an anyon `X` in a dagger
braided `ℂ`-linear category, `V = Hom(t, X^{⊗n})`, `U(V)` the automorphisms preserving the form
`f ≫ f'†`: `braidGroupStatistics` with its target cut down to `anyonUnitaryGroup`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def braidGroupUnitaryStatistics (X t : C) (n : ℕ) :
    BraidGroup n →* anyonUnitaryGroup X t n :=
  (braidGroupStatistics X t n).codRestrict _ (braidGroupStatistics_mem_anyonUnitaryGroup X t n)

/-- The bridge: `braidGroupUnitaryStatistics` is `braidGroupStatistics` in the unitary group.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem coe_braidGroupUnitaryStatistics (X t : C) (n : ℕ) (g : BraidGroup n) :
    (braidGroupUnitaryStatistics X t n g : anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) =
      braidGroupStatistics X t n g :=
  rfl

/-- The braid statistics preserve the form: `⟨ρ(g) f, ρ(g) f'⟩ = ⟨f, f'⟩` in `End(t)`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidGroupStatistics_anyonForm (X t : C) (n : ℕ) (g : BraidGroup n)
    (f f' : anyonSpace X t n) :
    anyonForm X t n (braidGroupStatistics X t n g f) (braidGroupStatistics X t n g f') =
      anyonForm X t n f f' :=
  braidGroupStatistics_mem_anyonUnitaryGroup X t n g f f'

/-- For an absolutely simple charge `t`, the braid statistics preserve the scalar form.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidGroupStatistics_anyonInner (X t : C) (n : ℕ) [IsAbsolutelySimple ℂ t]
    (g : BraidGroup n) (f f' : anyonSpace X t n) :
    anyonInner X t n (braidGroupStatistics X t n g f) (braidGroupStatistics X t n g f') =
      anyonInner X t n f f' :=
  anyonInner_of_mem (braidGroupStatistics_mem_anyonUnitaryGroup X t n g) f f'

end Form

section Positive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [DaggerCategory C]
  [IsAbsolutelySimple ℂ (𝟙_ C)] [IsUnitaryFusionCategory C]

open scoped ComplexOrder in
/-- In a unitary fusion category, for an absolutely simple total charge `t` the form on
`Hom(t, X^{⊗n})` is positive on nonzero vectors: `⟨f, f⟩ > 0` for `f ≠ 0`. (Through the mate
`𝟙 → ᘁt ⊗ X^{⊗n}` of `f`, whose square norm is `⟨f, f⟩` times that of the mate of `1_t`, both
positive by the class.)

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.1, unnumbered, p. 10.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem anyonInner_self_pos (X t : C) (n : ℕ) [IsAbsolutelySimple ℂ t]
    (f : anyonSpace X t n) (hf : f ≠ 0) : 0 < anyonInner X t n f f := by
  have hsc : ∀ {Z : C} [IsAbsolutelySimple ℂ Z] (φ : Z ⟶ Z),
      φ = IsAbsolutelySimple.scalar ℂ φ • 𝟙 Z := fun φ => by
    have := Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) φ)
    rw [Algebra.algebraMap_eq_smul_one] at this
    exact this.symm
  have huniq : ∀ {Z : C} [IsAbsolutelySimple ℂ Z] (c : ℂ),
      IsAbsolutelySimple.scalar ℂ (c • 𝟙 Z) = c := by
    intro Z _ c
    have h1 := hsc (c • 𝟙 Z)
    have h2 : (c - IsAbsolutelySimple.scalar ℂ (c • 𝟙 Z)) • 𝟙 Z = 0 := by
      rw [sub_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact (sub_eq_zero.mp h3).symm
    · exact absurd h3 (id_nonzero Z)
  have hdw : ∀ (Y : C) {A B : C} (φ : A ⟶ B), (Y ◁ φ)† = Y ◁ φ† := fun Y A B φ => by
    rw [← id_tensorHom, ← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom,
      DaggerCategory.dagger_id]
  let h := tensorLeftHomEquiv (𝟙_ C) (ᘁt) t t (ρ_ t).hom
  let g := tensorLeftHomEquiv (𝟙_ C) (ᘁt) t (tensorPow X n) ((ρ_ t).hom ≫ f)
  have hg : g = h ≫ (ᘁt) ◁ f := by
    simp only [g, h, tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have hE0 : ∀ (Z : C), tensorLeftHomEquiv (𝟙_ C) (ᘁt) t Z 0 = 0 := fun Z => by
    simp [tensorLeftHomEquiv]
  have hρ0 : (ρ_ t).hom ≠ 0 := fun h0 => id_nonzero t (by
    rw [← (ρ_ t).inv_hom_id, h0, Limits.comp_zero])
  have hρf0 : (ρ_ t).hom ≫ f ≠ 0 := fun h0 => hf (by
    rw [← Category.id_comp f, ← (ρ_ t).inv_hom_id, Category.assoc, h0, Limits.comp_zero])
  have hh0 : h ≠ 0 := fun h0 => hρ0 ((tensorLeftHomEquiv (𝟙_ C) (ᘁt) t t).injective
    (h0.trans (hE0 t).symm))
  have hg0 : g ≠ 0 := fun h0 => hρf0 ((tensorLeftHomEquiv (𝟙_ C) (ᘁt) t _).injective
    (h0.trans (hE0 _).symm))
  have hff := hsc (f ≫ f†)
  have hgg : g ≫ g† = IsAbsolutelySimple.scalar ℂ (f ≫ f†) • (h ≫ h†) := by
    rw [hg, DaggerCategory.dagger_comp, hdw, Category.assoc, ← Category.assoc ((ᘁt) ◁ f),
      ← MonoidalCategory.whiskerLeft_comp, hff, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      huniq]
  have hpg := IsUnitaryFusionCategory.positive g hg0
  have hph := IsUnitaryFusionCategory.positive h hh0
  rw [hgg, hsc (h ≫ h†), smul_smul, huniq] at hpg
  change 0 < IsAbsolutelySimple.scalar ℂ (f ≫ f†)
  rw [Complex.pos_iff] at hpg hph ⊢
  obtain ⟨hs1, hs2⟩ := hph
  obtain ⟨hp1, hp2⟩ := hpg
  simp only [Complex.mul_re, Complex.mul_im, ← hs2, mul_zero, sub_zero, zero_add] at hp1 hp2
  refine ⟨by nlinarith, ?_⟩
  exact ((mul_eq_zero.mp hp2.symm).resolve_right hs1.ne').symm

end Positive

section NonAbelian

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [BraidedCategory C]

/-- The anyon `X` is non-abelian when some image `ρ_{X,n}(B_n)` is non-commutative:
for some `n` and some simple total charge `t` (the label `X∞`), two braids have non-commuting
images on `Hom(t, X^{⊗n})`. Defined for an anyon, that is, a simple object `X` (see the source,
p. 9).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def IsNonAbelianAnyon (X : C) [Simple X] : Prop :=
  ∃ (n : ℕ) (t : C), Simple t ∧ ∃ g h : BraidGroup n,
    braidGroupStatistics X t n g * braidGroupStatistics X t n h ≠
      braidGroupStatistics X t n h * braidGroupStatistics X t n g

/-- `IsNonAbelianAnyon X` says that some image `ρ_{X,n}(B_n)`, `t` simple, is not commutative.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem isNonAbelianAnyon_iff_range (X : C) [Simple X] :
    IsNonAbelianAnyon X ↔ ∃ (n : ℕ) (t : C), Simple t ∧
      ¬ ∀ a ∈ (braidGroupStatistics X t n).range, ∀ b ∈ (braidGroupStatistics X t n).range,
        a * b = b * a := by
  constructor
  · rintro ⟨n, t, ht, g, h, hgh⟩
    exact ⟨n, t, ht, fun H => hgh (H _ ⟨g, rfl⟩ _ ⟨h, rfl⟩)⟩
  · rintro ⟨n, t, ht, H⟩
    refine ⟨n, t, ht, ?_⟩
    by_contra hc
    apply H
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    by_contra hne
    exact hc ⟨g, h, hne⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [BraidedCategory C] in
/-- If `c = z · 1`, every crossing `braidAt c n i` with `i + 2 ≤ n` is `z · 1`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidAt_hom_of_eq_smul {X : C} (c : X ⊗ X ≅ X ⊗ X) (z : ℂ)
    (hc : c.hom = z • 𝟙 (X ⊗ X)) :
    ∀ (n i : ℕ), i + 2 ≤ n → (braidAt c n i).hom = z • 𝟙 (tensorPow X n)
  | 0, _, h => by omega
  | 1, _, h => by omega
  | n + 2, i, h => by
    by_cases hin : i = n
    · subst hin
      rw [braidAt_hom_top, hc, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
      rfl
    · rw [braidAt_hom_of_ne c n i hin, braidAt_hom_of_eq_smul c z hc (n + 1) i (by omega),
        MonoidalLinear.smul_whiskerRight, id_whiskerRight]
      rfl

/-- If `c_{X,X} = z · 1`, each generator acts by `z`: `ρ_{X,n}(σ_i) f = z f`.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem braidGroupStatistics_sigma_of_braiding_eq_smul {X : C} (z : ℂ)
    (hc : (β_ X X).hom = z • 𝟙 (X ⊗ X)) (t : C) (n : ℕ) (i : Fin (n - 1))
    (f : anyonSpace X t n) : braidGroupStatistics X t n (BraidGroup.sigma i) f = z • f := by
  rw [braidGroupStatistics_sigma]
  simp only [braidStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp]
  rw [braidAt_hom_of_eq_smul (β_ X X) z hc n i (by omega), Linear.comp_smul, Category.comp_id]

/-- An anyon whose self-braiding is a scalar, `c_{X,X} = z · 1` (as for the invertible objects of
a pointed category), is abelian: every image `ρ_{X,n}(B_n)` is commutative.

See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
theorem not_isNonAbelianAnyon_of_braiding_eq_smul {X : C} [Simple X] (z : ℂ)
    (hc : (β_ X X).hom = z • 𝟙 (X ⊗ X)) : ¬ IsNonAbelianAnyon X := by
  rintro ⟨n, t, -, g, h, hgh⟩
  apply hgh
  have hcen : ∀ b, braidGroupStatistics X t n b ∈ Subgroup.center _ :=
    braidGroup_map_mem_of_sigma _ _ fun i => by
      rw [Subgroup.mem_center_iff]
      intro u
      ext f
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        braidGroupStatistics_sigma_of_braiding_eq_smul z hc,
        braidGroupStatistics_sigma_of_braiding_eq_smul z hc, map_smul]
  exact Subgroup.mem_center_iff.mp (hcen h) _

end NonAbelian

end MonoidalCategory

end CategoryTheory
