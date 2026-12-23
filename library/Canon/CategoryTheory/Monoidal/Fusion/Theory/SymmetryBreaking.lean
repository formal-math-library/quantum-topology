import Canon.CategoryTheory.Monoidal.Fusion.Theory
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.SymmetryAction
import Canon.AlgebraicTopology.SingularCohomology.Basic

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace MonoidalCategory

/-- Eckmann–Hilton: any two endomorphisms of the monoidal unit `𝟙_ D` commute.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose (auxiliary; the
printed notion is the Abelian group `Γ₂`).
Catalogue: qt-con-four-level-classification-of-symmetry-breaking. -/
theorem unitEndo_comm {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (f g : 𝟙_ D ⟶ 𝟙_ D) : f ≫ g = g ≫ f := by
  have hf : f = (λ_ (𝟙_ D)).inv ≫ (𝟙_ D ◁ f) ≫ (λ_ (𝟙_ D)).hom := by
    rw [id_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have hg : g = (ρ_ (𝟙_ D)).inv ≫ (g ▷ 𝟙_ D) ≫ (ρ_ (𝟙_ D)).hom := by
    rw [MonoidalCategory.whiskerRight_id]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have e : (λ_ (𝟙_ D)).hom ≫ (ρ_ (𝟙_ D)).inv = 𝟙 _ := by rw [unitors_equal, Iso.hom_inv_id]
  have e' : (ρ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).inv = 𝟙 _ := by rw [← unitors_equal, Iso.hom_inv_id]
  calc f ≫ g = (λ_ (𝟙_ D)).inv ≫ (𝟙_ D ◁ f) ≫ (g ▷ 𝟙_ D) ≫ (ρ_ (𝟙_ D)).hom := by
        conv_lhs => rw [hf, hg]
        simp only [Category.assoc, reassoc_of% e]
    _ = (ρ_ (𝟙_ D)).inv ≫ (g ▷ 𝟙_ D) ≫ (𝟙_ D ◁ f) ≫ (λ_ (𝟙_ D)).hom := by
        rw [whisker_exchange_assoc, unitors_inv_equal, ← unitors_equal]
    _ = g ≫ f := by
        conv_rhs => rw [hf, hg]
        simp only [Category.assoc, reassoc_of% e']

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [DaggerCategory C]

/-- `Γ₁`: the 1-morphisms of `Aut(C)` (`UnitaryBraidedAutTwoGroupoid C`) up to 2-isomorphism,
i.e. the unitary braided autoequivalences of `C` up to monoidal isomorphism, under composition.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-four-level-classification-of-symmetry-breaking. -/
abbrev SymmetryGammaOne : Type (max u v) :=
  (Skeleton (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C).FullSubcategory)ˣ

/-- `Γ₂`: the 2-automorphisms of the identity 1-morphism of `Aut(C)`, i.e. the monoidal natural
automorphisms of the identity functor of `C`; an Abelian group (`unitEndo_comm`).
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-four-level-classification-of-symmetry-breaking. -/
abbrev SymmetryGammaTwo : Type (max u v) :=
  Aut (𝟙_ (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C).FullSubcategory)

/-- `Γ₂` is Abelian.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-four-level-classification-of-symmetry-breaking. -/
instance symmetryGammaTwo_commGroup : CommGroup (SymmetryGammaTwo C) where
  mul_comm a b := Iso.ext (unitEndo_comm b.hom a.hom)

end MonoidalCategory

open MonoidalCategory in
/-- Symmetry-breaking data by effective dimension, for a braided `ℂ`-linear dagger category `C`
(the source: a unitary modular category; not assumed here) and a
topological group `G` (compactness not required): `0` an unbroken subgroup `H` (order parameter
in `G/H`), `1` `ω₁ : G → Γ₁`, `2` `ω₂ ∈ H²(BG, Γ₂)`, `3` nothing, `4` a class in `H⁴(BG, ℤ)`;
`Γ₁`, `Γ₂` are those of `Aut(C)`, and `H^n(BG, -)` is singular cohomology of `BG = |N G|`.
`ω₂` is recorded with untwisted coefficients `Γ₂` whatever `ω₁` is; the source defines it only
when the obstruction `ω₁` vanishes. Not claimed: the comparison with group cohomology for
discrete `G`, nor that `Γ₁`, `Γ₂` are finite. Not imposed: continuity of `ω₁`;
`ω₁*h = 0` (p. 106).
See more: (title not recorded) text, p. 105.
Catalogue: qt-con-four-level-classification-of-symmetry-breaking. -/
structure SymmetryBreakingData (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] (G : Type w) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] where
  /-- Dimension 0: the unbroken subgroup `H`; the order parameter takes values in `G ⧸ H`. -/
  unbroken : Subgroup G
  /-- Dimension 1: the action on superselection sectors, `ω₁ : G →* Γ₁`. -/
  sectorAction : G →* SymmetryGammaOne C
  /-- Dimension 2: the class `ω₂ ∈ H²(BG, Γ₂)` of the central extensions `G_a`. -/
  fractionalization : TopCat.singularCohomology (IsTopologicalGroup.classifyingSpace G)
    (Additive (SymmetryGammaTwo C)) 2
  /-- Dimension 4: the effective topological action, a class in `H⁴(BG, ℤ)`. -/
  topologicalAction : TopCat.singularCohomology (IsTopologicalGroup.classifyingSpace G) ℤ 4

end CategoryTheory
