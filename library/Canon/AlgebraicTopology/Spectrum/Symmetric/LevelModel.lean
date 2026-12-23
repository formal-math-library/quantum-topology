import Canon.AlgebraicTopology.ModelCategory.Equivariant.ModelStructure
import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe w w' v u

open CategoryTheory Limits HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

variable {J : Type w} [Category.{w'} J]

/-- A levelwise colimit of a diagram `F : J ⥤ Sp^Σ` of symmetric spectra of simplicial sets: a
cocone `F ⟶ colim F` such that every level `(colim F)ₙ` is the colimit of the `F(j)ₙ` in pointed
simplicial sets, the structure maps being induced.
See more: Schwede, Symmetric spectra, Example 3.5.
Catalogue: ht-con-limits-and-colimits-of-spectra. -/
structure LevelwiseColimitCocone (F : J ⥤ SymmetricSpectrum.{u}) where
  /-- The cocone: the spectrum `colim F` with the maps `F(j) ⟶ colim F`. -/
  cocone : Cocone F
  /-- Level `n` of `colim F` is the colimit of the `F(j)ₙ` in pointed simplicial sets. -/
  isColimit : ∀ n, IsColimit ((ev n).mapCocone cocone)

/-- A levelwise limit of a diagram `F : J ⥤ Sp^Σ` of symmetric spectra of simplicial sets: a
cone `lim F ⟶ F` such that every level `(lim F)ₙ` is the limit of the `F(j)ₙ` in pointed
simplicial sets, the structure maps being induced.
See more: Schwede, Symmetric spectra, Example 3.5.
Catalogue: ht-con-limits-and-colimits-of-spectra. -/
structure LevelwiseLimitCone (F : J ⥤ SymmetricSpectrum.{u}) where
  /-- The cone: the spectrum `lim F` with the maps `lim F ⟶ F(j)`. -/
  cone : Cone F
  /-- Level `n` of `lim F` is the limit of the `F(j)ₙ` in pointed simplicial sets. -/
  isLimit : ∀ n, IsLimit ((ev n).mapCone cone)

end SSet.SymmetricSpectrum

namespace SymmetricSequence

variable (C : Type u) [Category.{v} C]

/-- The functor `SingleObj Σₙ ⥤ Σ` picking the object `n`, `γ ∈ Σₙ` going to `γ : n ≅ n`.
See more: Schwede, Symmetric spectra, Definition 3.3 (second bullet).
Catalogue: ht-def-strict-fibration-of-symmetric-spectra. -/
def permutationInclusion (n : ℕ) : SingleObj (Equiv.Perm (Fin n)) ⥤ PermutationCategory where
  obj _ := ⟨n⟩
  map γ := (γ : Fin n ≃ Fin n)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Level `n` of a symmetric sequence as a `Σₙ`-object of `C`: `Xₙ` with `γ` acting by `X.map γ`.
See more: Schwede, Symmetric spectra, Definition 3.3 (second bullet).
Catalogue: ht-def-strict-fibration-of-symmetric-spectra. -/
def levelAction (n : ℕ) : SymmetricSequence C ⥤ Action C (Equiv.Perm (Fin n)) :=
  (Functor.whiskeringLeft _ _ C).obj (permutationInclusion n) ⋙
    (Action.functorCategoryEquivalence C _).inverse

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C]
  [HasPullbacks C] [∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), HasLimitsOfShape (SingleObj H) C]
  [SimplicialCategory C]

/-- The strict fibrations (for `E n = EΣₙ`): maps `f` of symmetric sequences in `C` (the
underlying sequences of symmetric spectra in `C`) with every `fₙ : Xₙ ⟶ Yₙ` a strict
`Σₙ`-fibration.
See more: Schwede, Symmetric spectra, Definition 3.3 (second bullet).
Catalogue: ht-def-strict-fibration-of-symmetric-spectra. -/
def strictFibrations (E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))) :
    MorphismProperty (SymmetricSequence C) := fun _ _ f =>
  ∀ n, Action.strictFibrations C _ (E n) ((levelAction C n).map f)

end SymmetricSequence
