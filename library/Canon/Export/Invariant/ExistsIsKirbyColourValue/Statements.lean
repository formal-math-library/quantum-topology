import Canon.ReshetikhinTuraev.ColourSum
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Framed links coloured by a Kirby colour have an evaluation
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

universe w v u

namespace Export

/-- Let `C` be a ribbon category over a field `k` and let `V` be a finite family of simple objects.
For every framed link in the 3-sphere the evaluation with all components coloured by the Kirby
colour `∑ᵢ (dim Vᵢ) Vᵢ` exists: the sum over the colourings by members of the family of the product
of the dimensions with the Reshetikhin–Turaev scalar of the coloured link.

Catalogue: qt-thm-w-export-exists-iskirbycolourvalue
Convention: ribbon category over `k` has `k`-bilinear tensor product and only scalars as endomorphisms of the unit, simple means having only scalar endomorphisms, and the family has a direct sum in the category, in which the multilinear extension is read; links in 3-space are read in the 3-sphere. -/
theorem exists_isColourSum (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
    (hunit : CategoryTheory.IsSimpleObject k (𝟙_ C)) {J : Type*} [Fintype J] (V : J → C)
    [HasBiproduct V] (hV : ∀ j, CategoryTheory.IsSimpleObject k (V j)) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ z : k, ReshetikhinTuraev.IsColourSum k θ V L z := by
  sorry

end Export
