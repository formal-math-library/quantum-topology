/-
Framed links coloured by a Kirby colour have an evaluation: proof.
-/
import Canon.Export.Invariant.ExistsIsKirbyColourValue.Statements
import Canon.Lemmas.Braid.ClosureFraming

/-!
# Framed links coloured by a Kirby colour have an evaluation: proof

Every framed link in the 3-sphere is the closure of a braid word with its blackboard framing, and
the colour sum of that word is a value.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

universe w v u

namespace Export

/-- A framed link coloured by a Kirby colour has an evaluation.

Route: Alexander's theorem with kinks for the framings
(`Knot.IntFramedLink.exists_isFramedClosure`), and the definition of the colour sum on a word.
Departure: the simplicity of the unit and of the colours is not used. -/
theorem exists_isColourSum_proved (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
    (_hunit : CategoryTheory.IsSimpleObject k (𝟙_ C)) {J : Type*} [Fintype J] (V : J → C)
    [HasBiproduct V] (_hV : ∀ j, CategoryTheory.IsSimpleObject k (V j)) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ z : k, ReshetikhinTuraev.IsColourSum k θ V L z := by
  obtain ⟨n, word, e, h⟩ := L.exists_isFramedClosure
  exact ⟨_, hθ, n, word, e, h, rfl⟩

end Export
