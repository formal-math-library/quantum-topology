import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Geometry.Manifold.Bordism.OrientedPresentation

/-!
# The cusp inversion relations of oriented surfaces

The presentation of the oriented bordism bicategory has two generators at the point of each sign,
the cusp and the cusp in the opposite direction.  The cusp inversion relations say that they are
inverse to each other.

## Main results

* `Bordism.forall_isOrientedCuspInversionRelation_iff`: what the relations say of values of the
  generators.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Bordism

/-- **The cusp inversion relations** hold for values of the generators in a symmetric monoidal
bicategory exactly if, at each of the two points, the values of the two cusp generators are inverse
to each other. -/
theorem forall_isOrientedCuspInversionRelation_iff {N : SymMonBicat}
    (o : ULift.{1} Bool → N.carrier)
    (m : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}, BordTwoOrientedGen₁ a b →
      (N.evalWord o a ⟶ N.evalWord o b))
    (t : ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
      {f g : BinarySentence BordTwoOrientedGen₁ a b}, BordTwoOrientedGen₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)) :
    (∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
      {f g : BinarySentence BordTwoOrientedGen₁ a b} {p q : Paragraph @BordTwoOrientedGen₂ f g},
      IsOrientedCuspInversionRelation p q → N.evalParagraph o m t p = N.evalParagraph o m t q) ↔
    ∀ s : Bool, t (.cusp s) ≫ t (.cuspInv s) = 𝟙 _ ∧ t (.cuspInv s) ≫ t (.cusp s) = 𝟙 _ :=
  ⟨fun h s => ⟨h (.invCusp s), h (.cuspInv s)⟩, fun h _ _ _ _ _ _ hpq => match hpq with
    | .cuspInv s => (h s).2
    | .invCusp s => (h s).1⟩

end Bordism
