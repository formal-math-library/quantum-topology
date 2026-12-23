import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LeftFibrationClassifier
import Canon.Lemmas.InfinityCat.TwistedArrow.LeftFibration
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# The Yoneda embedding exists

The twisted arrows of a small quasicategory `C` form a left fibration over `Cᵒᵖ × C` with small
sets of simplices, so they are classified by a functor to spaces; its adjoint is a Yoneda
embedding.

See more: Lurie, *Higher topos theory*, Section 5.1.3; *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `SSet.leftFibrations_twistedDiagonal`
* `InfinityFoundations.exists_isYonedaEmbedding`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe w u

noncomputable section

namespace SSet

/-- The twisted arrows of a quasicategory form a left fibration. -/
theorem leftFibrations_twistedDiagonal (C : SSet.{u}) [Quasicategory C] :
    leftFibrations (twistedDiagonal C) := by
  rintro _ _ _ ⟨i, hi⟩
  exact TwistedArrow.isLeftFibration_twistedDiagonal C _ i hi

end SSet

namespace InfinityFoundations

/-- A small infinity-category has a Yoneda embedding. -/
theorem exists_isYonedaEmbedding (C : SSet.{w + 1}) [SSet.Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] :
    ∃ j : C ⟶ SSet.presheaves.{w} C, IsYonedaEmbedding j := by
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory (C.op ⊗ C) := SSet.quasicategory_tensor
  have : ∀ n, Small.{w} ((SSet.edgewiseSubdivision.obj C).obj n) := fun n ↦
    inferInstanceAs (Small.{w} (C.obj _))
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces (SSet.twistedDiagonal C)
    (SSet.leftFibrations_twistedDiagonal C)
  refine ⟨curry F, ?_⟩
  rwa [IsYonedaEmbedding, adjointFunctor, evaluation, ← uncurry_eq, uncurry_curry]

end InfinityFoundations
