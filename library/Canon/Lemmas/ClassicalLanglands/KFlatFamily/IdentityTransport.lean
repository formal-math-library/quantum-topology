import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Pullback and pushforward along an identity

In a family of infinity-categories over schemes the identity is pullback and pushforward along an
identity.

## Main results

* `AlgebraicGeometry.Scheme.isFamilyPullback_id`, `isFamilyPushforward_id`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}} {q : E ⟶ operatorBase P}
  (hq : IsCoCartesianFibration q) (X : P.FullSubcategory)
include hq

/-- The identity is pullback along an identity. -/
theorem isFamilyPullback_id :
    IsAssociatedFunctor q (operatorBase.edge (𝟙 X) (𝟙 (FinPtd.of.{u + 1} 1))) (𝟙 _) := by
  have e : operatorBase.edge (𝟙 X) (𝟙 (FinPtd.of.{u + 1} 1)) = SSet.Edge.id _ :=
    SSet.Edge.ext (congrArg SSet.Edge.edge (nerve.edgeMk_id _))
  rw [e]
  exact isAssociatedFunctor_id hq _

/-- The identity is pushforward along an identity: it is right adjoint to the identity, which is
pullback. -/
theorem isFamilyPushforward_id :
    IsAssociatedFunctor q (operatorBase.edge (𝟙 X) (𝟙 (FinPtd.of.{u + 1} 1))) (𝟙 _) ∧
      ∃ h : SSet.Quasicategory (fibre q (operatorBase.pt X 1) : SSet.{u + 1}),
        Nonempty (type_of% (InfinityCat.Adjunction.identity ⟨_, h⟩)) :=
  have : InnerFibration q := hq.1
  have h : SSet.Quasicategory (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) := inferInstance
  ⟨isFamilyPullback_id hq X, h, ⟨InfinityCat.Adjunction.identity ⟨_, h⟩⟩⟩

end AlgebraicGeometry.Scheme
