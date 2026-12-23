import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers

/-!
# Targets of local maps

A target is an injectively fibrant diagram along whose local monomorphisms restriction is a
trivial fibration, such as the cobar construction on a symmetric monoidal complete Segal space.

## Main definitions

* `CobordismLow.DimensionOne.IsTarget G`: a diagram which sees local monomorphisms as trivial.

## Main results

* `CobordismLow.DimensionOne.isTarget_model`: the cobar construction is a target.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CobordismLow.DimensionOne

open Local

/-- A diagram is a target when it is injectively fibrant and restriction of maps into it along
every local monomorphism is a trivial fibration. -/
structure IsTarget (G : Diagram) : Prop where
  fibrant : Canon.IsInjectivelyFibrant G
  rlp {X Y : Diagram} (α : X ⟶ Y) [Mono α] (h : IsLocal α) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Canon.mapSpace.precomp α G)

/-- The cobar construction on a symmetric monoidal complete Segal space is a target. -/
theorem isTarget_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidalComplete C) : IsTarget (model C) :=
  let hT := isTarget_of_isSymmetricMonoidalComplete hC
  ⟨isInjectivelyFibrant_model hT, fun _ _ h ↦ h.rlp_precomp hT⟩

namespace IsTarget

variable {G X Y : Diagram}

/-- Restriction along a monomorphism of maps into a target is a fibration. -/
theorem fibration_precomp (hG : IsTarget G) (α : X ⟶ Y) [Mono α] :
    Fibration (Canon.mapSpace.precomp α G) :=
  Canon.mapSpace.fibration_precomp α hG.fibrant

/-- The maps into a target form a Kan complex. -/
theorem kanComplex (hG : IsTarget G) (X : Diagram) : SSet.KanComplex (Canon.mapSpace X G) :=
  Canon.mapSpace.kanComplex hG.fibrant

end IsTarget

end CobordismLow.DimensionOne
