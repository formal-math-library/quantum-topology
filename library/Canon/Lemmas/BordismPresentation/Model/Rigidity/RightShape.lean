/-
The shape of the mate behind the right Frobeniusator.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Equation
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateShape
import Canon.Lemmas.BordismPresentation.Model.Rigidity.TensorCofold

/-!
# The shape of the right mate

The right Frobeniusator is the mate of an isomorphism `k` from `(a ≫ (1 ⊗ m)) ≫ m` onto
`(m ⊗ 1) ≫ m` under the fold of `m` and the cofold of `m ⊗ 1`, whose reversed copy is `Δ ⊗ 1`
matched by the identity of `m` and the reflection of the cylinder.  So the product model of this
mate is a shape of it.

## Main definitions

* `BordismPresentation.Rigidity.sumReversal S Z`: the matching of `S ⊔ 1` with the reversed
  `S` next to `1`.

## Main results

* `exists_mateData_rightMate`: the data of the model, and the mate has its shape.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

/-- A bordism, matched with its reversal by the identity of the points. -/
def reversalHomeo {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) :
    S.carrier ≃ₜ (BordismB.reverse S).carrier :=
  Homeomorph.refl S.carrier

/-- A bordism next to a cylinder, matched with the reversed bordism next to a cylinder. -/
def sumReversal {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
    (Z : ClosedOrientedManifold m) :
    (BordismB.sum S (cylinder Z)).carrier ≃ₜ
      (BordismB.sum (BordismB.reverse S) (cylinder Z)).carrier :=
  (Homeomorph.refl S.carrier).sumCongr (cylinderFlip Z).toHomeomorph

/-- The matching carries the incoming ends to the outgoing ones. -/
theorem sumReversal_inCollar {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
    (Z : ClosedOrientedManifold m) (x : (M.sum Z).carrier) :
    sumReversal S Z ((BordismB.sum S (cylinder Z)).inCollar (halfLineMk 0, x)) =
      (BordismB.sum (BordismB.reverse S) (cylinder Z)).outCollar (halfLineMk 0, x) := by
  rcases x with x | x
  · rfl
  · exact congrArg Sum.inr (cylinderFlip_inCollar (M := Z) (halfLineMk 0, x))

/-- The matching carries the outgoing ends to the incoming ones. -/
theorem sumReversal_outCollar {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
    (Z : ClosedOrientedManifold m) (x : (N.sum Z).carrier) :
    sumReversal S Z ((BordismB.sum S (cylinder Z)).outCollar (halfLineMk 0, x)) =
      (BordismB.sum (BordismB.reverse S) (cylinder Z)).inCollar (halfLineMk 0, x) := by
  rcases x with x | x
  · rfl
  · exact congrArg Sum.inr (cylinderFlip_outCollar (M := Z) (halfLineMk 0, x))

/-- The homeomorphism of an isomorphism of bordisms. -/
abbrev toHomeo {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (p : CollarDiffeo S T) : S.carrier ≃ₜ T.carrier :=
  p.toDiffeomorph.toHomeomorph

/-- **The shape of the right mate** is a product model. -/
theorem exists_mateData_rightMate {B : BuildInput} (hB : B.IsCircleInput)
    {k : CollarDiffeo (M := (circle.sum circle).sum circle) (N := circle)
      (glue (glue ((BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj)
        (BordismB.sum (cylinder circle) B.mul)) B.mul)
      (glue (BordismB.sum B.mul (cylinder circle)) B.mul)}
    (hk : rightAssocIso B.data = mapCyl k) :
    ∃ D : MateData (BordismB.sum (BordismB.reverse B.mul) (cylinder circle))
        (BordismB.sum B.mul (cylinder circle))
        (glue ((BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj)
          (BordismB.sum (cylinder circle) B.mul)) B.mul (BordismB.reverse B.mul),
      D.r = sumReversal B.mul circle ∧ D.rg = reversalHomeo B.mul ∧ (∀ z, D.c z = k z) ∧
        HasShape (rightMate B.data) D.shape := by
  obtain ⟨ε₀, hε₀, hlevel⟩ := MateData.exists_level k
  obtain ⟨W, q, hW, hq⟩ := hB.epsilon
  obtain ⟨W', q', hW', hq'⟩ := hB.eta
  obtain ⟨Q, qQ, hQ, hqQ⟩ := exists_isCofoldShape_rightTensorCounit
    (x := B.data.epsilon) ⟨W, hW, isShapeOf_shapeOf W⟩ (isCofoldShape_of_isCofoldMap hq) circleObj
  let D : MateData (BordismB.sum (BordismB.reverse B.mul) (cylinder circle))
      (BordismB.sum B.mul (cylinder circle))
      (glue ((BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj)
        (BordismB.sum (cylinder circle) B.mul)) B.mul (BordismB.reverse B.mul) :=
    { r := sumReversal B.mul circle
      r_inCollar := ?_
      r_outCollar := ?_
      rg := reversalHomeo B.mul
      rg_inCollar := fun _ => rfl
      rg_outCollar := fun _ => rfl
      c := toHomeo k
      δ := ε₀ / 2
      δ_pos := half_pos hε₀
      c_inCollar := (hlevel _ (half_lt_self hε₀)).1
      c_outCollar := (hlevel _ (half_lt_self hε₀)).2 }
  · refine ⟨D, rfl, rfl, fun _ => rfl, ?_⟩
    rw [rightMate_eq B.data hk]
    refine D.hasShape (Qε := Q) (qε := qQ) hQ ?_ ⟨W', hW', isShapeOf_shapeOf W'⟩
      (isFoldShape_of_isFoldMap hq') _ ?_ ?_ ?_
    · exact hqQ
    · exact fun x => middleDiffeo_outer_left _ k B.data.comul x
    · exact fun y => middleDiffeo_outer_right _ k B.data.comul y
    · exact fun z => middleDiffeo_middleIncl _ k B.data.comul z
  · exact sumReversal_inCollar B.mul circle
  · exact sumReversal_outCollar B.mul circle

end BordismPresentation.Rigidity
