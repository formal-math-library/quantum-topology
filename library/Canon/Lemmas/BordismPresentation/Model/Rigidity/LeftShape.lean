/-
The shape of the mate behind the left Frobeniusator.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.RightShape

/-!
# The shape of the left mate

The left Frobeniusator is the mate of an isomorphism `k` from `(a⁻¹ ≫ (m ⊗ 1)) ≫ m` onto
`(1 ⊗ m) ≫ m` under the fold of `m` and the cofold of `1 ⊗ m`, whose reversed copy is `1 ⊗ Δ`
matched by the reflection of the cylinder and the identity of `m`.  So the product model of this
mate is a shape of it.

## Main definitions

* `BordismPresentation.Rigidity.reversalSum Z S`: the matching of `1 ⊔ S` with `1` next to the
  reversed `S`.

## Main results

* `exists_mateData_leftMate`: the data of the model, and the mate has its shape.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

/-- A cylinder next to a bordism, matched with a cylinder next to the reversed bordism. -/
def reversalSum {m : ℕ} {M N : ClosedOrientedManifold m} (Z : ClosedOrientedManifold m)
    (S : BordismB M N) :
    (BordismB.sum (cylinder Z) S).carrier ≃ₜ
      (BordismB.sum (cylinder Z) (BordismB.reverse S)).carrier :=
  (cylinderFlip Z).toHomeomorph.sumCongr (Homeomorph.refl S.carrier)

/-- The matching carries the incoming ends to the outgoing ones. -/
theorem reversalSum_inCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    (Z : ClosedOrientedManifold m) (S : BordismB M N) (x : (Z.sum M).carrier) :
    reversalSum Z S ((BordismB.sum (cylinder Z) S).inCollar (halfLineMk 0, x)) =
      (BordismB.sum (cylinder Z) (BordismB.reverse S)).outCollar (halfLineMk 0, x) := by
  rcases x with x | x
  · exact congrArg Sum.inl (cylinderFlip_inCollar (M := Z) (halfLineMk 0, x))
  · rfl

/-- The matching carries the outgoing ends to the incoming ones. -/
theorem reversalSum_outCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    (Z : ClosedOrientedManifold m) (S : BordismB M N) (x : (Z.sum N).carrier) :
    reversalSum Z S ((BordismB.sum (cylinder Z) S).outCollar (halfLineMk 0, x)) =
      (BordismB.sum (cylinder Z) (BordismB.reverse S)).inCollar (halfLineMk 0, x) := by
  rcases x with x | x
  · exact congrArg Sum.inl (cylinderFlip_outCollar (M := Z) (halfLineMk 0, x))
  · rfl

/-- **The shape of the left mate** is a product model. -/
theorem exists_mateData_leftMate {B : BuildInput} (hB : B.IsCircleInput)
    {k : CollarDiffeo (M := circle.sum (circle.sum circle)) (N := circle)
      (glue (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
        (BordismB.sum B.mul (cylinder circle))) B.mul)
      (glue (BordismB.sum (cylinder circle) B.mul) B.mul)}
    (hk : leftAssocIso B.data = mapCyl k) :
    ∃ D : MateData (BordismB.sum (cylinder circle) (BordismB.reverse B.mul))
        (BordismB.sum (cylinder circle) B.mul)
        (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
          (BordismB.sum B.mul (cylinder circle))) B.mul (BordismB.reverse B.mul),
      D.r = reversalSum circle B.mul ∧ D.rg = reversalHomeo B.mul ∧ (∀ z, D.c z = k z) ∧
        HasShape (leftMate B.data) D.shape := by
  obtain ⟨ε₀, hε₀, hlevel⟩ := MateData.exists_level k
  obtain ⟨W, q, hW, hq⟩ := hB.epsilon
  obtain ⟨W', q', hW', hq'⟩ := hB.eta
  obtain ⟨Q, qQ, hQ, hqQ⟩ := exists_isCofoldShape_leftTensorCounit
    (x := B.data.epsilon) ⟨W, hW, isShapeOf_shapeOf W⟩ (isCofoldShape_of_isCofoldMap hq) circleObj
  let D : MateData (BordismB.sum (cylinder circle) (BordismB.reverse B.mul))
      (BordismB.sum (cylinder circle) B.mul)
      (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
        (BordismB.sum B.mul (cylinder circle))) B.mul (BordismB.reverse B.mul) :=
    { r := reversalSum circle B.mul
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
    rw [leftMate_eq B.data hk]
    refine D.hasShape (Qε := Q) (qε := qQ) hQ ?_ ⟨W', hW', isShapeOf_shapeOf W'⟩
      (isFoldShape_of_isFoldMap hq') _ ?_ ?_ ?_
    · exact hqQ
    · exact fun x => middleDiffeo_outer_left _ k B.data.comul x
    · exact fun y => middleDiffeo_outer_right _ k B.data.comul y
    · exact fun z => middleDiffeo_middleIncl _ k B.data.comul z
  · exact reversalSum_inCollar circle B.mul
  · exact reversalSum_outCollar circle B.mul

end BordismPresentation.Rigidity
