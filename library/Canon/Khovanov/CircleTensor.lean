/-
The Khovanov chains of a diagram with a disjoint circle added.
-/
import Canon.Khovanov.Homology
import Canon.Diagram.Resolve
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Adding a disjoint circle in the Khovanov complex

The enhanced states of the diagram `D.addLoop`, which is `D` together with a disjoint circle
without crossings, are the enhanced states of `D` together with a label `1` or `x` on the new
circle.  So the chains of `D.addLoop` are the tensor product of the chains of `D` with the free
module `A` on `1` and `x`, which is carried by the dual numbers `R[ε]` with `x = ε`.

## Main definitions

* `KhovanovB.EnhancedState.removeLoop`: the enhanced state of `D` given by an enhanced state of
  `D.addLoop`, by forgetting the added circle;
* `KhovanovB.circleTensor R D`: the linear map from the chains of `D` tensor `R[ε]` to the chains
  of `D.addLoop`.
-/

namespace KhovanovB

open Diagram TensorProduct

/-- A circle of a state of `D` as a circle of the same state of `D.addLoop`: the circles through
the crossings are the same, and the components without crossings of `D` come first among those
of `D.addLoop`. -/
def addLoopCircle (D : PD) (s : D.State) : D.Circle s → D.addLoop.Circle s :=
  Sum.elim (fun d => D.addLoop.dartCircle s d.1) (fun l => D.addLoop.loopCircle s l.castSucc)

/-- The enhanced state of `D` that an enhanced state of `D.addLoop` gives by forgetting the added
circle and its label. -/
def EnhancedState.removeLoop {D : PD} (S : EnhancedState D.addLoop) : EnhancedState D where
  state := S.state
  label := fun C => S.label (addLoopCircle D S.state C)

/-- The identification of the Khovanov chains of `D.addLoop`, the diagram `D` together with a
disjoint circle, with the tensor product of the chains of `D` and of the algebra `A` with basis
`1`, `x`, carried by the dual numbers with `x = ε`: the tensor `y ⊗ (r + r' ε)` is sent to the
chain whose value at an enhanced state `S` of `D.addLoop` is the value of `y` at `S` with the
added circle forgotten, times `r` if the added circle is labelled `1` and times `r'` if it is
labelled `x`.  So `y ⊗ 1` labels the added circle by `1` and `y ⊗ ε` labels it by `x`.

See more: Lee, An endomorphism of the Khovanov invariant (2005), §2.2.2
Convention: the chains of the diagram are the left tensor factor and the algebra of the added circle the right one; the added circle is the last component without crossings. -/
def circleTensor (R : Type*) [CommRing R] (D : PD) :
    (EnhancedState D → R) ⊗[R] DualNumber R →ₗ[R] (EnhancedState D.addLoop → R) :=
  TensorProduct.lift
    (LinearMap.mk₂ R
      (fun (y : EnhancedState D → R) (p : DualNumber R) (S : EnhancedState D.addLoop) =>
        y S.removeLoop *
          (if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true then
            TrivSqZeroExt.snd p
          else TrivSqZeroExt.fst p))
      (fun y y' p => by
        funext S
        simp only [Pi.add_apply, add_mul])
      (fun r y p => by
        funext S
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun y p p' => by
        funext S
        simp only [Pi.add_apply]
        split_ifs <;> simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, mul_add])
      (fun r y p => by
        funext S
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;>
          simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_smul, smul_eq_mul,
            mul_left_comm]))

end KhovanovB
