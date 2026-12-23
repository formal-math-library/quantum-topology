/-
The one-dimensional modules of the two parts of the library correspond.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.WeightModuleTensor
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.LineBraiding

/-!
# The one-dimensional modules

The one-dimensional modules of the two parts of the library correspond by the coordinate; in particular the
module `σ ^ k` goes to the line of its index.

## Main definitions

* `CGP.Bridge.oneDimIso`: the one-dimensional modules of the two parts of the library correspond.
* `CGP.Bridge.sigmaIndex`: the index of the line of `σ ^ k`.
* `CGP.Bridge.sigmaLineIso`: the module `σ ^ k` goes to that line.
-/

noncomputable section

open CategoryTheory
open QuantumGroup UnrolledSl2
open Canon.UnrolledWeightModule (lineModule)

namespace CGP.Bridge

variable {r : ℕ}

/-- The index of the line of `σ ^ k`: `k` for even `r` and `2 k` for odd `r`. -/
def sigmaIndex (r : ℕ) (k : ℤ) : ℤ := if Even r then k else 2 * k

theorem sigmaIndex_zero : sigmaIndex r 0 = 0 := by simp [sigmaIndex]

theorem sigmaIndex_add (k l : ℤ) :
    sigmaIndex r (k + l) = sigmaIndex r k + sigmaIndex r l := by
  unfold sigmaIndex
  split_ifs <;> ring

variable [r.AtLeastTwo]

/-- The action on a line through the coordinate of a module of one dimension. -/
theorem oneDim_action (n : ℤ) (u : Canon.UnrolledQuantumGroup.Carrier r) (v : Fin 1 → ℂ) :
    restrictedAction (oneDimModule r n) u v =
      Canon.UnrolledQuantumGroup.lineCharacter r n u • v := by
  suffices h : restrictedAction (oneDimModule r n) =
      (Algebra.ofId ℂ (Module.End ℂ (Fin 1 → ℂ))).comp
        (Canon.UnrolledQuantumGroup.lineCharacter r n) from
    (congrArg (fun f => f u v) h).trans rfl
  ext1 <;>
    simp only [restrictedAction, AlgHom.comp_apply,
      Canon.UnrolledQuantumGroup.lineCharacter, Canon.UnrolledQuantumGroup.lift_E,
      Canon.UnrolledQuantumGroup.lift_F, Canon.UnrolledQuantumGroup.lift_H,
      Canon.UnrolledQuantumGroup.lift_K, Canon.UnrolledQuantumGroup.lift_Kinv] <;>
    refine LinearMap.ext fun w => funext fun i => ?_
  · refine (highestWeightRep_E_apply _ w i).trans ?_
    rw [dif_neg (by omega)]; simp
  · refine (highestWeightRep_F_apply _ w i).trans ?_
    rw [if_neg (by omega)]; simp
  · refine (highestWeightRep_H_apply _ w i).trans ?_
    simp [Subsingleton.elim i 0]; ring
  · refine (highestWeightRep_K_apply _ w i).trans ?_
    simp [Subsingleton.elim i 0]; exact Or.inl rfl
  · refine (highestWeightRep_Kinv_apply _ w i).trans ?_
    simp [Subsingleton.elim i 0]; exact Or.inl rfl

/-- **The one-dimensional modules correspond**, by the coordinate. -/
def oneDimIso (n : ℤ) :
    toOtherObj (oneDimModule r n) ≅ lineModule r n :=
  ObjectProperty.isoMk _ <|
    Canon.FinDimModule.isoMk (LinearEquiv.funUnique (Fin 1) ℂ ℂ).toFGModuleCatIso fun u =>
      LinearMap.ext fun v => (congrArg (fun w : Fin 1 → ℂ => w default) (oneDim_action n u v)).trans
        rfl

/-- The module `σ ^ k` goes to the line of its index. -/
def sigmaLineIso (k : ℤ) :
    toOtherObj (sigmaModule r k) ≅ lineModule r (sigmaIndex r k) :=
  oneDimIso (sigmaIndex r k)

end CGP.Bridge
