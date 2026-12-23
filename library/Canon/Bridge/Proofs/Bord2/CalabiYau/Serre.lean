/-
Serre automorphisms of a bundled symmetric monoidal bicategory and of its unbundled data.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Modification
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Serre

/-!
# Serre automorphisms in the two encodings

Duality data in a bundled symmetric monoidal bicategory `C` are duality data for
`Canon.Bridge.symMonData C`. The Serre automorphisms are then the same composites, and a transport
of duality data along a 1-cell is a lift to the duals with the same naturality cell.

## Main definitions and results

* `Canon.Bridge.toSerreData`: the duality data read in the unbundled structure.
* `Canon.Bridge.toEvalLift`: a transport of duality data as a lift.
* `Canon.Bridge.serrePasting_toEvalLift`: the naturality cells agree.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (C : SymMonBicat.{w, v, u})

/-- The square of the right unitor towards the object is the mate of that of its inverse. -/
theorem rightUnitorNat_mate_eq {a a' : C.carrier} (f : a ⟶ a') :
    BicatSquare.mate (e := symmEquiv (appEquiv C.monoidal.tensorUnit.rightUnitor a))
        (e' := symmEquiv (appEquiv C.monoidal.tensorUnit.rightUnitor a'))
        (C.monoidal.tensorUnit.rightUnitor.inv.naturality f) =
      C.monoidal.tensorUnit.rNat f :=
  ((symmEquiv C.monoidal.tensorUnit.rightUnitor).inv_naturality_eq_mateNatIso f).symm

/-- Duality data of a bundled symmetric monoidal bicategory, read in its unbundled data. -/
@[reducible]
def toSerreData (D : C.AdjointDualPair) :
    @SerreData C.carrier _ (symMonData C) D.pair.left :=
  letI := symMonData C
  { dual := D.pair.right
    ev := D.pair.ev
    coev := D.pair.coev
    zigzag := ⟨D.pair.cuspLeft⟩
    zigzag' := ⟨D.pair.cuspRight⟩
    evRight := D.evR
    adj := D.adj }

/-- The Serre automorphisms are the same composite. -/
theorem serreAutomorphism_toSerreData (D : C.AdjointDualPair) :
    @serreAutomorphism C.carrier _ (symMonData C) D.pair.left (toSerreData C D) = D.serre :=
  rfl

variable {C} {D D' : C.AdjointDualPair} {f : D.pair.left ⟶ D'.pair.left}

/-- A transport of duality data along a 1-cell, as a lift of the 1-cell to the duals. -/
@[reducible]
def toEvalLift (T : D.TransportAlong D' f) :
    @SerreData.EvalLift C.carrier _ (symMonData C) D.pair.left D'.pair.left f
      (toSerreData C D) (toSerreData C D') :=
  letI := symMonData C
  { dualMap := T.right
    evSquare := T.evSq
    evRightSquare := T.evRSq
    isMate := T.mate }

/-- The naturality cells of the Serre automorphisms agree. -/
theorem serrePasting_toEvalLift (T : D.TransportAlong D' f) :
    @serrePasting C.carrier _ (symMonData C) _ _ f _ _ (toEvalLift T) = T.serreNaturality := by
  letI := symMonData C
  have hid : ∀ {a b : C.carrier} (g : a ⟶ b),
      (MonoidalBicategory.FullyDualPair.sqId g).symm = BicatSquare.id g := fun g => Iso.ext rfl
  unfold serrePasting SymMonBicat.AdjointDualPair.TransportAlong.serreNaturality
  rw [hid f, hid T.right, associatorInvNat_eq]
  exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _
    (rightUnitorNat_mate_eq C f))))))

end Canon.Bridge
