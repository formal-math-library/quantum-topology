/-
The operations of the two sides of a trident on common names.
-/
import Canon.Lemmas.BorderedKnot.Duality.Inverse
import Canon.Lemmas.BorderedKnot.Invariance.RowPairs
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Frame

/-!
# The families of a trident

The operations of the two box products are families on the generators of the first side, with
values over a common set of upward points, and so is the correction of the bijection.

This file contains auxiliary definitions for later lemmas only.

## Main definitions

* `BorderedKnot.TridentWindow.sideOp`, `BorderedKnot.TridentWindow.otherOp`: the operations.
* `BorderedKnot.TridentWindow.correction`: the correction.
-/

namespace BorderedKnot.TridentWindow

open Duality DAOperations

variable {m k o : ℕ} {S T : Finset ℕ}

open Classical in
noncomputable instance (low : Bool) : Fintype (TridentGen m k o low) :=
  Fintype.ofEquiv _ (boxGen (S := ∅) (u := true) true low).symm

/-- The operations of one side over a given set of upward points. -/
noncomputable def sideOp (p low u : Bool)
    (hT : (maximumPoints (o + maxPos low) u S).image
      (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T) :
    Family (TridentGen m k o low) (m + 2) (k + 1) T m k S :=
  fun g as g' => castAlgebra hT
    ((tridentBox p m k S o low u).op (boxGen p low g) as (boxGen p low g'))

/-- The operations of the second side on the generators of the first. -/
noncomputable def otherOp (p u : Bool) (hom : o + 3 ≤ m + 2)
    (hT : (maximumPoints (o + maxPos true) u S).image
      (Equiv.swap (o + crossPos true) (o + crossPos true + 1)) = T) :
    Family (TridentGen m k o false) (m + 2) (k + 1) T m k S :=
  fun g as g' => sideOp p true u hT (flipSide hom g) as (flipSide hom g')

/-- The correction as a family, without inputs. -/
noncomputable def correction (p u : Bool) (T : Finset ℕ) :
    Family (TridentGen m k o false) (m + 2) (k + 1) T m k S :=
  fun g as g' => match as with
    | [] => perturbation T p u g g'
    | _ => 0

end BorderedKnot.TridentWindow
