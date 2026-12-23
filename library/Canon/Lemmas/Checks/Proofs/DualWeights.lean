/-
The involution of the weights of `sl(N)` is minus the longest element of the Weyl group.
-/
import Canon.Algebra.Vertex.SlAffine
import Canon.Bridge.Proofs.QuantumLie.TypeAOpposition
import Canon.Lemmas.FoamCategories.Webster.LongestWords

/-!
# The dual weight in type A

`CFT.dualWeight` reverses the coordinates of a weight of `sl(N)`. This is minus the action of the
longest element of the Weyl group, for every reduced word that spells it. So on dominant weights it
agrees with the dual weight `KLR.CupCap.dualWeight` of a Cartan datum, taken for type `A`.

## Main results

* `Checks.DualWeights.dualWeight_eq`: the involution is `λ ↦ -w₀ λ`.
* `Checks.DualWeights.natCast_dualWeight_eq`: agreement with the dual weight of a Cartan datum.
-/

namespace Checks.DualWeights

open QuantumGroup CartanDatum

variable {N : ℕ} {w : List (Fin (N - 1))}

/-- **The involution of the weights of `sl(N)`** is minus the longest element of the Weyl group. -/
theorem dualWeight_eq (hw : (typeA (N - 1)).IsLongestWord w) (x : Fin (N - 1) → ℤ) :
    CFT.dualWeight x = -(typeA (N - 1)).weightWord w x := by
  rw [hw.typeA_weightWord, neg_neg]
  rfl

/-- On dominant weights the involution is the dual weight of the Cartan datum of type `A`. -/
theorem natCast_dualWeight_eq (hw : (typeA (N - 1)).IsLongestWord w) (x : Fin (N - 1) → ℕ) :
    (fun i => (KLR.CupCap.dualWeight (typeA (N - 1)) w x i : ℤ)) =
      CFT.dualWeight fun i => (x i : ℤ) := by
  rw [dualWeight_eq (IsLongestWord.reverse _ hw)]
  exact funext fun i => FoamCat.Webster.natCast_dualWeight _ hw x i

end Checks.DualWeights
