import Canon.Lemmas.Complexity.UniversalBQP.PromiseProblems

/-!
# BQP-completeness does not depend on the gate set

The problem of computing a function on bit strings is BQP-complete over one universal gate set with
efficiently computable entries if and only if it is BQP-complete over any other one.

## Main results

* `Complexity.isBQPHard_congr_gateSet`: the gate set in BQP-hardness.
* `Complexity.isBQPComplete_congr_gateSet`: the gate set in BQP-completeness.
-/

namespace Complexity

open Quantum

variable {K N : ℕ} {H : Fin K → Gate} {G : Fin N → Gate}

/-- **BQP-hardness and the gate set.** A search problem is BQP-hard (`Complexity.IsBQPHard`) over
one universal gate set with efficiently computable entries if and only if it is BQP-hard over any
other one. -/
theorem isBQPHard_congr_gateSet (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {Γ Γ' : Type}
    {R : List Γ → List Γ' → Prop} : IsBQPHard H R ↔ IsBQPHard G R := by
  have h (Y No : Set (List Bool)) : InPromiseBQP H Y No ↔ InPromiseBQP G Y No :=
    (inPromiseBQP_iff_of_half_lt hH hHc hG hGc (by norm_num) (by norm_num) :
      _ ↔ InBQP.SolvedWith G (1 - 1 / 3) _)
  simp only [IsBQPHard, h]

/-- **BQP-completeness and the gate set.** The problem of computing a function on bit strings is
BQP-complete (`Complexity.IsBQPComplete`) over one universal gate set with efficiently computable
entries if and only if it is BQP-complete over any other one. -/
theorem isBQPComplete_congr_gateSet (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {f : List Bool → List Bool} :
    (IsBQPComplete H fun x y => y = f x) ↔ IsBQPComplete G fun x y => y = f x :=
  and_congr ⟨.of_isUniversalGateSet hG hGc hHc, .of_isUniversalGateSet hH hHc hGc⟩
    (isBQPHard_congr_gateSet hH hHc hG hGc)

end Complexity
