/-
The iterated exponential is a tower of twos.
-/
import Canon.Diagram.MoveBound

/-!
# The iterated exponential as a tower of twos

Coward and Lackenby write the bound on the number of Reidemeister moves as a tower of twos: `k`
twos, each the base of all that stands above it, with a number `x` at the top.

* `Checks.ExponentialTower.iteratedExp_eq_foldr`: the iterated exponential is this tower.
-/

namespace Checks.ExponentialTower

/-- The iterated exponential `exp⁽ᵏ⁾(x)` is the tower `2 ^ (2 ^ (⋯ ^ (2 ^ x)))` of height `k` with
`x` at the top: the list of `k` twos, each raised to the value of what follows it. -/
theorem iteratedExp_eq_foldr (k x : ℕ) :
    Diagram.iteratedExp k x = (List.replicate k 2).foldr (· ^ ·) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldr_cons, ← ih]
    exact Function.iterate_succ_apply' _ k x

end Checks.ExponentialTower
