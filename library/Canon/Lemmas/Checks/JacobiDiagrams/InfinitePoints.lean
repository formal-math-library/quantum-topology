/-
The space of Jacobi diagrams on infinitely many points.
-/
import Canon.Jacobi.Space

/-!
# Jacobi diagrams on infinitely many points

A graph is finite, so no graph has a univalent vertex at each of infinitely many points.

## Main results

* `Checks.JacobiDiagrams.subsingleton_space`: on infinitely many points the space of diagrams is
  zero.
-/

namespace Checks.JacobiDiagrams

open Jacobi

/-- **On infinitely many points the space of diagrams is zero.** -/
theorem subsingleton_space (R : Type*) [CommRing R] (L : Type*) [DecidableEq L] [Infinite L] :
    Subsingleton (Space R L) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using Space.induction_on with
  | h0 => rfl
  | hof n D => exact absurd D.finite_legs (not_finite_iff_infinite.2 inferInstance)
  | hadd x y hx hy => rw [hx, hy, add_zero]
  | hsmul r x hx => rw [hx, smul_zero]

end Checks.JacobiDiagrams
