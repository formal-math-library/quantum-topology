/-
States at which searches through tilings break off.
-/
import Mathlib.Data.Nat.Notation

/-!
# States of searches through tilings

Searches that take long are cut into several ones.  They break off at some states, and other
searches begin there.  A state is given by the numbers of the arcs at the known parts and round the
holes.

## Main definitions

* `RefinedNotions.TilingSearch.states16_16`, `RefinedNotions.TilingSearch.states17_16`,
  `RefinedNotions.TilingSearch.states17_17`: the states.
-/

namespace RefinedNotions.TilingSearch

/-- States for sixteen crossings in sixteen parts. -/
def states16_16 : List (List (List ℕ) × List (List ℕ)) := [
  ([[14, 13, 12, 2], [11, 10, 9, 1], [8, 7, 6, 0]], [[14, 13, 12, 3, 4, 5, 8, 7, 6, 11, 10, 9]])]

/-- States for seventeen crossings in sixteen parts. -/
def states17_16 : List (List (List ℕ) × List (List ℕ)) := [
  ([[9, 13, 12, 2], [11, 10, 9, 1], [8, 7, 6, 0]], [[13, 12, 3, 4, 5, 8, 7, 6, 11, 10]])]

/-- States for seventeen crossings in seventeen parts. -/
def states17_17 : List (List (List ℕ) × List (List ℕ)) := [
  ([[12, 16, 15, 3], [14, 13, 12, 2], [11, 10, 9, 1], [8, 7, 6, 0]],
    [[16, 15, 4, 5, 8, 7, 6, 11, 10, 9, 14, 13]]),
  ([[17, 16, 15, 3], [9, 13, 12, 2], [11, 10, 9, 1], [8, 7, 6, 0]],
    [[17, 16, 15, 4, 5, 8, 7, 6, 11, 10, 13, 12]]),
  ([[12, 16, 15, 3], [9, 13, 12, 2], [11, 10, 9, 1], [8, 7, 6, 0]],
    [[16, 15, 4, 5, 8, 7, 6, 11, 10, 13]])]

end RefinedNotions.TilingSearch
