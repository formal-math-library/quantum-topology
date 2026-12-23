/-
The Alexander function of a knot diagram as a sum of weights of the points of a state.
-/
import Canon.Grid.Grading
import Canon.Lemmas.Grid.Diagram
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Alexander function of a knot diagram, point by point

On a diagram of a knot the Alexander function is affine in the sum, over the points of a state, of
a weight of that point: the symmetrised count of the point against the `X`s minus the one against
the `O`s.  So a bound on it is a statement about a table of `n ^ 2` integers, which is much
cheaper to decide than the bound itself.

## Main results

* `KnotFloer.GenusOne.alexander_lt_one_iff_sum_weight`: the criterion.
-/

namespace KnotFloer.GenusOne

open Grid

variable {n : ℕ}

/-- The symmetrised count against `B` is additive over the points of a state. -/
theorem symPairCount_statePointsB_eq_sum (x : Equiv.Perm (Fin n)) (B : Finset (ℕ × ℕ)) :
    symPairCount (statePointsB x) B =
      ∑ i : Fin n, symPairCount {(2 * (i : ℕ), 2 * (x i : ℕ))} B := by
  have hinj : Set.InjOn (fun i : Fin n => (2 * (i : ℕ), 2 * (x i : ℕ)))
      ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ h
    exact Fin.ext (by simpa using congrArg Prod.fst h)
  simp only [symPairCount, pairCount, statePointsB, Finset.card_filter, Finset.sum_product,
    Finset.sum_image hinj, Finset.sum_singleton, Nat.cast_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := B)]

/-- The weight of the point `(i, j)`: its count against the `X`s minus that against the `O`s. -/
def alexanderWeight (G : Diagram n) (i j : Fin n) : ℤ :=
  symPairCount {(2 * (i : ℕ), 2 * (j : ℕ))} (markPoints G.X Finset.univ) -
    symPairCount {(2 * (i : ℕ), 2 * (j : ℕ))} (markPoints G.O Finset.univ)

/-- What is taken off twice the sum of the weights of a state to give four times the Alexander
function of a knot diagram.  It does not depend on the state. -/
def alexanderOffset (G : Diagram n) : ℤ :=
  symPairCount (markPoints G.X Finset.univ) (markPoints G.X Finset.univ) -
      symPairCount (markPoints G.X Finset.univ) (markPoints G.O Finset.univ) +
    (symPairCount (markPoints G.O Finset.univ) (markPoints G.X Finset.univ) -
      symPairCount (markPoints G.O Finset.univ) (markPoints G.O Finset.univ)) + 2 * ((n : ℤ) - 1)

/-- **The Alexander function of a knot diagram point by point.** -/
theorem alexander_eq_sum_weight (G : Diagram n) (hG : ∀ j k, G.comp j = G.comp k)
    (x : Equiv.Perm (Fin n)) (c : G.Component) :
    G.alexander x c =
      ((2 * ∑ i, alexanderWeight G i (x i) - alexanderOffset G : ℤ) : ℚ) / 4 := by
  have hcol : G.columns c = Finset.univ := Finset.eq_univ_of_forall fun j => by
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hG j i⟩
  simp only [Diagram.alexander, Diagram.numO, hcol, Finset.card_univ, Fintype.card_fin,
    alexanderWeight,
    alexanderOffset, Finset.sum_sub_distrib, ← symPairCount_statePointsB_eq_sum,
    Rat.mkRat_eq_div]
  push_cast
  ring

/-- A bound on the Alexander function, read off the weights. -/
theorem alexander_lt_one_iff_sum_weight (G : Diagram n) (hG : ∀ j k, G.comp j = G.comp k)
    (x : Equiv.Perm (Fin n)) (c : G.Component) :
    G.alexander x c < 1 ↔ 2 * ∑ i, alexanderWeight G i (x i) < alexanderOffset G + 4 := by
  rw [alexander_eq_sum_weight G hG x c, div_lt_one (by norm_num), ← sub_lt_iff_lt_add']
  exact_mod_cast Iff.rfl

/-- The Alexander function takes the value one, read off the weights. -/
theorem alexander_eq_one_iff_sum_weight (G : Diagram n) (hG : ∀ j k, G.comp j = G.comp k)
    (x : Equiv.Perm (Fin n)) (c : G.Component) :
    G.alexander x c = 1 ↔ 2 * ∑ i, alexanderWeight G i (x i) = alexanderOffset G + 4 := by
  rw [alexander_eq_sum_weight G hG x c, div_eq_one_iff_eq (by norm_num), ← sub_eq_iff_eq_add']
  exact_mod_cast Iff.rfl

end KnotFloer.GenusOne
