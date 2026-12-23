/-
Continuous piecewise linear functions on a closed interval.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
# Continuous piecewise linear functions on a closed interval

## Main definitions

* `piecewiseLinearFunctions a b`: the additive group of the continuous functions on `[a, b]` that
  are affine between finitely many break points.
-/

/-- The additive group `PL[a, b]` of the continuous piecewise linear real functions on the closed
interval `[a, b]`: the continuous functions `f` for which finitely many break points can be chosen
so that on every open interval without a break point `f` has the form `t ↦ m t + c`.

See more: oss-concordance-homomorphisms-knot p.9
Convention: piecewise linear means piecewise affine with finitely many pieces, and continuity is part of it; the end points of the interval may be any real numbers, the source's being `0` and `2`. -/
def piecewiseLinearFunctions (a b : ℝ) : AddSubgroup (Set.Icc a b → ℝ) where
  carrier := {f | Continuous f ∧ ∃ P : Finset ℝ, ∀ u v : ℝ, Disjoint (Set.Ioo u v) (↑P) →
    ∃ m c : ℝ, ∀ t : Set.Icc a b, (t : ℝ) ∈ Set.Ioo u v → f t = m * t + c}
  zero_mem' := ⟨continuous_const, ∅, fun _ _ _ => ⟨0, 0, fun t _ => by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf, P, hP⟩ ⟨hg, Q, hQ⟩
    refine ⟨hf.add hg, P ∪ Q, fun u v huv => ?_⟩
    rw [Finset.coe_union, Set.disjoint_union_right] at huv
    obtain ⟨m, c, hmc⟩ := hP u v huv.1
    obtain ⟨m', c', hmc'⟩ := hQ u v huv.2
    refine ⟨m + m', c + c', fun t ht => ?_⟩
    rw [Pi.add_apply, hmc t ht, hmc' t ht]
    ring
  neg_mem' := by
    rintro f ⟨hf, P, hP⟩
    refine ⟨hf.neg, P, fun u v huv => ?_⟩
    obtain ⟨m, c, hmc⟩ := hP u v huv
    refine ⟨-m, -c, fun t ht => ?_⟩
    rw [Pi.neg_apply, hmc t ht]
    ring
