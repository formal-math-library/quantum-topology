import Canon.Lemmas.FoundationalLemmas.FixedPoints.PairLifting
import Mathlib.Algebra.BigOperators.Field

/-!
# Lifting against the boundary of a simplex

The standard simplex and its boundary are neighbourhood retracts of the space of all coordinates,
so a weak homotopy equivalence lifts against the pair up to homotopy.

## Main result

* `ComplementaryLemmas.SingularTheory.liftsUpToHomotopy_simplex`
-/

universe u

open Set Topology FoundationalLemmas.FixedPoints

namespace ComplementaryLemmas.SingularTheory

variable {n : ℕ}

/-- The positive part of a point divided by the sum of its coordinates is a retraction to the
simplex. -/
theorem isNbhdRetract_simplex : RealAlgebraic.IsNbhdRetract (stdSimplex ℝ (Fin (n + 1))) := by
  let s : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ j, max (x j) 0
  have hs : Continuous s := by fun_prop
  refine ⟨{x | 0 < s x}, isOpen_lt continuous_const hs, fun x hx => ?_,
    fun x i => max (x i) 0 / s x,
    continuousOn_pi.2 fun i => ContinuousOn.div (by fun_prop) hs.continuousOn fun x hx => hx.ne',
    fun x hx => ⟨fun i => div_nonneg (le_max_right _ _) (le_of_lt hx), ?_⟩, fun x hx => ?_⟩
  · have h : s x = 1 := (Finset.sum_congr rfl fun j _ => max_eq_left (hx.1 j)).trans hx.2
    exact zero_lt_one.trans_eq h.symm
  · exact (Finset.sum_div _ _ _).symm.trans (div_self hx.ne')
  · have h : s x = 1 := (Finset.sum_congr rfl fun j _ => max_eq_left (hx.1 j)).trans hx.2
    funext i
    exact (congrArg (max (x i) 0 / ·) h).trans ((div_one _).trans (max_eq_left (hx.1 i)))

/-- The least coordinate of a point. -/
noncomputable def least (x : Fin (n + 1) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

/-- A point minus its least coordinate divided by the sum of the coordinates is a retraction to the
boundary of the simplex. -/
theorem isNbhdRetract_boundary :
    RealAlgebraic.IsNbhdRetract {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ a, x a = 0} := by
  have hm : Continuous (least (n := n)) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => continuous_apply i
  have hle (x : Fin (n + 1) → ℝ) (j) : 0 ≤ x j - least x :=
    sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ j))
  let s : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ j, (x j - least x)
  have hs : Continuous s := by fun_prop
  have h₀ {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) (ha : ∃ a, x a = 0) :
      least x = 0 := by
    obtain ⟨a, ha⟩ := ha
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a)).trans_eq ha)
      ((Finset.le_inf'_iff _ _).2 fun j _ => hx.1 j)
  have h₁ {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) (ha : ∃ a, x a = 0) :
      s x = 1 := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hx.2
    rw [h₀ hx ha, sub_zero]
  refine ⟨{x | 0 < s x}, isOpen_lt continuous_const hs, fun x hx => ?_,
    fun x i => (x i - least x) / s x,
    continuousOn_pi.2 fun i => ContinuousOn.div (by fun_prop) hs.continuousOn fun x hx => hx.ne',
    fun x hx => ⟨⟨fun i => div_nonneg (hle x i) (le_of_lt hx), ?_⟩, ?_⟩, fun x hx => ?_⟩
  · exact zero_lt_one.trans_eq (h₁ hx.1 hx.2).symm
  · exact (Finset.sum_div _ _ _).symm.trans (div_self hx.ne')
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    exact ⟨a, (congrArg (· / s x) (sub_eq_zero.2 ha.symm)).trans (zero_div _)⟩
  · funext i
    refine (congrArg ((x i - least x) / ·) (h₁ hx.1 hx.2)).trans ((div_one _).trans ?_)
    rw [h₀ hx.1 hx.2, sub_zero]
    rfl

/-- A weak homotopy equivalence lifts against the boundary of a simplex up to homotopy. -/
theorem liftsUpToHomotopy_simplex {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) :
    LiftsUpToHomotopy f (stdSimplex ℝ (Fin (n + 1))) {x | ∃ a, x.1 a = 0} := by
  have hc : IsClosed {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ a, x a = 0} := by
    refine (isClosed_stdSimplex ℝ (Fin (n + 1))).inter (s₂ := {x | ∃ a, x a = 0}) ?_
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun a => isClosed_eq (continuous_apply a) continuous_const
  refine (liftsUpToHomotopy_of_isNbhdRetract hf (isCompact_stdSimplex ℝ _) hc (fun x hx => hx.1)
    isNbhdRetract_simplex isNbhdRetract_boundary).of_homeomorph (.refl _) fun x => ?_
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

end ComplementaryLemmas.SingularTheory
