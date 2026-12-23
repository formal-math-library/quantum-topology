import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Real.Sqrt

/-!
# Coloured partitions of unity subordinate to a cover

A compact Hausdorff space embedded in `ℝ ^ d` has, subordinate to any cover by neighbourhoods, a
finite partition of unity in `3 ^ d` colours in which the closed supports of two different
functions of one colour are disjoint.  The functions are products of hat functions of a fine
lattice, and a colour is a class of the lattice modulo three.

## Main results

* `CobordismGeneral.Walls.exists_colouredPartition`: the partition of unity.
* `CobordismGeneral.Walls.exists_colouredWindows`: one inside cut-offs of the same kind.
-/

open Set Filter Function
open scoped Topology

noncomputable section

namespace CobordismGeneral.Walls

/-- The hat function of an integer: one there and zero at distance one or more. -/
def hat (k : ℤ) (t : ℝ) : ℝ := max 0 (1 - |t - k|)

/-- A hat function is nonnegative. -/
theorem hat_nonneg (k : ℤ) (t : ℝ) : 0 ≤ hat k t := le_max_left _ _

/-- The hat functions are continuous. -/
theorem continuous_hat (k : ℤ) : Continuous (hat k) := by
  unfold hat
  fun_prop

/-- A hat function lives within distance one of its integer. -/
theorem abs_sub_le_one_of_hat_ne_zero {k : ℤ} {t : ℝ} (h : hat k t ≠ 0) : |t - k| ≤ 1 := by
  by_contra hk
  exact h (max_eq_left (by linarith))

/-- The hat functions of a range of integers sum to one inside it. -/
theorem sum_hat {N : ℕ} {t : ℝ} (ht : |t| < N) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, hat k t = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  have hlo : -(N : ℤ) ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hhi : ⌊t⌋ + 1 ≤ (N : ℤ) := Int.add_one_le_iff.2 (Int.floor_lt.2 (by push_cast; linarith))
  rw [← Finset.sum_subset (s₁ := {⌊t⌋, ⌊t⌋ + 1})
    (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc]; omega)
    fun k _ hk ↦ ?_]
  · rw [Finset.sum_pair (by omega)]
    simp only [hat, Int.cast_add, Int.cast_one]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine max_eq_left ?_
    rcases le_or_gt k ⌊t⌋ with h | h
    · have : (k : ℝ) ≤ (⌊t⌋ : ℝ) - 1 := by exact_mod_cast (show k ≤ ⌊t⌋ - 1 by omega)
      linarith [le_abs_self (t - k)]
    · have : (⌊t⌋ : ℝ) + 2 ≤ k := by exact_mod_cast (show ⌊t⌋ + 2 ≤ k by omega)
      linarith [neg_le_abs (t - k)]

/-- **A coloured partition of unity.** Given a neighbourhood of each point of a compact space
injected continuously into `ℝ ^ d`, finitely many continuous nonnegative functions sum to one,
each with closed support in one of the neighbourhoods, and functions of one of the `3 ^ d` colours
have disjoint closed supports. -/
theorem exists_colouredPartition {d : ℕ} {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (e : C(P, Fin d → ℝ)) (he : Injective e) {U : P → Set P} (hU : ∀ p, U p ∈ 𝓝 p) :
    ∃ (ι : Type) (_ : Fintype ι) (colour : ι → Fin d → ZMod 3) (centre : ι → P)
      (ρ : ι → C(P, ℝ)), (∀ i p, 0 ≤ ρ i p) ∧ (∀ p, ∑ i, ρ i p = 1) ∧
        (∀ i, tsupport (ρ i) ⊆ U (centre i)) ∧
        ∀ i j, i ≠ j → colour i = colour j → Disjoint (tsupport (ρ i)) (tsupport (ρ j)) := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, by simp, fun p ↦ isEmptyElim p,
      by simp, by simp⟩
  have hemb := e.continuous.isClosedEmbedding he
  have hV : ∀ p, ∃ V : Set (Fin d → ℝ), IsOpen V ∧ e p ∈ V ∧ e ⁻¹' V ⊆ U p := fun p ↦ by
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 ((hemb.isInducing.nhds_eq_comap p) ▸ hU p)
    obtain ⟨V, hVW, hV, hpV⟩ := mem_nhds_iff.1 hW
    exact ⟨V, hV, hpV, (preimage_mono hVW).trans hWU⟩
  choose V hV hpV hVU using hV
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range e.continuous) hV
    (range_subset_iff.2 fun p ↦ mem_iUnion.2 ⟨p, hpV p⟩)
  obtain ⟨R, hR0, hR⟩ := (isCompact_range e.continuous).isBounded.exists_pos_norm_le
  set h := δ / 3 with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (R / h)
  let box : (Fin d → ℤ) → Set P := fun k ↦ {p | ∀ i, |e p i / h - k i| ≤ 1}
  have hbox : ∀ k, IsClosed (box k) := fun k ↦ by
    simp only [box, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hsmall : ∀ k, ∃ c, box k ⊆ U c := fun k ↦ by
    rcases (box k).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · exact ⟨Classical.arbitrary P, h0.trans_subset (empty_subset _)⟩
    obtain ⟨c, hc⟩ := hleb (e q) ⟨q, rfl⟩
    refine ⟨c, fun p hp ↦ hVU c (hc (Metric.mem_ball.2 ?_))⟩
    refine (dist_pi_lt_iff hδ).2 fun i ↦ ?_
    have h₁ := (abs_sub_le (e p i / h) (k i) (e q i / h)).trans
      (add_le_add (hp i) ((abs_sub_comm _ _).trans_le (hq i)))
    rw [← sub_div, abs_div, abs_of_pos hh0, div_le_iff₀ hh0] at h₁
    rw [Real.dist_eq]
    linarith
  choose centre hcentre using hsmall
  let ρ : (Fin d → ℤ) → C(P, ℝ) := fun k ↦
    ⟨fun p ↦ ∏ i, hat (k i) (e p i / h),
      continuous_finsetProd _ fun i _ ↦ (continuous_hat _).comp (by fun_prop)⟩
  have hρ : ∀ k, tsupport (ρ k) ⊆ box k := fun k ↦ closure_minimal (fun p hp i ↦
    abs_sub_le_one_of_hat_ne_zero fun h0 ↦ hp (Finset.prod_eq_zero (Finset.mem_univ i) h0))
    (hbox k)
  let cells := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N
  refine ⟨cells, inferInstance, fun k i ↦ ((k.1 i : ℤ) : ZMod 3), fun k ↦ centre k.1,
    fun k ↦ ρ k.1, ?_, fun p ↦ ?_,
    fun k ↦ (hρ k.1).trans (hcentre k.1), fun k k' hne heq ↦ ?_⟩
  · intro k p
    show 0 ≤ ∏ i, hat (k.1 i) (e p i / h)
    exact Finset.prod_nonneg fun i _ ↦ hat_nonneg _ _
  · rw [show ∑ k : cells, ρ k.1 p = ∑ k ∈ cells, ρ k p from
      Finset.sum_coe_sort cells fun k ↦ ρ k p]
    show ∑ k ∈ cells, ∏ i, hat (k i) (e p i / h) = 1
    refine (Finset.prod_univ_sum (fun _ ↦ Finset.Icc (-(N : ℤ)) N) fun i x ↦ hat x (e p i / h)).symm.trans ?_
    refine Finset.prod_eq_one fun i _ ↦ sum_hat (lt_of_le_of_lt ?_ hN)
    rw [abs_div, abs_of_pos hh0]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm (e p) i).trans (hR _ ⟨p, rfl⟩)) hh0.le
  · refine Disjoint.mono (hρ k.1) (hρ k'.1) (Set.disjoint_left.2 fun p hp hp' ↦ hne ?_)
    refine Subtype.ext (funext fun i ↦ ?_)
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun heq i)
    have hle : |((k.1 i : ℝ)) - k'.1 i| ≤ 2 := by
      have := abs_sub_le (k.1 i : ℝ) (e p i / h) (k'.1 i)
      have h₁ := hp i
      rw [abs_sub_comm] at h₁
      linarith [hp' i]
    have hle' : |k.1 i - k'.1 i| ≤ 2 := by exact_mod_cast hle
    have := abs_le.1 hle'
    omega

/-- **Coloured windows.** The partition of unity can be chosen inside cut-offs: weights summing to
one, and for each a cut-off with values in the unit interval, one on the closed support of the
weight, with closed support in the given neighbourhood and disjoint from those of its colour. -/
theorem exists_colouredWindows {d : ℕ} {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (e : C(P, Fin d → ℝ)) (he : Injective e) {U : P → Set P} (hU : ∀ p, U p ∈ 𝓝 p) :
    ∃ (ι : Type) (_ : Fintype ι) (colour : ι → Fin d → ZMod 3) (centre : ι → P)
      (w a : ι → C(P, ℝ)), (∀ i p, 0 ≤ w i p) ∧ (∀ p, ∑ i, w i p = 1) ∧
        (∀ i p, a i p ∈ Icc (0 : ℝ) 1) ∧ (∀ i, ∀ p ∈ tsupport (w i), a i p = 1) ∧
        (∀ i, tsupport (a i) ⊆ U (centre i)) ∧
        ∀ i j, i ≠ j → colour i = colour j → Disjoint (tsupport (a i)) (tsupport (a j)) := by
  obtain ⟨ι, hι, colour, centre, ρ, hρ0, hρ1, hρU, hρd⟩ := exists_colouredPartition e he hU
  set t : ℝ := 1 / (Fintype.card ι + 1) with ht
  have ht0 : 0 < t := by positivity
  let u : ι → P → ℝ := fun i p ↦ max 0 (ρ i p - t)
  have hu : ∀ i, Continuous (u i) := fun i ↦ continuous_const.max (by fun_prop)
  have hsum : ∀ p, 0 < ∑ i, u i p := fun p ↦ by
    refine lt_of_lt_of_le (?_ : 0 < ∑ i, (ρ i p - t))
      (Finset.sum_le_sum fun i _ ↦ le_max_right _ _)
    rw [Finset.sum_sub_distrib, hρ1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_pos,
      ht, mul_one_div, div_lt_one (by positivity)]
    exact lt_add_one _
  have hsub : ∀ k, tsupport (fun p ↦ min 1 (ρ k p / t)) ⊆ tsupport (ρ k) := fun k ↦
    closure_mono fun q hq h ↦ hq (by simp [h])
  refine ⟨ι, hι, colour, centre,
    fun i ↦ ⟨fun p ↦ u i p / ∑ j, u j p,
      (hu i).div (continuous_finsetSum _ fun j _ ↦ hu j) fun p ↦ (hsum p).ne'⟩,
    fun i ↦ ⟨fun p ↦ min 1 (ρ i p / t), continuous_const.min (by fun_prop)⟩,
    fun i p ↦ div_nonneg (le_max_left _ _) (hsum p).le,
    fun p ↦ (Finset.sum_div _ _ _).symm.trans (div_self (hsum p).ne'),
    fun i p ↦ ⟨le_min zero_le_one (div_nonneg (hρ0 i p) ht0.le), min_le_left _ _⟩,
    fun i p hp ↦ ?_, fun i ↦ (hsub i).trans (hρU i),
    fun i j hij hc ↦ (hρd i j hij hc).mono (hsub i) (hsub j)⟩
  have hle : t ≤ ρ i p := by
    refine closure_minimal (fun q hq ↦ ?_) (isClosed_le continuous_const (ρ i).continuous) hp
    by_contra h
    exact hq (by
      show u i q / _ = 0
      rw [show u i q = 0 from max_eq_left (by simp only [mem_ofPred_eq, not_le] at h; linarith),
        zero_div])
  exact min_eq_left ((one_le_div ht0).2 hle)

end CobordismGeneral.Walls
