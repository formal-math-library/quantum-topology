/-
Series of smooth functions on a convex set.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Series of smooth functions on a convex set

Mathlib differentiates series term by term on open sets.  On a convex set with unique derivatives
the mean value inequality gives the same within the set, which serves manifolds with corners.

## Main results

* `hasFDerivWithinAt_tsum_of_convex`: a series with summable bounds on the derivatives is
  differentiated term by term within a convex set.
* `contDiffOn_tsum_of_convex`: a series with summable bounds on all iterated derivatives within a
  convex set is smooth on it.
-/

open scoped ContDiff Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {s : Set E}

/-- A series of functions on a convex set with summable bounds on the derivatives within it is
differentiated term by term within it. -/
theorem hasFDerivWithinAt_tsum_of_convex {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {u : ι → ℝ}
    {x : E} (hs : Convex ℝ s) (hu : Summable u)
    (hf : ∀ j, ∀ y ∈ s, HasFDerivWithinAt (f j) (f' j y) s y)
    (hf' : ∀ j, ∀ y ∈ s, ‖f' j y‖ ≤ u j) (hsum : ∀ y ∈ s, Summable fun j => f j y) (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' j, f j y) (∑' j, f' j x) s x := by
  classical
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hfs : Summable fun j => f' j x := .of_norm_bounded hu fun j => hf' j x hx
  obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.1 (tendsto_tsum_compl_atTop_zero u)) (ε / 3) (by linarith)
  have htail : ∑' j : {j // j ∉ t}, u j ≤ ε / 3 := by
    have h := ht t le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have hfin := (HasFDerivWithinAt.fun_sum (u := t) fun j _ => hf j x hx).isLittleO.def
    (show 0 < ε / 3 by linarith)
  filter_upwards [hfin, self_mem_nhdsWithin] with y hy hys
  have hd : Summable fun j => f j y - f j x - f' j x (y - x) :=
    ((hsum y hys).sub (hsum x hx)).sub (hfs.mapL (ContinuousLinearMap.apply ℝ F (y - x)))
  have hsplit : (∑' j, f j y) - (∑' j, f j x) - (∑' j, f' j x) (y - x) =
      (∑ j ∈ t, (f j y - f j x - f' j x (y - x))) +
        ∑' j : {j // j ∉ t}, (f j y - f j x - f' j x (y - x)) := by
    have hmap : (∑' j, f' j x) (y - x) = ∑' j, f' j x (y - x) :=
      (ContinuousLinearMap.apply ℝ F (y - x)).map_tsum hfs
    rw [hmap, ← (hsum y hys).tsum_sub (hsum x hx),
      ← ((hsum y hys).sub (hsum x hx)).tsum_sub
        (show Summable fun j => f' j x (y - x) from
          hfs.mapL (ContinuousLinearMap.apply ℝ F (y - x)))]
    exact (hd.sum_add_tsum_compl (s := t)).symm
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hbound : ∀ j : {j // j ∉ t},
      ‖f j y - f j x - f' j x (y - x)‖ ≤ u j * (2 * ‖y - x‖) := fun j => by
    have h₁ := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf j) (hf' j) hx hys
    have h₂ := ((f' j x).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right (hf' j x hx) (norm_nonneg _))
    calc ‖f j y - f j x - f' j x (y - x)‖
        ≤ ‖f j y - f j x‖ + ‖f' j x (y - x)‖ := norm_sub_le _ _
      _ ≤ u j * (2 * ‖y - x‖) := by linarith
  have h₃ : ‖∑' j : {j // j ∉ t}, (f j y - f j x - f' j x (y - x))‖ ≤
      (∑' j : {j // j ∉ t}, u j) * (2 * ‖y - x‖) :=
    tsum_of_norm_bounded (((hu.subtype _).hasSum).mul_right _) hbound
  have h₄ : ‖∑ j ∈ t, (f j y - f j x - f' j x (y - x))‖ ≤ ε / 3 * ‖y - x‖ := by
    simpa [Finset.sum_sub_distrib] using hy
  nlinarith [norm_nonneg (y - x)]

/-- A series of smooth functions on a convex set with unique derivatives is smooth on it when the
iterated derivatives within the set have summable bounds in every order. -/
theorem contDiffOn_tsum_of_convex {f : ι → E → F} {v : ℕ → ι → ℝ} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) s) (hv : ∀ n, Summable (v n))
    (hb : ∀ n j, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n (f j) s x‖ ≤ v n j) :
    ContDiffOn ℝ ∞ (fun x => ∑' j, f j x) s := by
  have hsum : ∀ n, ∀ x ∈ s, Summable fun j => iteratedFDerivWithin ℝ n (f j) s x :=
    fun n x hx => .of_norm_bounded (hv n) fun j => hb n j x hx
  have hF : HasFTaylorSeriesUpToOn ∞ (fun x => ∑' j, f j x)
      (fun x n => ∑' j, iteratedFDerivWithin ℝ n (f j) s x) s := by
    constructor
    · intro x hx
      refine ((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.map_tsum (f := fun j =>
        iteratedFDerivWithin ℝ 0 (f j) s x)).trans ?_
      exact tsum_congr fun _ => rfl
    · intro n _ x hx
      have h := hasFDerivWithinAt_tsum_of_convex hs (hv (n + 1))
        (f := fun j => iteratedFDerivWithin ℝ n (f j) s)
        (f' := fun j y => (iteratedFDerivWithin ℝ (n + 1) (f j) s y).curryLeft)
        (fun j y hy => ((hf j).ftaylorSeriesWithin hu).fderivWithin n
          (mod_cast ENat.natCast_lt_top n) y hy)
        (fun j y hy => (ContinuousMultilinearMap.curryLeft_norm _).trans_le (hb _ j y hy))
        (hsum n) hx
      exact h.congr_fderiv
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
          F).toContinuousLinearEquiv.map_tsum (f := fun j =>
            iteratedFDerivWithin ℝ (n + 1) (f j) s x)).symm
    · intro n _
      exact continuousOn_tsum (fun j => (hf j).continuousOn_iteratedFDerivWithin (mod_cast
        le_top) hu) (hv n) (hb n)
  exact hF.contDiffOn
