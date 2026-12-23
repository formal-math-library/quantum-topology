/-
The point of the plane over a height that a straight passage through a moving bore becomes.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetPoints

/-!
# The image of a passage under the move of a bore

A passage through a bore is a segment along `x`, so in the coordinates along the sheet it stands at
one offset `δ` from the centre while the height `u` over the sheet goes through the middle.  The
move of the bore sends it to a graph over `u`, whose point of the plane is the point of the finger
moved by the turned and scaled offset.  On an interval of the finger this point runs on one edge.

## Main definitions and results

* `FarFloer.HaydenSundberg.fingerPlane`, `FarFloer.HaydenSundberg.fibreMove_finger`.
* `FarFloer.HaydenSundberg.polyRun_eq_of_mem`, `FarFloer.HaydenSundberg.exists_slope_le`.
-/

open Complex Set Finset

noncomputable section

namespace FarFloer.HaydenSundberg

/-! ### The step and the run -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E} {n k : ℕ} {t : ℝ}

/-- **On the interval number `k` the run is on the edge number `k`.** -/
theorem polyRun_eq_of_mem (hk : k < n) (h : (k : ℝ) ≤ t) (h' : t ≤ k + 1) :
    polyRun v n t = v k + Real.smoothTransition (t - k) • (v (k + 1) - v k) := by
  have hbelow : ∑ i ∈ range k, Real.smoothTransition (t - i) • (v (i + 1) - v i) = v k - v 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have habove : ∑ i ∈ Finset.Ico (k + 1) n,
      Real.smoothTransition (t - i) • (v (i + 1) - v i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  rw [polyRun, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), Finset.sum_range_succ,
    hbelow, habove]
  abel

/-! ### The point of the plane -/

/-- The parameter of the finger at the height `u`. -/
def legTime (u : ℝ) : ℝ :=
  35/8 * (u + 4/5)

/-- The point along the sheet, at the height `u`, of the image of the point at the offset `δ` from
the centre of the moving bore. -/
def fingerPlane (s : Fin 2) (δ : ℂ) (u : ℝ) : ℂ :=
  polyRun (fingerPoint s) 7 (legTime u) +
    (fingerScale u : ℂ) * exp ((fingerTurn u : ℂ) * I) * δ

/-- The move of the moving bore is this map. -/
theorem fibreMove_finger (s : Fin 2) (δ : ℂ) (u : ℝ) :
    (fibreMove (⟨movingCentre s, 0⟩ : ℂ) (fingerShift s) fingerScale fingerTurn
      (u, ⟨movingCentre s, 0⟩ + δ)).2 = fingerPlane s δ u := by
  simp only [fibreMove, fingerShift, fingerPlane, legTime, add_sub_cancel_left]
  abel

variable {u : ℝ}

/-- Before the turns the offset is not turned. -/
theorem fingerTurn_eq_zero (h : u ≤ 4/5) : fingerTurn u = 0 := by
  rw [fingerTurn, rise_eq_zero (by norm_num) h, mul_zero]

/-! ### The slope of the sheet -/

/-- The slope of the sheet is bounded along the sheet. -/
theorem exists_slope_le (l h : ℝ) : ∃ M, ∀ y ∈ Icc l h, |deriv pairX y| ≤ M :=
  let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (pairSheet_isGood.contDiff_X.continuous_deriv (by simp)).continuousOn
  ⟨M, hM⟩

end FarFloer.HaydenSundberg

end
