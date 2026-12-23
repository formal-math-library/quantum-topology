/-
Lifts of the points of the torus of two angles about the centre.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusSum

/-!
# Lifts about the centre

The lift of a point of the torus about the centre has both parts in `(-π, π]`.  It is the only
lift of norm below `π`, a quarter of the coordinate at the puncture, and holomorphic there.  A
sum over a tuple in the torus is the projection of the sum of lifts.

## Main results

* `FloerAnalysis.PairBlend.centredLift_centredProj`: short lifts are the lift.
* `FloerAnalysis.PairBlend.mem_torusDisc_iff`: the discs at the puncture in terms of the lift.
* `FloerAnalysis.PairBlend.torusSum_mk_centredProj`: sums in terms of lifts.
-/

open Filter Topology Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab

/-- A short vector is the lift of its projection. -/
theorem centredLift_centredProj {z : ℂ} (hz : ‖z‖ < π) : centredLift (centredProj z) = z := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have him := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have h : AngleTorus.chart torusCenter
      ((AngleTorus.chart torusCenter).symm z) = z :=
    (AngleTorus.chart torusCenter).right_inv ⟨hre, him⟩
  refine Eq.trans ?_ h
  show AngleTorus.chart torusCenter (centredProj z) = _
  congr 1
  rw [AngleTorus.chart_symm_apply, centredProj, AngleTorus.proj]
  simp [torusCenter, AngleTorus.mk, Circle.exp_add, mul_comm]
  rfl

/-- A point with a short lift is in the chart at the centre. -/
theorem mem_chart_source_of_norm_lt {y : AngleTorus} (hy : ‖centredLift y‖ < π) :
    y ∈ (AngleTorus.chart torusCenter).source := by
  have h : AngleTorus.chart torusCenter y = centredLift y := rfl
  have hmem : centredLift y ∈ (AngleTorus.chart torusCenter).target :=
    ⟨abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hy),
      abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hy)⟩
  have := (AngleTorus.chart torusCenter).map_target hmem
  rwa [show (AngleTorus.chart torusCenter).symm (centredLift y) = y from ?_] at this
  rw [AngleTorus.chart_symm_apply, ← h, AngleTorus.chart_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, AngleTorus.angleChart_apply, Circle.exp_arg, mul_div_cancel]
  rfl

/-- The lift is continuous where it is short. -/
theorem continuousAt_centredLift {y : AngleTorus} (hy : ‖centredLift y‖ < π) :
    ContinuousAt centredLift y :=
  (AngleTorus.chart torusCenter).continuousAt (mem_chart_source_of_norm_lt hy)

/-- The coordinate at the puncture is four times the lift. -/
theorem coord_torusCoordinates (y : AngleTorus) :
    torusCoordinates.coord 0 y = 4 * centredLift y := by
  show torusCoord y = _
  rw [torusCoord, scaledChart_apply, sub_zero]
  rfl

/-- The coordinate at the puncture is defined where the lift has norm below one. -/
theorem mem_torusCoordinates_source (y : AngleTorus) :
    y ∈ (torusCoordinates.coord 0).source ↔ ‖centredLift y‖ < 1 := by
  show y ∈ torusCoord.source ↔ _
  rw [torusCoord, mem_scaledChart_source, sub_zero, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  change _ ∧ 4 * ‖centredLift y‖ < 4 ↔ _
  exact ⟨fun h => by linarith [h.2],
    fun h => ⟨mem_chart_source_of_norm_lt (h.trans (by linarith [Real.pi_gt_three])), by linarith⟩⟩

/-- The closed discs at the puncture. -/
theorem mem_torusDisc_iff {r : ℝ} (hr : r < 4) (y : AngleTorus) :
    y ∈ (torusCoordinates.coord 0).symm '' closedBall 0 r ↔ 4 * ‖centredLift y‖ ≤ r := by
  have hn : ∀ z : AngleTorus, ‖torusCoordinates.coord 0 z‖ = 4 * ‖centredLift z‖ := fun z => by
    rw [coord_torusCoordinates, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← hn, (torusCoordinates.coord 0).right_inv
      (torusCoordinates_target ▸ closedBall_subset_ball hr hw)]
    exact mem_closedBall_zero_iff.1 hw
  · intro h
    exact ⟨torusCoordinates.coord 0 y, mem_closedBall_zero_iff.2 ((hn y).le.trans h),
      (torusCoordinates.coord 0).left_inv ((mem_torusCoordinates_source y).2 (by linarith))⟩

/-- **A sum in the torus over a tuple is the projection of the sum of lifts.** -/
theorem torusSum_mk_centredProj {S : Type*} [TopologicalSpace S] {d : ℕ} {π' : S → AngleTorus}
    {p : Fin d → S} {η : Fin d → ℂ} (h : ∀ k, π' (p k) = centredProj (η k)) :
    torusSum π' (SymmetricProductSpace.mk p) = centredProj (∑ k, η k) := by
  have hexp : ∀ (f : Fin d → ℝ) (t : Finset (Fin d)),
      Circle.exp (∑ k ∈ t, f k) = ∏ k ∈ t, Circle.exp (f k) := fun f t =>
    Finset.induction_on t (by simp) fun a t ha ih => by
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
  rw [torusSum_mk]
  simp only [h]
  simp only [centredProj, AngleTorus.proj, torusCenter, AngleTorus.mk]
  refine Prod.ext ?_ ?_ <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_self,
      Circle.exp_add, mul_div_cancel_right, Complex.re_sum, Complex.im_sum, hexp]
    exact mul_comm _ _

end FloerAnalysis.PairBlend
