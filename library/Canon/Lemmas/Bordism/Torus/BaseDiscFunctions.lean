import Canon.Lemmas.Bordism.Torus.ProductJoin

/-!
# A round dip in the annulus function

On the plane the function `(|x|² - 4)²` has the circle of radius `2` as minimum.  It is changed
near the point `(-2, 0)` into a function that is `|x - (-2, 0)|² - 1/50` close to that point, so
that a sublevel set just below zero is one round disc, without changing it at its values of at
least `2`.

## Main definitions

* `HigherBord.Torus.annulusHeight`, `HigherBord.Torus.dipHeight`: the two functions.

## Main results

* `HigherBord.Torus.dipHeight_of_le`, `HigherBord.Torus.le_of_dipHeight_le`: the disc.
* `HigherBord.Torus.fderiv_lerp_dipHeight_ne_zero`: the values of at least `2` are regular all
  along the straight path between the two functions.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace HigherBord.Torus

/-- The point where the dip is made. -/
def dipCentre : Fin (1 + 1) → ℝ := ![-2, 0]

/-- The function with the circle of radius `2` as its minimum. -/
def annulusHeight (x : Fin (1 + 1) → ℝ) : ℝ := (sumSq x - 4) ^ 2

/-- The cutoff in the squared distance: `1` up to `1/25` and `0` from `1/16` on. -/
def dipCutoff (r : ℝ) : ℝ := 1 - Real.smoothTransition ((400 * r - 16) / 9)

/-- The function with the round dip. -/
def dipHeight (x : Fin (1 + 1) → ℝ) : ℝ :=
  annulusHeight x +
    dipCutoff (sumSq (x - dipCentre)) * (sumSq (x - dipCentre) - 1 / 50 - annulusHeight x)

/-- The annulus function is smooth. -/
theorem contDiff_annulusHeight : ContDiff ℝ ∞ annulusHeight :=
  (contDiff_sumSq.sub contDiff_const).pow 2

/-- The function with the dip is smooth. -/
theorem contDiff_dipHeight : ContDiff ℝ ∞ dipHeight := by
  have h : ContDiff ℝ ∞ fun x : Fin (1 + 1) → ℝ => sumSq (x - dipCentre) :=
    contDiff_sumSq.comp (contDiff_id.sub contDiff_const)
  exact contDiff_annulusHeight.add ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul h).sub contDiff_const).div_const 9))).mul
      ((h.sub contDiff_const).sub contDiff_annulusHeight))

/-- The cutoff takes its values in the unit interval. -/
theorem dipCutoff_mem (r : ℝ) : dipCutoff r ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- Near the centre the function is the squared distance, lowered. -/
theorem dipHeight_of_le {x : Fin (1 + 1) → ℝ} (h : sumSq (x - dipCentre) ≤ 1 / 25) :
    dipHeight x = sumSq (x - dipCentre) - 1 / 50 := by
  rw [dipHeight, dipCutoff, Real.smoothTransition.zero_of_nonpos
    (show (400 * sumSq (x - dipCentre) - 16) / 9 ≤ 0 by linarith)]
  ring

/-- Away from the centre nothing is changed. -/
theorem dipHeight_of_ge {x : Fin (1 + 1) → ℝ} (h : 1 / 16 ≤ sumSq (x - dipCentre)) :
    dipHeight x = annulusHeight x := by
  rw [dipHeight, dipCutoff, Real.smoothTransition.one_of_one_le
    (show 1 ≤ (400 * sumSq (x - dipCentre) - 16) / 9 by linarith)]
  ring

/-- The negative values lie in the disc where the function is round. -/
theorem le_of_dipHeight_le {x : Fin (1 + 1) → ℝ} {c : ℝ} (hc : c < 0) (h : dipHeight x ≤ c) :
    sumSq (x - dipCentre) ≤ c + 1 / 50 := by
  rcases le_or_gt (sumSq (x - dipCentre)) (1 / 25) with hr | hr
  · rw [dipHeight_of_le hr] at h
    linarith
  · exfalso
    obtain ⟨h0, h1⟩ := dipCutoff_mem (sumSq (x - dipCentre))
    have hT : 0 ≤ annulusHeight x := sq_nonneg _
    rw [dipHeight] at h
    nlinarith

/-- A bound on the annulus function and on the radius near the centre. -/
theorem annulusHeight_le_of_le {x : Fin (1 + 1) → ℝ} (h : sumSq (x - dipCentre) ≤ 1 / 16) :
    annulusHeight x < 3 / 2 ∧ sumSq x < 6 := by
  have e : sumSq (x - dipCentre) = (x 0 + 2) ^ 2 + x 1 ^ 2 := by
    simp [sumSq, dipCentre, Fin.sum_univ_two]
  have e' : sumSq x = x 0 ^ 2 + x 1 ^ 2 := Fin.sum_univ_two _
  rw [e] at h
  have h0 : -(1 / 4) ≤ x 0 + 2 := by nlinarith [sq_nonneg (x 1)]
  have h0' : x 0 + 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 1)]
  have hlo : 3 ≤ sumSq x := by rw [e']; nlinarith [sq_nonneg (x 1)]
  have hhi : sumSq x ≤ 26 / 5 := by rw [e']; nlinarith
  exact ⟨by unfold annulusHeight; nlinarith, by linarith⟩

/-- Along the straight path the functions stay above `-1/50`. -/
theorem neg_le_lerp_dipHeight (x : Fin (1 + 1) → ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    -(1 / 50) ≤ (1 - p) * annulusHeight x + p * dipHeight x := by
  obtain ⟨h0, h1⟩ := dipCutoff_mem (sumSq (x - dipCentre))
  have hT : 0 ≤ annulusHeight x := sq_nonneg _
  have hS := sumSq_nonneg (x - dipCentre)
  have hd : -(1 / 50) ≤ dipHeight x := by
    rw [dipHeight]
    nlinarith
  obtain ⟨hp0, hp1⟩ := hp
  nlinarith

/-- Along the straight path the values below `9` stay in a bounded region. -/
theorem sumSq_le_of_lerp_dipHeight_lt {x : Fin (1 + 1) → ℝ} {p : ℝ}
    (h : (1 - p) * annulusHeight x + p * dipHeight x < 9) : sumSq x ≤ 7 := by
  rcases le_or_gt (sumSq (x - dipCentre)) (1 / 16) with hr | hr
  · linarith [(annulusHeight_le_of_le hr).2]
  · rw [dipHeight_of_ge hr.le, ← add_mul, sub_add_cancel, one_mul, annulusHeight] at h
    nlinarith

/-- The derivative of the sum of the squares does not vanish away from the origin. -/
theorem fderiv_sumSq_ne_zero {a : ℕ} {x : Fin a → ℝ} (h : sumSq x ≠ 0) :
    fderiv ℝ sumSq x x ≠ 0 := by
  rw [(hasFDerivAt_sumSq x).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, ← sq]
  exact mul_ne_zero two_ne_zero h

/-- **The values of at least `2` are regular** all along the straight path. -/
theorem fderiv_lerp_dipHeight_ne_zero {x : Fin (1 + 1) → ℝ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h : 2 ≤ (1 - p) * annulusHeight x + p * dipHeight x)
    (h9 : (1 - p) * annulusHeight x + p * dipHeight x < 9) :
    fderiv ℝ (fun y => (1 - p) * annulusHeight y + p * dipHeight y) x x ≠ 0 := by
  have hr : 1 / 16 < sumSq (x - dipCentre) := by
    by_contra hr
    obtain ⟨hT, -⟩ := annulusHeight_le_of_le (not_lt.1 hr)
    obtain ⟨h0, h1⟩ := dipCutoff_mem (sumSq (x - dipCentre))
    have hd : dipHeight x ≤ 3 / 2 := by
      rw [dipHeight]
      nlinarith [not_lt.1 hr]
    obtain ⟨hp0, hp1⟩ := hp
    nlinarith
  have he : (fun y => (1 - p) * annulusHeight y + p * dipHeight y) =ᶠ[𝓝 x] annulusHeight := by
    filter_upwards [(isOpen_lt continuous_const (contDiff_sumSq.continuous.comp
      (continuous_id.sub continuous_const))).mem_nhds hr] with y hy
    replace hy : 1 / 16 < sumSq (y - dipCentre) := hy
    rw [dipHeight_of_ge hy.le, ← add_mul, sub_add_cancel, one_mul]
  rw [he.fderiv_eq]
  rw [dipHeight_of_ge hr.le, ← add_mul, sub_add_cancel, one_mul] at h h9
  have hd : HasFDerivAt annulusHeight ((2 * (sumSq x - 4)) • fderiv ℝ sumSq x) x :=
    (((hasFDerivAt_sumSq x).differentiableAt.hasFDerivAt.sub_const 4).pow 2).congr_fderiv (by simp)
  rw [hd.fderiv]
  unfold annulusHeight at h h9
  refine mul_ne_zero (mul_ne_zero two_ne_zero fun h0 => ?_) (fderiv_sumSq_ne_zero fun h0 => ?_)
  · rw [h0] at h
    norm_num at h
  · rw [h0] at h9
    norm_num at h9

end HigherBord.Torus
