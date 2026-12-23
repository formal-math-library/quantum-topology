/-
A motion of the unit ball which takes the diameter to the orthogonal arc.
-/
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall

/-!
# From the diameter of the ball to the orthogonal arc

The unit ball of this library carries its ribbon on the diameter of the first axis and the one of
the other part of the library on the arc of a circle orthogonal to the sphere.  The map of the sphere which
the moves of the pants give at the marked points (`CGP.PantsMoves.turnFamily`, seen in the mirror
`y ↦ -y`) extends to a motion of the ball that takes the one to the other: the ball is squeezed
along the vertical axis, mirrored and twisted about this axis, twisted about the first axis,
stretched across the first axis by the factor two and raised by the Moebius transformation along
the vertical axis which takes the equator to the height `3 / 5`.  Along the diameter the second
vector goes to a combination of the normal of the arc in its plane, with a coefficient that is
not negative, and itself.

## Main definitions

* `CGP.UnitBall.toArcBall`, `CGP.UnitBall.ofArcBall`: the two motions.

## Main results

* `CGP.UnitBall.ofArcBall_toArcBall`, `CGP.UnitBall.toArcBall_ofArcBall`: they are inverse on
  the ball.
* `CGP.UnitBall.image_toArcBall_axis`: the diameter goes to the arc.
* `CGP.UnitBall.fderiv_toArcBall_axis`: the image of the second vector along the diameter.
* `CGP.UnitBall.preservesOrientationAt_toArcBall`: the motion reverses space on the ball.
-/

open Set Metric Module Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace CGP.UnitBall

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The three steps -/

/-- The square of the distance to the origin. -/
def normSq3 (p : E3) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

theorem normSq3_eq (p : E3) : normSq3 p = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, normSq3]

theorem normSq3_le_one_iff {p : E3} : normSq3 p ≤ 1 ↔ ‖p‖ ≤ 1 := by
  rw [normSq3_eq]
  exact pow_le_one_iff_of_nonneg (norm_nonneg p) two_ne_zero

theorem normSq3_eq_one_iff {p : E3} : normSq3 p = 1 ↔ ‖p‖ = 1 := by
  rw [normSq3_eq]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero

/-- The factor of the stretch by `c` across the first axis. -/
def stretchFactor (c : ℝ) (p : E3) : ℝ := 1 + (c ^ 2 - 1) * (p 1 ^ 2 + p 2 ^ 2)

/-- The stretch of the ball by `c` across the first axis. -/
def stretch (c : ℝ) (p : E3) : E3 :=
  (√(stretchFactor c p))⁻¹ • !₂[p 0, c * p 1, c * p 2]

/-- The factor of the stretch by `a` along the vertical axis. -/
def vStretchFactor (a : ℝ) (p : E3) : ℝ := 1 + (a ^ 2 - 1) * p 2 ^ 2

/-- The stretch of the ball by `a` along the vertical axis. -/
def vStretch (a : ℝ) (p : E3) : E3 :=
  (√(vStretchFactor a p))⁻¹ • !₂[p 0, p 1, a * p 2]

/-- The angle of the twist about the vertical axis. -/
def verticalAngle (p : E3) : ℝ := π / 2 * p 2 ^ 2

/-- The mirror `y ↦ -y` followed by the twist about the vertical axis. -/
def mirrorTwist (p : E3) : E3 :=
  !₂[Real.cos (verticalAngle p) * p 0 + Real.sin (verticalAngle p) * p 1,
    Real.sin (verticalAngle p) * p 0 - Real.cos (verticalAngle p) * p 1, p 2]

/-- The angle of the twist about the first axis. -/
def axisAngle (p : E3) : ℝ := π / 2 * p 0 ^ 2

/-- The twist about the first axis, for `ε = 1`, and its inverse, for `ε = -1`. -/
def axisTwist (ε : ℝ) (p : E3) : E3 :=
  !₂[p 0, Real.cos (axisAngle p) * p 1 + ε * Real.sin (axisAngle p) * p 2,
    Real.cos (axisAngle p) * p 2 - ε * Real.sin (axisAngle p) * p 1]

/-- The denominator of the Moebius transformation along the vertical axis. -/
def raiseDen (ε : ℝ) (p : E3) : ℝ := 9 + 6 * ε * p 2 + normSq3 p

/-- The Moebius transformation of the ball along the vertical axis by `ε / 3`. -/
def raise (ε : ℝ) (p : E3) : E3 :=
  (raiseDen ε p)⁻¹ • !₂[8 * p 0, 8 * p 1, 10 * p 2 + ε * (3 + 3 * normSq3 p)]

/-- The motion of the ball before the Moebius transformation. -/
def prepare (p : E3) : E3 := stretch 2 (axisTwist 1 (mirrorTwist (vStretch (1 / 8) p)))

/-- The motion of the ball which takes the diameter to the arc. -/
def toArcBall (p : E3) : E3 := raise 1 (prepare p)

/-- The inverse motion. -/
def ofArcBall (p : E3) : E3 :=
  vStretch 8 (mirrorTwist (axisTwist (-1) (stretch (1 / 2) (raise (-1) p))))

theorem stretchFactor_two_pos (p : E3) : 0 < stretchFactor 2 p := by
  unfold stretchFactor
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

theorem stretchFactor_half_pos {p : E3} (hp : normSq3 p ≤ 1) :
    0 < stretchFactor (1 / 2) p := by
  unfold normSq3 at hp
  unfold stretchFactor
  nlinarith [sq_nonneg (p 0)]

theorem one_sub_normSq3_stretch {c : ℝ} {p : E3} (h : 0 < stretchFactor c p) :
    1 - normSq3 (stretch c p) = (1 - normSq3 p) / stretchFactor c p := by
  have hs := Real.sq_sqrt h.le
  have hne := (Real.sqrt_pos.2 h).ne'
  have e : normSq3 (stretch c p) =
      (p 0 ^ 2 + c ^ 2 * (p 1 ^ 2 + p 2 ^ 2)) / stretchFactor c p := by
    conv_rhs => rw [← hs]
    simp [normSq3, stretch]
    field_simp
    ring
  rw [e, normSq3, eq_div_iff h.ne', sub_mul, one_mul, div_mul_cancel₀ _ h.ne', stretchFactor]
  ring

theorem stretch_stretch {c d : ℝ} (hcd : d * c = 1) {p : E3} (h : 0 < stretchFactor c p) :
    stretch d (stretch c p) = p := by
  have hs := Real.sq_sqrt h.le
  have hpos := Real.sqrt_pos.2 h
  have e : stretchFactor d (stretch c p) = (√(stretchFactor c p) ^ 2)⁻¹ := by
    have hd : d ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, hcd, one_pow]
    have h1 : (stretch c p) 1 = (√(stretchFactor c p))⁻¹ * (c * p 1) := by simp [stretch]
    have h2 : (stretch c p) 2 = (√(stretchFactor c p))⁻¹ * (c * p 2) := by simp [stretch]
    rw [stretchFactor, h1, h2]
    field_simp
    rw [hs, stretchFactor]
    linear_combination (p 1 ^ 2 + p 2 ^ 2) * hd
  rw [stretch, e, Real.sqrt_inv, Real.sqrt_sq hpos.le, inv_inv]
  ext i
  fin_cases i <;> simp [stretch] <;> field_simp
  · linear_combination p 1 * hcd
  · linear_combination p 2 * hcd

theorem normSq3_mirrorTwist (p : E3) : normSq3 (mirrorTwist p) = normSq3 p := by
  simp [normSq3, mirrorTwist]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq (verticalAngle p)

theorem mirrorTwist_mirrorTwist (p : E3) : mirrorTwist (mirrorTwist p) = p := by
  have h : verticalAngle (mirrorTwist p) = verticalAngle p := by simp [verticalAngle, mirrorTwist]
  rw [mirrorTwist, h]
  have hsc := Real.sin_sq_add_cos_sq (verticalAngle p)
  ext i
  fin_cases i <;> simp [mirrorTwist]
  · linear_combination p 0 * hsc
  · linear_combination p 1 * hsc

theorem normSq3_axisTwist {ε : ℝ} (hε : ε ^ 2 = 1) (p : E3) :
    normSq3 (axisTwist ε p) = normSq3 p := by
  simp [normSq3, axisTwist]
  linear_combination (p 1 ^ 2 + p 2 ^ 2) * Real.sin_sq_add_cos_sq (axisAngle p) +
    Real.sin (axisAngle p) ^ 2 * (p 1 ^ 2 + p 2 ^ 2) * hε

theorem axisTwist_axisTwist {ε : ℝ} (hε : ε ^ 2 = 1) (p : E3) :
    axisTwist (-ε) (axisTwist ε p) = p := by
  have h : axisAngle (axisTwist ε p) = axisAngle p := by simp [axisAngle, axisTwist]
  rw [axisTwist, h]
  have hsc := Real.sin_sq_add_cos_sq (axisAngle p)
  ext i
  fin_cases i <;> simp [axisTwist]
  · linear_combination p 1 * hsc + Real.sin (axisAngle p) ^ 2 * p 1 * hε
  · linear_combination p 2 * hsc + Real.sin (axisAngle p) ^ 2 * p 2 * hε

theorem vStretchFactor_pos {a : ℝ} (ha : a ≠ 0) {p : E3} (hp : normSq3 p ≤ 1) :
    0 < vStretchFactor a p := by
  unfold normSq3 at hp
  unfold vStretchFactor
  have ha' : 0 < a ^ 2 := by positivity
  rcases le_or_gt 1 (a ^ 2) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (p 2))]
  · have hz : p 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.2 h.le)]

theorem one_sub_normSq3_vStretch {a : ℝ} {p : E3} (h : 0 < vStretchFactor a p) :
    1 - normSq3 (vStretch a p) = (1 - normSq3 p) / vStretchFactor a p := by
  have hs := Real.sq_sqrt h.le
  have hne := (Real.sqrt_pos.2 h).ne'
  have e : normSq3 (vStretch a p) =
      (p 0 ^ 2 + p 1 ^ 2 + a ^ 2 * p 2 ^ 2) / vStretchFactor a p := by
    conv_rhs => rw [← hs]
    simp [normSq3, vStretch]
    field_simp
  rw [e, normSq3, eq_div_iff h.ne', sub_mul, one_mul, div_mul_cancel₀ _ h.ne', vStretchFactor]
  ring

theorem vStretch_vStretch {a b : ℝ} (hab : b * a = 1) {p : E3} (h : 0 < vStretchFactor a p) :
    vStretch b (vStretch a p) = p := by
  have hs := Real.sq_sqrt h.le
  have hpos := Real.sqrt_pos.2 h
  have e : vStretchFactor b (vStretch a p) = (√(vStretchFactor a p) ^ 2)⁻¹ := by
    have hb : b ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
    have h2 : (vStretch a p) 2 = (√(vStretchFactor a p))⁻¹ * (a * p 2) := by simp [vStretch]
    rw [vStretchFactor, h2]
    field_simp
    rw [hs, vStretchFactor]
    linear_combination p 2 ^ 2 * hb
  rw [vStretch, e, Real.sqrt_inv, Real.sqrt_sq hpos.le, inv_inv]
  ext i
  fin_cases i <;> simp [vStretch] <;> field_simp
  · linear_combination p 2 * hab

theorem normSq3_vStretch_le {a : ℝ} (ha : a ≠ 0) {p : E3} (hp : normSq3 p ≤ 1) :
    normSq3 (vStretch a p) ≤ 1 := by
  have h := vStretchFactor_pos ha hp
  have := one_sub_normSq3_vStretch h
  have : 0 ≤ (1 - normSq3 p) / vStretchFactor a p := div_nonneg (by linarith) h.le
  linarith

theorem normSq3_vStretch_eq {a : ℝ} (ha : a ≠ 0) {p : E3} (hp : normSq3 p = 1) :
    normSq3 (vStretch a p) = 1 := by
  have h1 := one_sub_normSq3_vStretch (vStretchFactor_pos ha hp.le)
  rw [hp, sub_self, zero_div] at h1
  linarith

theorem three_le_raiseDen {ε : ℝ} (hε : ε ^ 2 = 1) {p : E3} (hp : normSq3 p ≤ 1) :
    3 ≤ raiseDen ε p := by
  unfold raiseDen normSq3 at *
  nlinarith [sq_nonneg (p 2 + ε), sq_nonneg (p 0), sq_nonneg (p 1)]

theorem one_sub_normSq3_raise {ε : ℝ} (hε : ε ^ 2 = 1) {p : E3} (h : raiseDen ε p ≠ 0) :
    1 - normSq3 (raise ε p) = 8 * (1 - normSq3 p) / raiseDen ε p := by
  simp [normSq3, raise, raiseDen] at h ⊢
  field_simp
  linear_combination (36 * p 2 ^ 2 - 9 * (1 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) ^ 2) * hε

theorem raiseDen_raise {ε : ℝ} (hε : ε ^ 2 = 1) {p : E3} (h : raiseDen ε p ≠ 0) :
    raiseDen (-ε) (raise ε p) = 64 / raiseDen ε p := by
  have h1 := one_sub_normSq3_raise hε h
  have h2 : (raise ε p) 2 = (10 * p 2 + ε * (3 + 3 * normSq3 p)) / raiseDen ε p := by
    simp [raise, div_eq_inv_mul]
  show 9 + 6 * -ε * (raise ε p) 2 + normSq3 (raise ε p) = _
  rw [show normSq3 (raise ε p) = 1 - 8 * (1 - normSq3 p) / raiseDen ε p by linarith, h2]
  field_simp
  unfold raiseDen normSq3
  linear_combination -(18 + 18 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * hε

theorem raise_raise {ε : ℝ} (hε : ε ^ 2 = 1) {p : E3} (h : raiseDen ε p ≠ 0) :
    raise (-ε) (raise ε p) = p := by
  have h1 := one_sub_normSq3_raise hε h
  have hn : normSq3 (raise ε p) = 1 - 8 * (1 - normSq3 p) / raiseDen ε p := by linarith
  rw [raise, raiseDen_raise hε h, hn]
  ext i
  fin_cases i <;> simp [raise] <;> field_simp <;>
    first
    | ring1
    | (simp only [raiseDen, normSq3]; linear_combination -36 * p 2 * hε)

theorem normSq3_stretch_le {c : ℝ} {p : E3} (h : 0 < stretchFactor c p) (hp : normSq3 p ≤ 1) :
    normSq3 (stretch c p) ≤ 1 := by
  have := one_sub_normSq3_stretch h
  have : 0 ≤ (1 - normSq3 p) / stretchFactor c p := div_nonneg (by linarith) h.le
  linarith

theorem normSq3_raise_le {ε : ℝ} (hε : ε ^ 2 = 1) {p : E3} (hp : normSq3 p ≤ 1) :
    normSq3 (raise ε p) ≤ 1 := by
  have h := three_le_raiseDen hε hp
  have := one_sub_normSq3_raise hε (p := p) (by linarith)
  have : 0 ≤ 8 * (1 - normSq3 p) / raiseDen ε p := div_nonneg (by linarith) (by linarith)
  linarith

/-! ### The motion on the ball -/

theorem normSq3_stretch_eq {c : ℝ} {p : E3} (h : 0 < stretchFactor c p) (hp : normSq3 p = 1) :
    normSq3 (stretch c p) = 1 := by
  have h1 := one_sub_normSq3_stretch h
  rw [hp, sub_self, zero_div] at h1
  linarith

theorem normSq3_prepare_le {p : E3} (hp : normSq3 p ≤ 1) : normSq3 (prepare p) ≤ 1 :=
  normSq3_stretch_le (stretchFactor_two_pos _)
    ((normSq3_axisTwist (by norm_num) _).le.trans
      ((normSq3_mirrorTwist _).le.trans (normSq3_vStretch_le (by norm_num) hp)))

theorem raiseDen_prepare_ne {p : E3} (hp : normSq3 p ≤ 1) : raiseDen 1 (prepare p) ≠ 0 := by
  linarith [three_le_raiseDen (ε := 1) (by norm_num) (normSq3_prepare_le hp)]

theorem normSq3_toArcBall_le {p : E3} (hp : normSq3 p ≤ 1) : normSq3 (toArcBall p) ≤ 1 :=
  normSq3_raise_le (by norm_num) (normSq3_prepare_le hp)

theorem stretchFactor_half_raise_pos {p : E3} (hp : normSq3 p ≤ 1) :
    0 < stretchFactor (1 / 2) (raise (-1) p) :=
  stretchFactor_half_pos (normSq3_raise_le (by norm_num) hp)

theorem normSq3_unprepare_le {p : E3} (hp : normSq3 p ≤ 1) :
    normSq3 (mirrorTwist (axisTwist (-1) (stretch (1 / 2) (raise (-1) p)))) ≤ 1 :=
  (normSq3_mirrorTwist _).le.trans ((normSq3_axisTwist (by norm_num) _).le.trans
    (normSq3_stretch_le (stretchFactor_half_raise_pos hp) (normSq3_raise_le (by norm_num) hp)))

theorem normSq3_ofArcBall_le {p : E3} (hp : normSq3 p ≤ 1) : normSq3 (ofArcBall p) ≤ 1 :=
  normSq3_vStretch_le (by norm_num) (normSq3_unprepare_le hp)

theorem ofArcBall_toArcBall_of_ne {p : E3} (h : raiseDen 1 (prepare p) ≠ 0)
    (hv : 0 < vStretchFactor (1 / 8) p) : ofArcBall (toArcBall p) = p := by
  rw [ofArcBall, toArcBall, raise_raise (by norm_num) h, prepare,
    stretch_stretch (by norm_num) (stretchFactor_two_pos _), axisTwist_axisTwist (by norm_num),
    mirrorTwist_mirrorTwist, vStretch_vStretch (by norm_num) hv]

theorem ofArcBall_toArcBall {p : E3} (hp : normSq3 p ≤ 1) : ofArcBall (toArcBall p) = p :=
  ofArcBall_toArcBall_of_ne (raiseDen_prepare_ne hp) (vStretchFactor_pos (by norm_num) hp)

theorem toArcBall_ofArcBall {p : E3} (hp : normSq3 p ≤ 1) : toArcBall (ofArcBall p) = p := by
  have hr := raise_raise (ε := -1) (by norm_num) (p := p)
    (by linarith [three_le_raiseDen (ε := -1) (by norm_num) hp])
  have ha := axisTwist_axisTwist (ε := -1) (by norm_num) (stretch (1 / 2) (raise (-1) p))
  rw [neg_neg] at hr ha
  rw [toArcBall, prepare, ofArcBall,
    vStretch_vStretch (by norm_num) (vStretchFactor_pos (by norm_num) (normSq3_unprepare_le hp)),
    mirrorTwist_mirrorTwist, ha,
    stretch_stretch (by norm_num) (stretchFactor_half_raise_pos hp), hr]

theorem injOn_toArcBall : InjOn toArcBall (closedBall (0 : E3) 1) := fun p hp q hq e => by
  rw [← ofArcBall_toArcBall (normSq3_le_one_iff.2 (mem_closedBall_zero_iff.1 hp)), e,
    ofArcBall_toArcBall (normSq3_le_one_iff.2 (mem_closedBall_zero_iff.1 hq))]

theorem image_toArcBall_closedBall :
    toArcBall '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 := by
  refine Subset.antisymm ?_ fun q hq => ⟨ofArcBall q, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_closedBall_zero_iff.2
      (normSq3_le_one_iff.1 (normSq3_toArcBall_le (normSq3_le_one_iff.2
        (mem_closedBall_zero_iff.1 hp))))
  · exact mem_closedBall_zero_iff.2 (normSq3_le_one_iff.1
      (normSq3_ofArcBall_le (normSq3_le_one_iff.2 (mem_closedBall_zero_iff.1 hq))))
  · exact toArcBall_ofArcBall (normSq3_le_one_iff.2 (mem_closedBall_zero_iff.1 hq))

/-! ### Smoothness -/

theorem contDiff_normSq3 : ContDiff ℝ ∞ normSq3 := by
  unfold normSq3
  fun_prop

theorem contDiffAt_stretch {c : ℝ} {p : E3} (h : 0 < stretchFactor c p) :
    ContDiffAt ℝ ∞ (stretch c) p := by
  have hf : ContDiff ℝ ∞ (stretchFactor c) := by
    unfold stretchFactor
    fun_prop
  have hv : ContDiff ℝ ∞ fun q : E3 => (!₂[q 0, c * q 1, c * q 2] : E3) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact ((hf.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul hv.contDiffAt

theorem contDiffAt_vStretch {a : ℝ} {p : E3} (h : 0 < vStretchFactor a p) :
    ContDiffAt ℝ ∞ (vStretch a) p := by
  have hf : ContDiff ℝ ∞ (vStretchFactor a) := by
    unfold vStretchFactor
    fun_prop
  have hv : ContDiff ℝ ∞ fun q : E3 => (!₂[q 0, q 1, a * q 2] : E3) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact ((hf.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul hv.contDiffAt

theorem contDiff_mirrorTwist : ContDiff ℝ ∞ mirrorTwist :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [mirrorTwist, verticalAngle] <;> fun_prop

theorem contDiff_axisTwist (ε : ℝ) : ContDiff ℝ ∞ (axisTwist ε) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [axisTwist, axisAngle] <;> fun_prop

theorem contDiffAt_raise {ε : ℝ} {p : E3} (h : raiseDen ε p ≠ 0) :
    ContDiffAt ℝ ∞ (raise ε) p := by
  have hn := contDiff_normSq3
  have hf : ContDiff ℝ ∞ (raiseDen ε) := by
    unfold raiseDen
    fun_prop
  have hv : ContDiff ℝ ∞
      fun q : E3 => (!₂[8 * q 0, 8 * q 1, 10 * q 2 + ε * (3 + 3 * normSq3 q)] : E3) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact (hf.contDiffAt.inv h).smul hv.contDiffAt

theorem contDiffAt_prepare {p : E3} (hv : 0 < vStretchFactor (1 / 8) p) :
    ContDiffAt ℝ ∞ prepare p :=
  (contDiffAt_stretch (stretchFactor_two_pos _)).comp p
    ((contDiff_axisTwist 1).contDiffAt.comp p
      (contDiff_mirrorTwist.contDiffAt.comp p (contDiffAt_vStretch hv)))

theorem contDiffAt_toArcBall {p : E3} (hp : normSq3 p ≤ 1) : ContDiffAt ℝ ∞ toArcBall p :=
  (contDiffAt_raise (raiseDen_prepare_ne hp)).comp p
    (contDiffAt_prepare (vStretchFactor_pos (by norm_num) hp))

theorem contDiffAt_ofArcBall {p : E3} (hp : normSq3 p ≤ 1) : ContDiffAt ℝ ∞ ofArcBall p :=
  (contDiffAt_vStretch (vStretchFactor_pos (by norm_num) (normSq3_unprepare_le hp))).comp p
    (contDiff_mirrorTwist.contDiffAt.comp p ((contDiff_axisTwist (-1)).contDiffAt.comp p
      ((contDiffAt_stretch (stretchFactor_half_raise_pos hp)).comp p
        (contDiffAt_raise (by linarith [three_le_raiseDen (ε := -1) (by norm_num) hp])))))

theorem bijective_fderiv_toArcBall {p : E3} (hp : normSq3 p ≤ 1) :
    Bijective (fderiv ℝ toArcBall p) := by
  have hcomp : ∀ᶠ q in 𝓝 p, ofArcBall (toArcBall q) = q := by
    have hd : Continuous (raiseDen 1) := by
      unfold raiseDen
      exact (continuous_const.add (by fun_prop)).add contDiff_normSq3.continuous
    have hc : ContinuousAt (fun q => raiseDen 1 (prepare q)) p :=
      hd.continuousAt.comp
        (contDiffAt_prepare (vStretchFactor_pos (by norm_num) hp)).continuousAt
    have hf : Continuous (vStretchFactor (1 / 8)) := by
      unfold vStretchFactor
      fun_prop
    filter_upwards [hc.eventually_ne (raiseDen_prepare_ne hp),
      hf.continuousAt.eventually (lt_mem_nhds (vStretchFactor_pos (by norm_num) hp))] with q h1 h2
    exact ofArcBall_toArcBall_of_ne h1 h2
  have h := fderiv_comp p ((contDiffAt_ofArcBall (normSq3_toArcBall_le hp)).differentiableAt
    (by simp)) ((contDiffAt_toArcBall hp).differentiableAt (by simp))
  rw [show fderiv ℝ (ofArcBall ∘ toArcBall) p = ContinuousLinearMap.id ℝ E3 from
    (Filter.EventuallyEq.fderiv_eq (f := id) hcomp).trans fderiv_id] at h
  have hinj : Injective (fderiv ℝ toArcBall p) := fun v w e => by
    have hv := DFunLike.congr_fun h v
    have hw := DFunLike.congr_fun h w
    simp only [ContinuousLinearMap.comp_apply, e] at hv
    exact hv.trans hw.symm
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ toArcBall p).toLinearMap) hinj⟩

/-! ### Derivatives along curves -/

theorem hasDerivAt_coord {γ : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt γ v t) (i : Fin 3) :
    HasDerivAt (fun s => γ s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

/-- The derivative of a curve through the stretch, at a time when it is on the first axis or when
its velocity is across the coordinates it has there. -/
theorem hasDerivAt_stretch {c : ℝ} {γ : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt γ v t)
    (hF : 0 < stretchFactor c (γ t)) :
    HasDerivAt (fun s => stretch c (γ s))
      ((√(stretchFactor c (γ t)))⁻¹ • !₂[v 0, c * v 1, c * v 2] -
        ((c ^ 2 - 1) * (γ t 1 * v 1 + γ t 2 * v 2) * (√(stretchFactor c (γ t)))⁻¹ /
          stretchFactor c (γ t)) • !₂[γ t 0, c * γ t 1, c * γ t 2]) t := by
  have h0 := hasDerivAt_coord h 0
  have h1 := hasDerivAt_coord h 1
  have h2 := hasDerivAt_coord h 2
  have hf : HasDerivAt (fun s => stretchFactor c (γ s))
      ((c ^ 2 - 1) * (2 * (γ t 1 * v 1 + γ t 2 * v 2))) t :=
    ((((h1.fun_pow 2).fun_add (h2.fun_pow 2)).const_mul (c ^ 2 - 1)).const_add 1).congr_deriv
      (by push_cast; ring)
  refine (((hf.sqrt hF.ne').fun_inv (Real.sqrt_pos.2 hF).ne').smul
    (Model.hasDerivAt_vec3 h0 (h1.const_mul c) (h2.const_mul c))).congr_deriv ?_
  rw [sub_eq_add_neg (G := E3), ← neg_smul]
  congr 2
  have := (Real.sqrt_pos.2 hF).ne'
  field_simp
  rw [Real.sq_sqrt hF.le]

/-- The derivative of a curve through the stretch along the vertical axis. -/
theorem hasDerivAt_vStretch {a : ℝ} {γ : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt γ v t)
    (hF : 0 < vStretchFactor a (γ t)) :
    HasDerivAt (fun s => vStretch a (γ s))
      ((√(vStretchFactor a (γ t)))⁻¹ • !₂[v 0, v 1, a * v 2] -
        ((a ^ 2 - 1) * (γ t 2 * v 2) * (√(vStretchFactor a (γ t)))⁻¹ /
          vStretchFactor a (γ t)) • !₂[γ t 0, γ t 1, a * γ t 2]) t := by
  have h0 := hasDerivAt_coord h 0
  have h1 := hasDerivAt_coord h 1
  have h2 := hasDerivAt_coord h 2
  have hf : HasDerivAt (fun s => vStretchFactor a (γ s))
      ((a ^ 2 - 1) * (2 * (γ t 2 * v 2))) t :=
    (((h2.fun_pow 2).const_mul (a ^ 2 - 1)).const_add 1).congr_deriv (by push_cast; ring)
  refine (((hf.sqrt hF.ne').fun_inv (Real.sqrt_pos.2 hF).ne').smul
    (Model.hasDerivAt_vec3 h0 h1 (h2.const_mul a))).congr_deriv ?_
  rw [sub_eq_add_neg (G := E3), ← neg_smul]
  congr 2
  have := (Real.sqrt_pos.2 hF).ne'
  field_simp
  rw [Real.sq_sqrt hF.le]

/-- The derivative of a curve through the mirror and the twist about the vertical axis. -/
theorem hasDerivAt_mirrorTwist {γ : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => mirrorTwist (γ s))
      (!₂[Real.cos (verticalAngle (γ t)) * v 0 + Real.sin (verticalAngle (γ t)) * v 1 +
          π * γ t 2 * v 2 * (Real.cos (verticalAngle (γ t)) * γ t 1 -
            Real.sin (verticalAngle (γ t)) * γ t 0),
        Real.sin (verticalAngle (γ t)) * v 0 - Real.cos (verticalAngle (γ t)) * v 1 +
          π * γ t 2 * v 2 * (Real.cos (verticalAngle (γ t)) * γ t 0 +
            Real.sin (verticalAngle (γ t)) * γ t 1),
        v 2] : E3) t := by
  have h0 := hasDerivAt_coord h 0
  have h1 := hasDerivAt_coord h 1
  have h2 := hasDerivAt_coord h 2
  have hq : HasDerivAt (fun s => verticalAngle (γ s)) (π * γ t 2 * v 2) t :=
    ((h2.fun_pow 2).const_mul (π / 2)).congr_deriv (by push_cast; ring)
  refine (Model.hasDerivAt_vec3 ((hq.cos.fun_mul h0).fun_add (hq.sin.fun_mul h1))
    ((hq.sin.fun_mul h0).fun_sub (hq.cos.fun_mul h1)) h2).congr_deriv ?_
  ext i
  fin_cases i <;> simp <;> ring

/-- The derivative of a curve through the twist about the first axis. -/
theorem hasDerivAt_axisTwist (ε : ℝ) {γ : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => axisTwist ε (γ s))
      (!₂[v 0,
        Real.cos (axisAngle (γ t)) * v 1 + ε * Real.sin (axisAngle (γ t)) * v 2 +
          π * γ t 0 * v 0 * (ε * Real.cos (axisAngle (γ t)) * γ t 2 -
            Real.sin (axisAngle (γ t)) * γ t 1),
        Real.cos (axisAngle (γ t)) * v 2 - ε * Real.sin (axisAngle (γ t)) * v 1 -
          π * γ t 0 * v 0 * (Real.sin (axisAngle (γ t)) * γ t 2 +
            ε * Real.cos (axisAngle (γ t)) * γ t 1)] : E3) t := by
  have h0 := hasDerivAt_coord h 0
  have h1 := hasDerivAt_coord h 1
  have h2 := hasDerivAt_coord h 2
  have hq : HasDerivAt (fun s => axisAngle (γ s)) (π * γ t 0 * v 0) t :=
    ((h0.fun_pow 2).const_mul (π / 2)).congr_deriv (by push_cast; ring)
  refine (Model.hasDerivAt_vec3 h0
    ((hq.cos.fun_mul h1).fun_add ((hq.sin.const_mul ε).fun_mul h2))
    ((hq.cos.fun_mul h2).fun_sub ((hq.sin.const_mul ε).fun_mul h1))).congr_deriv ?_
  ext i
  fin_cases i <;> simp <;> ring

/-- The derivative of a curve through the Moebius transformation. -/
theorem hasDerivAt_raise {ε : ℝ} {γ : ℝ → E3} {v : E3} {t : ℝ} (h : HasDerivAt γ v t)
    (hD : raiseDen ε (γ t) ≠ 0) :
    HasDerivAt (fun s => raise ε (γ s))
      ((raiseDen ε (γ t))⁻¹ • !₂[8 * v 0, 8 * v 1,
          10 * v 2 + ε * (6 * (γ t 0 * v 0 + γ t 1 * v 1 + γ t 2 * v 2))] -
        ((6 * ε * v 2 + 2 * (γ t 0 * v 0 + γ t 1 * v 1 + γ t 2 * v 2)) /
          raiseDen ε (γ t) ^ 2) •
            !₂[8 * γ t 0, 8 * γ t 1, 10 * γ t 2 + ε * (3 + 3 * normSq3 (γ t))]) t := by
  have h0 := hasDerivAt_coord h 0
  have h1 := hasDerivAt_coord h 1
  have h2 := hasDerivAt_coord h 2
  have hn : HasDerivAt (fun s => normSq3 (γ s))
      (2 * (γ t 0 * v 0 + γ t 1 * v 1 + γ t 2 * v 2)) t :=
    (((h0.fun_pow 2).fun_add (h1.fun_pow 2)).fun_add (h2.fun_pow 2)).congr_deriv
      (by push_cast; ring)
  have hd : HasDerivAt (fun s => raiseDen ε (γ s))
      (6 * ε * v 2 + 2 * (γ t 0 * v 0 + γ t 1 * v 1 + γ t 2 * v 2)) t :=
    (((h2.const_mul (6 * ε)).const_add 9).fun_add hn).congr_deriv (by ring)
  refine ((hd.fun_inv hD).smul (Model.hasDerivAt_vec3 (h0.const_mul 8) (h1.const_mul 8)
    ((h2.const_mul 10).fun_add (((hn.const_mul 3).const_add 3).const_mul ε)))).congr_deriv ?_
  rw [sub_eq_add_neg (G := E3), ← neg_smul, neg_div]
  congr 2
  ext i
  fin_cases i <;> simp
  · left
    ring

theorem hasLineDerivAt_toArcBall {p w v : E3} (hp : normSq3 p ≤ 1)
    (h : HasDerivAt (fun s : ℝ => toArcBall (p + s • w)) v 0) : fderiv ℝ toArcBall p w = v :=
  (((contDiffAt_toArcBall hp).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt w).unique h

/-! ### The diameter -/

/-- The point of the first axis with the coordinate `x`. -/
def axisVec (x : ℝ) : E3 := !₂[x, 0, 0]

/-- The normal in the plane of the circle of the arc, towards its centre. -/
def arcNormalAt (p : E3) : E3 := !₂[-p 0, 0, 5 / 3 - p 2]

theorem arcNormalAt_point (t : ℝ) :
    arcNormalAt (Canon.BallArc.point t) = Canon.BallArc.normal t := by
  ext i
  fin_cases i <;> simp [arcNormalAt, Canon.BallArc.point, Canon.BallArc.normal]

theorem normSq3_axisVec (x : ℝ) : normSq3 (axisVec x) = x ^ 2 := by
  simp [normSq3, axisVec]

theorem normSq3_axisVec_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : normSq3 (axisVec x) ≤ 1 := by
  rw [normSq3_axisVec]
  nlinarith [hx.1, hx.2]

theorem stretch_axisVec (c x : ℝ) : stretch c (axisVec x) = axisVec x := by
  ext i
  fin_cases i <;> simp [stretch, stretchFactor, axisVec]

theorem vStretch_axisVec (a x : ℝ) : vStretch a (axisVec x) = axisVec x := by
  ext i
  fin_cases i <;> simp [vStretch, vStretchFactor, axisVec]

theorem mirrorTwist_axisVec (x : ℝ) : mirrorTwist (axisVec x) = axisVec x := by
  ext i
  fin_cases i <;> simp [mirrorTwist, verticalAngle, axisVec]

theorem axisTwist_axisVec (ε x : ℝ) : axisTwist ε (axisVec x) = axisVec x := by
  ext i
  fin_cases i <;> simp [axisTwist, axisVec]

theorem toArcBall_axisVec (x : ℝ) :
    toArcBall (axisVec x) = (9 + x ^ 2)⁻¹ • !₂[8 * x, 0, 3 + 3 * x ^ 2] := by
  rw [toArcBall, prepare, vStretch_axisVec, mirrorTwist_axisVec, axisTwist_axisVec,
    stretch_axisVec]
  ext i
  fin_cases i <;> simp [raise, raiseDen, axisVec, normSq3]

theorem normSq3_point_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normSq3 (Canon.BallArc.point t) ≤ 1 :=
  normSq3_le_one_iff.2 (Canon.BallArc.norm_point_le ht)

theorem exists_axisVec_of_point {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ofArcBall (Canon.BallArc.point t) = axisVec x := by
  set p := Canon.BallArc.point t with hp
  have hn : normSq3 p = 10 / 3 * p 2 - 1 := by
    have h := Canon.BallArc.norm_point_sq t
    simp [hp, normSq3, Canon.BallArc.point] at h ⊢
    linarith
  have hr : ∃ x, raise (-1) p = axisVec x := by
    refine ⟨(raiseDen (-1) p)⁻¹ * (8 * p 0), ?_⟩
    ext i
    fin_cases i <;> simp [raise, axisVec]
    · right
      simp [hp, Canon.BallArc.point]
    · right
      rw [hn]
      ring
  obtain ⟨x, hx⟩ := hr
  have hle := normSq3_raise_le (ε := -1) (by norm_num) (normSq3_point_le ht)
  rw [← hp, hx, normSq3_axisVec] at hle
  refine ⟨x, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [ofArcBall, hx, stretch_axisVec, axisTwist_axisVec, mirrorTwist_axisVec, vStretch_axisVec]

/-- The diameter goes to the arc. -/
theorem image_toArcBall_axis :
    (fun x => toArcBall (axisVec x)) '' Icc (-1 : ℝ) 1 = Canon.BallArc.point '' Icc (0 : ℝ) 1 := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hle := normSq3_toArcBall_le (normSq3_axisVec_le hx)
    refine (Canon.BallArc.circleFunction_eq_zero (normSq3_le_one_iff.1 hle)).1 ?_
    show Canon.BallArc.circleFunction (toArcBall (axisVec x)) = 0
    rw [toArcBall_axisVec]
    have : (9 : ℝ) + x ^ 2 ≠ 0 := by positivity
    apply Complex.ext <;> simp [Canon.BallArc.circleFunction]
    · field_simp
      ring
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_axisVec_of_point ht
    exact ⟨x, hx, by dsimp only; rw [← e]; exact toArcBall_ofArcBall (normSq3_point_le ht)⟩

/-- Along the diameter the second vector goes to a combination of the normal of the arc, with
a coefficient that is not negative, and the second vector. -/
theorem fderiv_toArcBall_axis {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    fderiv ℝ toArcBall (axisVec x) (EuclideanSpace.single 1 1) =
      (12 * Real.sin (π / 2 * x ^ 2) / (9 + x ^ 2)) • arcNormalAt (toArcBall (axisVec x)) -
        (16 * Real.cos (π / 2 * x ^ 2) / (9 + x ^ 2)) • EuclideanSpace.single 1 1 := by
  refine hasLineDerivAt_toArcBall (normSq3_axisVec_le hx) ?_
  have hγ : HasDerivAt (fun s : ℝ => axisVec x + s • EuclideanSpace.single 1 (1 : ℝ))
      (EuclideanSpace.single 1 1 : E3) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single 1 1 : E3)).const_add
      (axisVec x)
  have h0 := hasDerivAt_vStretch (a := 1 / 8) hγ
    (by rw [zero_smul, add_zero]; exact vStretchFactor_pos (by norm_num) (normSq3_axisVec_le hx))
  have h1 := hasDerivAt_stretch (c := 2) (hasDerivAt_axisTwist 1 (hasDerivAt_mirrorTwist h0))
    (stretchFactor_two_pos _)
  have hne : (9 : ℝ) + x ^ 2 ≠ 0 := by positivity
  refine (hasDerivAt_raise (ε := 1) h1 ?_).congr_deriv ?_
  · rw [zero_smul, add_zero, vStretch_axisVec, mirrorTwist_axisVec, axisTwist_axisVec,
      stretch_axisVec, raiseDen, normSq3_axisVec]
    simpa [axisVec] using hne
  rw [toArcBall_axisVec]
  simp only [zero_smul, add_zero, vStretch_axisVec, mirrorTwist_axisVec, axisTwist_axisVec,
    stretch_axisVec]
  ext i
  fin_cases i <;> simp [axisVec, arcNormalAt, raiseDen, normSq3, stretchFactor, vStretchFactor,
    verticalAngle, axisAngle] <;> field_simp <;> ring

/-! ### The south pole and the orientation -/

/-- The south pole in space. -/
def bottomVec : E3 := !₂[0, 0, -1]

theorem stretchFactor_bottomVec : stretchFactor 2 bottomVec = 4 := by
  norm_num [stretchFactor, bottomVec, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

theorem stretch_bottomVec : stretch 2 bottomVec = bottomVec := by
  rw [stretch, stretchFactor_bottomVec, sqrt_four]
  ext i
  fin_cases i <;> simp [bottomVec]

theorem vStretchFactor_bottomVec : vStretchFactor (1 / 8) bottomVec = 1 / 64 := by
  norm_num [vStretchFactor, bottomVec, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem sqrt_inv_sixty_four : √(1 / 64 : ℝ) = 1 / 8 := by
  rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem vStretch_bottomVec : vStretch (1 / 8) bottomVec = bottomVec := by
  rw [vStretch, vStretchFactor_bottomVec, sqrt_inv_sixty_four]
  ext i
  fin_cases i <;> simp [bottomVec]

theorem mirrorTwist_bottomVec : mirrorTwist bottomVec = bottomVec := by
  ext i
  fin_cases i <;> simp [mirrorTwist, bottomVec]

theorem axisTwist_bottomVec (ε : ℝ) : axisTwist ε bottomVec = bottomVec := by
  ext i
  fin_cases i <;> simp [axisTwist, axisAngle, bottomVec]

theorem raiseDen_bottomVec : raiseDen 1 bottomVec = 4 := by
  norm_num [raiseDen, normSq3, bottomVec, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The differential at the south pole. -/
theorem fderiv_toArcBall_bottom (w : E3) :
    fderiv ℝ toArcBall bottomVec w = !₂[8 * w 1, 16 * w 0, 32 * w 2] := by
  have hle : normSq3 bottomVec ≤ 1 := by simp [normSq3, bottomVec]
  refine hasLineDerivAt_toArcBall hle ?_
  have hγ : HasDerivAt (fun s : ℝ => bottomVec + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add bottomVec
  have h0 := hasDerivAt_vStretch (a := 1 / 8) hγ
    (by rw [zero_smul, add_zero]; exact vStretchFactor_pos (by norm_num) hle)
  have h1 := hasDerivAt_stretch (c := 2) (hasDerivAt_axisTwist 1 (hasDerivAt_mirrorTwist h0))
    (stretchFactor_two_pos _)
  refine (hasDerivAt_raise (ε := 1) h1 ?_).congr_deriv ?_
  · rw [zero_smul, add_zero, vStretch_bottomVec, mirrorTwist_bottomVec, axisTwist_bottomVec,
      stretch_bottomVec, raiseDen_bottomVec]
    norm_num
  simp only [zero_smul, add_zero, vStretch_bottomVec, mirrorTwist_bottomVec, axisTwist_bottomVec,
    stretch_bottomVec, raiseDen_bottomVec, stretchFactor_bottomVec, sqrt_four,
    vStretchFactor_bottomVec, sqrt_inv_sixty_four]
  ext i
  fin_cases i <;>
    norm_num [bottomVec, verticalAngle, axisAngle, normSq3, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail] <;> ring

/-- The motion reverses the orientation of space on the ball. -/
theorem preservesOrientationAt_toArcBall {p : E3} (hp : normSq3 p ≤ 1) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 3) (-Canon.standardOrientation 3)
      toArcBall p := by
  have hmem : ∀ {q : E3}, q ∈ closedBall (0 : E3) 1 → normSq3 q ≤ 1 := fun hq =>
    normSq3_le_one_iff.2 (mem_closedBall_zero_iff.1 hq)
  have hb : ∀ q ∈ closedBall (0 : E3) 1,
      Bijective (Canon.differential (𝓡 3) (𝓡 3) toArcBall q) := fun q hq => by
    rw [Canon.Skein.Closure.differential_eq_fderiv]
    exact bijective_fderiv_toArcBall (hmem hq)
  have hbottom : bottomVec ∈ closedBall (0 : E3) 1 :=
    mem_closedBall_zero_iff.2 (normSq3_le_one_iff.1 (by simp [normSq3, bottomVec]))
  refine Canon.PreservesOrientationAt.of_isPreconnected (x := bottomVec)
    (convex_closedBall (0 : E3) 1).isPreconnected
    (fun q hq => (((contDiffAt_toArcBall (hmem hq)).of_le (by simp)).contMDiffAt))
    hb hbottom ?_ (mem_closedBall_zero_iff.2 (normSq3_le_one_iff.1 hp))
  refine (Canon.preservesOrientationAt_or_neg (hb _ hbottom)).resolve_left fun h => ?_
  rw [Canon.GraphSplitting.preservesOrientationAt_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at h
  simp [LinearMap.toMatrix_apply, fderiv_toArcBall_bottom] at h
  linarith

end CGP.UnitBall

end
