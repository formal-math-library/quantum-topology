/-
The depth and the projection of the collar of the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Angles
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Boost

/-!
# The collar of the two-point drawing

Outside the loop the unit disc is swept out by the points at depth `1 - δ` in the directions of
the circle, `δ` running from `0` on the loop to `1` on the circle.  The projection to the circle
sends the directions of the two legs at each depth to `(0, ±1)`.

## Main definitions

* `DefectTQFT.TwoPointDisc.radial`, `DefectTQFT.TwoPointDisc.polarPt`: the points.
* `DefectTQFT.TwoPointDisc.depth`, `DefectTQFT.TwoPointDisc.proj`: the depth and the projection.

## Main results

* `DefectTQFT.TwoPointDisc.bijOn_proj_depth`: they are coordinates outside the loop.
* `DefectTQFT.TwoPointDisc.eq_zero_of_fderiv`: they are regular there.
* `DefectTQFT.TwoPointDisc.proj_north`, `DefectTQFT.TwoPointDisc.proj_south`: the fibres.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The squared length. -/
def lenSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- The sine squared of the direction. -/
def sinSq (p : ℝ × ℝ) : ℝ := p.2 ^ 2 / lenSq p

/-- The direction. -/
def dir (p : ℝ × ℝ) : ℝ × ℝ := (√(lenSq p))⁻¹ • p

/-- The squared radius at the parameter `δ`, from the loop at `0` to the circle at `1`. -/
def radiusSq (δ u : ℝ) : ℝ := δ + (1 - δ) * loopSq u

/-- The point in the direction of the unit vector `e` at the parameter `δ`. -/
def radial (δ : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := √(radiusSq δ (e.2 ^ 2)) • e

/-- The point in the direction `t` at the parameter `δ`. -/
def polarPt (δ t : ℝ) : ℝ × ℝ := radial δ (cos t, sin t)

/-- A cut-off near the centre. -/
def blend (r : ℝ) : ℝ := smoothTransition (2000 * r - 2)

/-- The depth. -/
def depth (p : ℝ × ℝ) : ℝ :=
  (1 - lenSq p) * (blend (lenSq p) * (1 - loopSq (sinSq p))⁻¹ + (1 - blend (lenSq p)) * 2)

/-- The half tangents' middle of the two legs at the parameter `δ`. -/
def shiftMid (δ : ℝ) : ℝ := (tan (northAngle δ / 2) + tan (southAngle δ / 2)) / 2

/-- Half the distance of the half tangents of the two legs at the parameter `δ`. -/
def shiftHalf (δ : ℝ) : ℝ := (tan (northAngle δ / 2) - tan (southAngle δ / 2)) / 2

/-- The projection to the circle. -/
def proj (p : ℝ × ℝ) : ℝ × ℝ :=
  boost (shiftMid (1 - depth p)) (shiftHalf (1 - depth p)) (dir p)

theorem lenSq_nonneg (p : ℝ × ℝ) : 0 ≤ lenSq p := by unfold lenSq; positivity

theorem sinSq_mem (p : ℝ × ℝ) : sinSq p ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sq_nonneg _) (lenSq_nonneg p), ?_⟩
  rcases eq_or_ne (lenSq p) 0 with h | h
  · simp [sinSq, h]
  · rw [sinSq, div_le_one ((lenSq_nonneg p).lt_of_ne' h)]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem sq_snd_mem {e : ℝ × ℝ} (he : lenSq e = 1) : e.2 ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by unfold lenSq at he; nlinarith [sq_nonneg e.1]⟩

theorem lenSq_cos_sin (t : ℝ) : lenSq (cos t, sin t) = 1 := cos_sq_add_sin_sq t

theorem radiusSq_pos {δ u : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 490 ≤ radiusSq δ u := by
  have h1 := le_loopSq hu.1 hu.2
  unfold radiusSq
  nlinarith [hδ.1, hδ.2]

theorem lenSq_smul (r : ℝ) (e : ℝ × ℝ) : lenSq (r • e) = r ^ 2 * lenSq e := by
  simp [lenSq]
  ring

theorem lenSq_radial {δ : ℝ} {e : ℝ × ℝ} (he : lenSq e = 1) (h : 0 ≤ radiusSq δ (e.2 ^ 2)) :
    lenSq (radial δ e) = radiusSq δ (e.2 ^ 2) := by
  rw [radial, lenSq_smul, sq_sqrt h, he, mul_one]

theorem dir_radial {δ : ℝ} {e : ℝ × ℝ} (he : lenSq e = 1) (h : 0 < radiusSq δ (e.2 ^ 2)) :
    dir (radial δ e) = e := by
  rw [dir, lenSq_radial he h.le, radial, smul_smul, inv_mul_cancel₀ (sqrt_ne_zero'.2 h), one_smul]

theorem sinSq_radial {δ : ℝ} {e : ℝ × ℝ} (he : lenSq e = 1) (h : 0 < radiusSq δ (e.2 ^ 2)) :
    sinSq (radial δ e) = e.2 ^ 2 := by
  rw [sinSq, lenSq_radial he h.le]
  simp only [radial, Prod.smul_snd, smul_eq_mul, mul_pow, sq_sqrt h.le]
  field_simp

theorem one_sub_loopSq_pos (p : ℝ × ℝ) : 0 < 1 - loopSq (sinSq p) := by
  linarith [loopSq_le (sinSq_mem p).2]

theorem depth_of_le {p : ℝ × ℝ} (h : 3 / 2000 ≤ lenSq p) :
    depth p = (1 - lenSq p) / (1 - loopSq (sinSq p)) := by
  rw [depth, blend, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The depth at the parameter `δ` is `1 - δ`. -/
theorem depth_radial {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) {e : ℝ × ℝ} (he : lenSq e = 1) :
    depth (radial δ e) = 1 - δ := by
  have h := radiusSq_pos hδ (sq_snd_mem he)
  have h' : 0 < radiusSq δ (e.2 ^ 2) := by linarith
  rw [depth_of_le (by rw [lenSq_radial he h'.le]; linarith), lenSq_radial he h'.le,
    sinSq_radial he h', div_eq_iff (by linarith [loopSq_le (sq_snd_mem he).2]), radiusSq]
  ring

theorem lenSq_dir {p : ℝ × ℝ} (h : 0 < lenSq p) : lenSq (dir p) = 1 := by
  rw [dir, lenSq_smul, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- Away from the centre a point is recovered from its direction and its depth. -/
theorem radial_dir {p : ℝ × ℝ} (h : 3 / 2000 ≤ lenSq p) :
    radial (1 - depth p) (dir p) = p := by
  have h0 : 0 < lenSq p := by linarith
  have hu : (dir p).2 ^ 2 = sinSq p := by
    simp only [dir, sinSq, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow, sq_sqrt h0.le]
    rw [inv_mul_eq_div]
  have hR : radiusSq (1 - depth p) (sinSq p) = lenSq p := by
    rw [radiusSq, depth_of_le h]
    field_simp [(one_sub_loopSq_pos p).ne']
    ring
  rw [radial, hu, hR, dir, smul_smul, mul_inv_cancel₀ (sqrt_ne_zero'.2 h0), one_smul]

/-- Outside the loop the depth is at most `1`, inside more. -/
theorem depth_le_one_iff (p : ℝ × ℝ) :
    depth p ≤ 1 ↔ loopSq (sinSq p) ≤ lenSq p := by
  have hb := smoothTransition.le_one (2000 * lenSq p - 2)
  have hb0 := smoothTransition.nonneg (2000 * lenSq p - 2)
  have h1 := one_sub_loopSq_pos p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    push Not at hc
    have hK : 1 < (1 - lenSq p) * (1 - loopSq (sinSq p))⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div h1]
      linarith
    have h2 : 1 < (1 - lenSq p) * 2 := by linarith [loopSq_le (sinSq_mem p).2]
    unfold depth blend at h
    rcases hb0.lt_or_eq with hb0 | hb0
    · nlinarith [mul_lt_mul_of_pos_left hK hb0, mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 hb)]
    · rw [← hb0] at h
      linarith
  · have hr : 3 / 2000 ≤ lenSq p := by
      linarith [le_loopSq (sinSq_mem p).1 (sinSq_mem p).2]
    rw [depth_of_le hr, div_le_one h1]
    linarith

theorem depth_nonneg {p : ℝ × ℝ} (hp : lenSq p ≤ 1) : 0 ≤ depth p := by
  have hb := smoothTransition.le_one (2000 * lenSq p - 2)
  have hb0 := smoothTransition.nonneg (2000 * lenSq p - 2)
  unfold depth blend
  have := one_sub_loopSq_pos p
  refine mul_nonneg (by linarith) (add_nonneg (mul_nonneg hb0 (by positivity)) ?_)
  linarith

theorem depth_eq_zero_iff {p : ℝ × ℝ} (hp : lenSq p ≤ 1) : depth p = 0 ↔ lenSq p = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [depth, h]⟩
  by_contra hne
  have hlt : lenSq p < 1 := hp.lt_of_ne hne
  have hb := smoothTransition.le_one (2000 * lenSq p - 2)
  have hb0 := smoothTransition.nonneg (2000 * lenSq p - 2)
  have h1 : 1 ≤ (1 - loopSq (sinSq p))⁻¹ :=
    (one_le_inv₀ (one_sub_loopSq_pos p)).2
      (by linarith [loopSq_pos (u := sinSq p) (sinSq_mem p).2])
  have : 0 < depth p := by
    unfold depth blend
    refine mul_pos (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 hb0]
  linarith

theorem le_lenSq_of_depth {p : ℝ × ℝ} (hd : depth p ≤ 1) :
    1 / 490 ≤ lenSq p :=
  (le_loopSq (sinSq_mem p).1 (sinSq_mem p).2).trans ((depth_le_one_iff p).1 hd)

theorem contDiff_lenSq : ContDiff ℝ ∞ lenSq := by unfold lenSq; fun_prop

theorem contDiffAt_sinSq {p : ℝ × ℝ} (h : lenSq p ≠ 0) : ContDiffAt ℝ ∞ sinSq p :=
  ContDiffAt.div (by fun_prop) contDiff_lenSq.contDiffAt h

theorem contDiff_depth : ContDiff ℝ ∞ depth := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hb : ContDiff ℝ ∞ fun q => blend (lenSq q) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_lenSq).sub contDiff_const)
  rcases lt_or_ge (lenSq p) (1 / 1000) with h | h
  · refine (((contDiff_const.sub contDiff_lenSq).mul contDiff_const).contDiffAt :
      ContDiffAt ℝ ∞ (fun q => (1 - lenSq q) * 2) p).congr_of_eventuallyEq ?_
    filter_upwards [contDiff_lenSq.continuous.continuousAt.eventually (gt_mem_nhds h)] with q hq
    rw [depth, blend, smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · have h0 : lenSq p ≠ 0 := by linarith
    have hl : ContDiffAt ℝ ∞ (fun q => loopSq (sinSq q)) p :=
      ((contDiff_gauge.contDiffAt.comp p (contDiffAt_sinSq h0)).inv
        (gauge_pos (sinSq_mem p).2).ne')
    exact (contDiff_const.sub contDiff_lenSq).contDiffAt.mul
      ((hb.contDiffAt.mul ((contDiffAt_const.sub hl).inv (one_sub_loopSq_pos p).ne')).add
        ((contDiff_const.sub hb).mul contDiff_const).contDiffAt)

theorem half_mem_Ioo {t : ℝ} (ht : t ∈ Icc (-(π / 2)) (π / 2)) :
    t / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩

theorem northAngle_mem_half (δ : ℝ) : northAngle δ ∈ Icc (-(π / 2)) (π / 2) :=
  ⟨by linarith [(northAngle_mem δ).1, alpha_pos, pi_pos], (northAngle_mem δ).2⟩

theorem southAngle_mem_half (δ : ℝ) : southAngle δ ∈ Icc (-(π / 2)) (π / 2) :=
  ⟨(southAngle_mem δ).1, by linarith [(southAngle_mem δ).2, beta_le, pi_gt_three]⟩

theorem shiftHalf_pos (δ : ℝ) : 0 < shiftHalf δ := by
  have h := strictMonoOn_tan (half_mem_Ioo (southAngle_mem_half δ))
    (half_mem_Ioo (northAngle_mem_half δ)) (by linarith [southAngle_lt_northAngle δ δ])
  unfold shiftHalf
  linarith

theorem contDiff_tan_half {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ δ, f δ ∈ Icc (-(π / 2)) (π / 2)) : ContDiff ℝ ∞ fun δ => tan (f δ / 2) :=
  contDiff_iff_contDiffAt.2 fun δ =>
    ContDiffAt.comp δ (g := tan) (f := fun x => f x / 2)
      (contDiffAt_tan.2 (cos_pos_of_mem_Ioo (half_mem_Ioo (h δ))).ne')
      (hf.contDiffAt.div_const 2)

theorem contDiff_shiftMid : ContDiff ℝ ∞ shiftMid :=
  ((contDiff_tan_half contDiff_northAngle northAngle_mem_half).add
    (contDiff_tan_half contDiff_southAngle southAngle_mem_half)).div_const 2

theorem contDiff_shiftHalf : ContDiff ℝ ∞ shiftHalf :=
  ((contDiff_tan_half contDiff_northAngle northAngle_mem_half).sub
    (contDiff_tan_half contDiff_southAngle southAngle_mem_half)).div_const 2

theorem contDiffAt_dir {p : ℝ × ℝ} (h : 0 < lenSq p) : ContDiffAt ℝ ∞ dir p :=
  ((contDiff_lenSq.contDiffAt.sqrt h.ne').inv (sqrt_ne_zero'.2 h)).smul contDiffAt_id

theorem contDiffAt_proj {p : ℝ × ℝ} (h : 0 < lenSq p) : ContDiffAt ℝ ∞ proj p := by
  have hd : ContDiffAt ℝ ∞ (fun q => 1 - depth q) p :=
    (contDiff_const.sub contDiff_depth).contDiffAt
  exact ContDiffAt.comp p
    (g := fun z : ℝ × ℝ × (ℝ × ℝ) => boost z.1 z.2.1 z.2.2)
    (f := fun q => (shiftMid (1 - depth q), shiftHalf (1 - depth q), dir q))
    (contDiffAt_boost (boostDen_pos (shiftHalf_pos _) (lenSq_dir h)).ne')
    ((contDiff_shiftMid.contDiffAt.comp p hd).prodMk
      ((contDiff_shiftHalf.contDiffAt.comp p hd).prodMk (contDiffAt_dir h)))

/-- The point over the unit vector `e` of the circle at the depth `d`. -/
def unproj (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  radial (1 - z.2) (boost (-shiftMid (1 - z.2) / shiftHalf (1 - z.2)) (shiftHalf (1 - z.2))⁻¹ z.1)

theorem lenSq_proj {p : ℝ × ℝ} (h : 0 < lenSq p) : lenSq (proj p) = 1 :=
  boost_sq_add (shiftHalf_pos _) (lenSq_dir h)

theorem unproj_proj {p : ℝ × ℝ} (h : 3 / 2000 ≤ lenSq p) : unproj (proj p, depth p) = p := by
  simp only [unproj, proj]
  rw [boost_boost (shiftHalf_pos _) (lenSq_dir (by linarith)), radial_dir h]

theorem proj_of_lenSq_eq_one {p : ℝ × ℝ} (h : lenSq p = 1) : proj p = p := by
  have hd : depth p = 0 := by simp [depth, h]
  have h1 : northAngle 1 = π / 2 := northAngle_of_ge (by norm_num)
  have h2 : southAngle 1 = -(π / 2) := southAngle_of_ge (by norm_num)
  rw [proj, hd, sub_zero, show shiftMid 1 = 0 by simp [shiftMid, h1, h2, neg_div, tan_neg],
    show shiftHalf 1 = 1 by
      rw [shiftHalf, h1, h2, show π / 2 / 2 = π / 4 by ring, show -(π / 2) / 2 = -(π / 4) by ring,
        tan_neg, tan_pi_div_four]
      norm_num, boost_zero_one, dir, h, sqrt_one, inv_one, one_smul]

/-- **The coordinates outside the loop.** -/
theorem bijOn_proj_depth :
    BijOn (fun p => (proj p, depth p)) {p | lenSq p ≤ 1 ∧ depth p ≤ 1}
      ({e | lenSq e = 1} ×ˢ Icc 0 1) := by
  have hr : ∀ {p : ℝ × ℝ}, lenSq p ≤ 1 → depth p ≤ 1 → 3 / 2000 ≤ lenSq p := fun _ hd =>
    le_trans (by norm_num) (le_lenSq_of_depth hd)
  refine ⟨fun p hp => ⟨lenSq_proj (by linarith [hr hp.1 hp.2]), depth_nonneg hp.1, hp.2⟩,
    fun p hp q hq h => ?_, ?_⟩
  · rw [← unproj_proj (hr hp.1 hp.2), ← unproj_proj (hr hq.1 hq.2)]
    exact congrArg unproj h
  · rintro ⟨e, d⟩ ⟨he : lenSq e = 1, hd⟩
    have hσ := shiftHalf_pos (1 - d)
    set e' := boost (-shiftMid (1 - d) / shiftHalf (1 - d)) (shiftHalf (1 - d))⁻¹ e with he'
    have hu : lenSq e' = 1 := boost_sq_add (inv_pos.2 hσ) he
    have hδ : 1 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
    have hpos : 0 < radiusSq (1 - d) (e'.2 ^ 2) := by
      linarith [radiusSq_pos hδ (sq_snd_mem hu)]
    have hdep : depth (radial (1 - d) e') = d := by rw [depth_radial hδ hu, sub_sub_cancel]
    refine ⟨radial (1 - d) e', ⟨?_, hdep.trans_le hd.2⟩, ?_⟩
    · rw [lenSq_radial hu hpos.le, radiusSq]
      nlinarith [loopSq_le (sq_snd_mem hu).2, hδ.2]
    · refine Prod.ext ?_ hdep
      show proj (radial (1 - d) e') = e
      rw [proj, hdep, dir_radial hu hpos, he']
      convert boost_boost (m := -shiftMid (1 - d) / shiftHalf (1 - d)) (inv_pos.2 hσ) he using 2
      · field_simp
      · rw [inv_inv]

/-- **The coordinates are regular.** -/
theorem eq_zero_of_fderiv {p : ℝ × ℝ} (hp : lenSq p ≤ 1) (hd : depth p ≤ 1) {v : ℝ × ℝ}
    (h1 : fderiv ℝ depth p v = 0) (h2 : fderiv ℝ proj p v = 0) : v = 0 := by
  have hr : 3 / 2000 < lenSq p := lt_of_lt_of_le (by norm_num) (le_lenSq_of_depth hd)
  have h0 : 0 < lenSq p := by linarith
  let m := shiftMid (1 - depth p)
  let σ := shiftHalf (1 - depth p)
  have hσ : 0 < σ := shiftHalf_pos _
  have hu : lenSq (proj p) = 1 := lenSq_proj h0
  have hδ : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => 1 - z.2) (proj p, depth p) := by fun_prop
  have hb : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ =>
      boost (-shiftMid (1 - z.2) / shiftHalf (1 - z.2)) (shiftHalf (1 - z.2))⁻¹ z.1)
      (proj p, depth p) :=
    ContDiffAt.comp (proj p, depth p)
      (g := fun z : ℝ × ℝ × (ℝ × ℝ) => boost z.1 z.2.1 z.2.2)
      (f := fun z : (ℝ × ℝ) × ℝ => (-shiftMid (1 - z.2) / shiftHalf (1 - z.2),
        (shiftHalf (1 - z.2))⁻¹, z.1))
      (contDiffAt_boost (boostDen_pos (inv_pos.2 hσ) hu).ne')
      ((((contDiff_shiftMid.contDiffAt.comp _ hδ).neg).div
          (contDiff_shiftHalf.contDiffAt.comp _ hδ) hσ.ne').prodMk
        (((contDiff_shiftHalf.contDiffAt.comp _ hδ).inv hσ.ne').prodMk contDiffAt_fst))
  have hR : 0 < radiusSq (1 - depth p) (sinSq p) := by
    have := radiusSq_pos (δ := 1 - depth p) ⟨by linarith, by linarith [depth_nonneg hp]⟩
      (sinSq_mem p)
    linarith
  have hval : boost (-m / σ) σ⁻¹ (proj p) = dir p := boost_boost hσ (lenSq_dir h0)
  have hG : DifferentiableAt ℝ unproj (proj p, depth p) := by
    refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
    unfold unproj radial radiusSq
    refine ContDiffAt.smul (ContDiffAt.sqrt ?_ ?_) hb
    · refine hδ.add ((contDiffAt_const.sub hδ).mul
        ((contDiff_gauge.contDiffAt.comp _ ((contDiffAt_snd.comp _ hb).pow 2)).inv ?_))
      exact (gauge_pos (sq_snd_mem (boost_sq_add (inv_pos.2 hσ) hu)).2).ne'
    · show radiusSq (1 - depth p) ((boost (-m / σ) σ⁻¹ (proj p)).2 ^ 2) ≠ 0
      rw [hval]
      simp only [dir, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow, sq_sqrt h0.le]
      rw [inv_mul_eq_div]
      exact hR.ne'
  have hev : (fun q => unproj (proj q, depth q)) =ᶠ[𝓝 p] id := by
    filter_upwards [contDiff_lenSq.continuous.continuousAt.eventually (lt_mem_nhds hr)] with q hq
      using unproj_proj hq.le
  have hF : HasFDerivAt (fun q => (proj q, depth q))
      ((fderiv ℝ proj p).prod (fderiv ℝ depth p)) p :=
    ((contDiffAt_proj h0).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((contDiff_depth.differentiable (by simp)) p).hasFDerivAt
  have h3 := ((hG.hasFDerivAt.comp p hF).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id p)
  have h4 := DFunLike.congr_fun h3 v
  simpa [h1, h2, Prod.mk_zero_zero] using h4.symm

theorem proj_polarPt {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    proj (polarPt δ t) = boost (shiftMid δ) (shiftHalf δ) (cos t, sin t) := by
  have hu := lenSq_cos_sin t
  have hpos : 0 < radiusSq δ ((cos t, sin t).2 ^ 2) := by
    linarith [radiusSq_pos hδ (sq_snd_mem hu)]
  rw [polarPt, proj, depth_radial hδ hu, dir_radial hu hpos, sub_sub_cancel]

/-- The fibre over `(0, 1)`. -/
theorem proj_north {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    proj (polarPt δ (northAngle δ)) = (0, 1) := by
  rw [proj_polarPt hδ]
  have h := northAngle_mem_half δ
  exact boost_halfTangent (shiftHalf_pos δ) (Or.inl rfl)
    ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩ (by simp [shiftMid, shiftHalf]; ring)

/-- The fibre over `(0, -1)`. -/
theorem proj_south {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    proj (polarPt δ (southAngle δ)) = (0, -1) := by
  rw [proj_polarPt hδ]
  have h := southAngle_mem_half δ
  exact boost_halfTangent (shiftHalf_pos δ) (Or.inr rfl)
    ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩ (by simp [shiftMid, shiftHalf]; ring)

end DefectTQFT.TwoPointDisc

end
