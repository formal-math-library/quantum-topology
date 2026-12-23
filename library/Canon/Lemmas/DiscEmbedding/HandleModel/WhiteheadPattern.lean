/-
The back of the twisted child is a Whitehead double.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The twisted child and its back

The upper child handle, moved by the twist over the lower one, is the handle which a kinky handle
leaves in the handle. On the back it runs once forward and back along the circle, in the windows
round `0` and `1` at the pass kept by the twist and round `1 / 2` at the pass which the twist
swings over the lower half. So it may be used in a Whitehead stage, for both senses of the twist.
-/

open Set Metric Topology
open scoped Real

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock BingWhitehead

noncomputable section

/-! ### The fibre over a slice -/

theorem abs_arctan_le (a : ℝ) : |Real.arctan a| ≤ |a| := by
  have key : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hx
    · rw [Real.arctan_zero]
    · have h := Real.lt_tan (by simpa using Real.arctan_strictMono hx) (Real.arctan_lt_pi_div_two x)
      rw [Real.tan_arctan] at h
      exact h.le
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using Real.arctan_mono h)]
    exact key a h
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using Real.arctan_mono h), ← Real.arctan_neg]
    exact key (-a) (by linarith)

theorem round_of_norm_eq_one {v : ℝ × ℝ} (hv : ‖v‖ = 1) :
    round v = ‖(⟨v.2, v.1⟩ : ℂ)‖⁻¹ • (⟨v.2, v.1⟩ : ℂ) := by
  show _ • imRe.symm v = _
  rw [imRe_symm_apply, hv, one_div]

/-- The side `u = -1` of the square on the circle. -/
theorem round_side {Y : ℝ} (hY : |Y| ≤ 1) :
    round (Y, -1) = unitPoint (1 / 2 - Real.arctan Y / (2 * π)) := by
  have hn : ‖((Y, -1) : ℝ × ℝ)‖ = 1 := by
    rw [Prod.norm_def, norm_neg, norm_one, Real.norm_eq_abs]
    exact max_eq_right hY
  have hr : ‖(⟨-1, Y⟩ : ℂ)‖ = Real.sqrt (1 + Y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    show (-1 : ℝ) * -1 + Y * Y = _
    ring
  rw [round_of_norm_eq_one hn, hr]
  have he : 2 * π * (1 / 2 - Real.arctan Y / (2 * π)) = π - Real.arctan Y := by
    field_simp
  apply Complex.ext
  · rw [unitPoint_re, he, Real.cos_pi_sub, Real.cos_arctan, Complex.smul_re, smul_eq_mul]
    ring
  · rw [unitPoint_im, he, Real.sin_pi_sub, Real.sin_arctan, Complex.smul_im, smul_eq_mul]
    ring

/-- The fibre coordinate at a point of the back over a slice, from its place in the back disc:
at the level of the bottom beside the two windows, in the windows at their ends. -/
theorem fibre_blockOf {x : ℝ} (hx : |x| < 1) {q : ℂ} (hq : ‖q‖ ≤ 1) (hq' : 1 / 16 < ‖q‖) :
    (|q.re| ≤ |q.im| → (toHandle (blockOf x (backPoint q))).2 = ‖q‖⁻¹ • (⟨q.re, -|q.im|⟩ : ℂ)) ∧
    ∀ s : ℝ, (s = 1 ∨ s = -1) → |q.im| ≤ s * q.re →
      0 < s * (toHandle (blockOf x (backPoint q))).2.re ∧
        |(toHandle (blockOf x (backPoint q))).2.im| ≤
          s * (toHandle (blockOf x (backPoint q))).2.re := by
  set r := ‖q‖ with hr
  have hr0 : 0 < r := by linarith
  set e := r⁻¹ • q with he
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have hc := backPoint_mem hq
  have hs : (backPoint q).1 = square e := by
    rw [he, square_smul (inv_nonneg.2 hr0.le), backPoint, max_eq_right hq'.le]
  set c := backPoint q
  have hP := blockOf_mem hx hc.1.le
  set P := blockOf x c
  obtain ⟨k, hk, hsq⟩ := exists_square_eq_smul e
  have hu : P.2 = (square e).2 := by rw [← hs]; rfl
  have hτ : |(blockMap P.1).2| ≤ 1 :=
    (_root_.norm_snd_le _).trans ((norm_blockMap _).trans_le hP.1.1)
  refine ⟨fun h => ?_, fun s hs' h => ?_⟩
  · have habs : |e.re| ≤ |e.im| := by
      rw [he, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have h1 := square_of_abs_re_le hen habs
    have hb : P.1 ∈ bottom := by
      refine Or.inl (mem_band_iff.2 ⟨hP.2.1.le, ⟨hP.2.2, (upperSlab_bounds hP).2.1⟩, ?_, Or.inl ?_⟩)
      · have := (upperSlab_bounds hP).1
        rwa [sliceWidth, max_eq_left hP.2.2] at this
      · show |unsquash _ c.1.1 * sliceWidth (cubeHeight c)| = cubeHeight c + 2
        have hz : -1 ≤ cubeHeight c := hP.2.2
        rw [abs_mul, abs_unsquash (squeeze_mem _) (cube_bounds hc.1.le).1, hs, h1, mul_one,
          add_sub_cancel, div_one, one_mul, sliceWidth, max_eq_left hz, abs_of_nonneg (by linarith)]
    show round ((blockMap P.1).2, P.2) = _
    rw [blockMap_bottom hb, hu]
    have hu1 : |(square e).2| ≤ 1 := (abs_square_le hen.le).2
    rw [round_of_norm_eq_one (v := (-1, (square e).2)) (by
      rw [Prod.norm_def, norm_neg, norm_one, Real.norm_eq_abs]
      exact max_eq_left hu1)]
    have hk0 : k * |e.im| = 1 := by
      rw [hsq, Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg hk] at h1
      exact h1
    have hv : (⟨(square e).2, -1⟩ : ℂ) = (k / r) • (⟨q.re, -|q.im|⟩ : ℂ) := by
      apply Complex.ext
      · rw [Complex.smul_re, smul_eq_mul]
        show (square e).2 = k / r * q.re
        rw [hsq, Prod.smul_snd, he, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        ring
      · rw [Complex.smul_im, smul_eq_mul]
        show -1 = k / r * -|q.im|
        rw [← hk0, he, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr0)]
        ring
    have hkp : 0 < k / r := div_pos (lt_of_le_of_ne hk fun h0 => by
      rw [← h0, zero_mul] at hk0; exact zero_ne_one hk0) hr0
    have hqn : ‖(⟨q.re, -|q.im|⟩ : ℂ)‖ = r := by
      rw [hr, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      congr 1
      show q.re * q.re + -|q.im| * -|q.im| = _
      rw [neg_mul_neg, abs_mul_abs_self]
    rw [hv, norm_smul, Real.norm_of_nonneg hkp.le, hqn, smul_smul]
    congr 1
    have : k ≠ 0 := fun h0 => by rw [h0, zero_div] at hkp; exact lt_irrefl _ hkp
    field_simp
  · have habs : |e.im| ≤ |e.re| := by
      rw [he, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
      rcases hs' with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have h1 := square_of_abs_im_le hen habs
    have hsu : s * P.2 = 1 := by
      rw [hu]
      have hp : 0 ≤ s * (square e).2 := by
        rw [hsq, Prod.smul_snd, he, Complex.smul_re, smul_eq_mul, smul_eq_mul,
          show s * (k * (r⁻¹ * q.re)) = k * r⁻¹ * (s * q.re) by ring]
        exact mul_nonneg (mul_nonneg hk (inv_nonneg.2 hr0.le)) ((abs_nonneg _).trans h)
      have hs1 : |s| = 1 := by rcases hs' with rfl | rfl <;> simp
      rw [← abs_of_nonneg hp, abs_mul, hs1, one_mul, h1]
    obtain ⟨m, hm, hmr⟩ := exists_round_eq_smul ((blockMap P.1).2, P.2)
    have hm' : 0 < m := lt_of_le_of_ne hm fun h0 => by
      have : ‖round ((blockMap P.1).2, P.2)‖ = 0 := by rw [hmr, ← h0, zero_smul, norm_zero]
      rw [norm_round, norm_eq_zero, Prod.mk_eq_zero] at this
      rw [this.2, mul_zero] at hsu
      exact zero_ne_one hsu
    show 0 < s * (round _).re ∧ |(round _).im| ≤ s * (round _).re
    rw [hmr]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hm]
    rw [show s * (m * P.2) = m * (s * P.2) by ring, hsu, mul_one]
    exact ⟨hm', mul_le_of_le_one_right hm hτ⟩

/-! ### The twisted child -/

/-- The tilt, in turns, of the pass of the upper child in the back disc. -/
def slabTilt (c : ℂ) : ℝ :=
  Real.arctan (squash (1 / 16)
    ((sectionPoint c).re / sliceWidth (5 / 4 - (sectionPoint c).im))) / (2 * π)

/-- The shift of the detour at a point of the child's disc. -/
def kinkShift (n : ℤ) (c : ℂ) : ℝ := -n * slabTilt c

/-- The point of the thick block given by a point of the twisted child. -/
def kinkPoint (n : ℤ) (z : ℂ × ℂ) : (ℝ × ℝ × ℝ) × ℝ :=
  twist n (childPoint true (z.1, kinkFibre (kinkShift n z.1) z.2))

/-- The twisted child. -/
def kinkCore (n : ℤ) (z : ℂ × ℂ) : ℂ × ℂ := toHandle (kinkPoint n z)

theorem childPoint_true (c b : ℂ) : childPoint true (c, b) =
    (((square b).1, (sectionPoint c).re, 5 / 4 - (sectionPoint c).im), (square b).2) := by
  simp only [childPoint, sheet, swap, holePoint, turn, id_eq, neg_sub]

theorem sectionPoint_bounds {c : ℂ} (hc : ‖c‖ ≤ 1) :
    5 / 4 - (sectionPoint c).im ∈ Icc (1 : ℝ) (3 / 2) ∧
      |(sectionPoint c).re| ≤ 5 / 4 - (sectionPoint c).im := by
  have h := (sectionGauge_sectionPoint c).trans_le hc
  simp only [sectionGauge, max_le_iff] at h
  obtain ⟨h1, h2⟩ := abs_le.1 (show |(sectionPoint c).im| ≤ 1 / 4 by linarith [h.1])
  exact ⟨⟨by linarith, by linarith⟩, by linarith [h.2]⟩

theorem childPoint_true_mem_offHole {c b : ℂ} (hc : ‖c‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    childPoint true (c, b) ∈ offHole := by
  refine ⟨childPoint_mem true hc hb, fun _ => Or.inr ?_⟩
  rw [childPoint_true]
  linarith [(sectionPoint_bounds hc).1.1]

theorem abs_squash_tilt {c : ℂ} (hc : ‖c‖ ≤ 1) :
    |squash (1 / 16) ((sectionPoint c).re / sliceWidth (5 / 4 - (sectionPoint c).im))| ≤ 3 / 64 := by
  obtain ⟨⟨hz, hz'⟩, hre⟩ := sectionPoint_bounds hc
  set z := 5 / 4 - (sectionPoint c).im
  set ρ := (sectionPoint c).re / sliceWidth z
  have hρ : |ρ| ≤ 3 / 7 := by
    rw [abs_div, sliceWidth, max_eq_left (by linarith : -1 ≤ z),
      abs_of_pos (by linarith : 0 < z + 2), div_le_iff₀ (by linarith)]
    linarith
  rw [abs_squash ⟨le_rfl, by norm_num⟩ (by linarith), div_le_iff₀ (by linarith [abs_nonneg ρ])]
  linarith

theorem abs_slabTilt_le {c : ℂ} (hc : ‖c‖ ≤ 1) : |slabTilt c| ≤ 1 / 64 := by
  rw [slabTilt, abs_div, abs_of_pos (show 0 < 2 * π by positivity),
    div_le_iff₀ (show 0 < 2 * π by positivity)]
  linarith [(abs_arctan_le _).trans (abs_squash_tilt hc), Real.pi_gt_three]

variable {n : ℤ}

theorem abs_kinkShift_le (hn : n = 1 ∨ n = -1) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    |kinkShift n c| ≤ 1 / 64 := by
  rcases hn with rfl | rfl <;> simpa [kinkShift] using abs_slabTilt_le hc

theorem continuous_slabTilt : Continuous slabTilt := by
  have h1 : Continuous fun c => (sectionPoint c).re :=
    Complex.continuous_re.comp continuous_sectionPoint
  have h2 : Continuous fun c => (sectionPoint c).im :=
    Complex.continuous_im.comp continuous_sectionPoint
  have h3 : Continuous fun c => (sectionPoint c).re / sliceWidth (5 / 4 - (sectionPoint c).im) := by
    unfold sliceWidth
    refine h1.div (((continuous_const.sub h2).max continuous_const).add continuous_const)
      fun c => ?_
    linarith [le_max_right (5 / 4 - (sectionPoint c).im) (-1)]
  refine (Real.continuous_arctan.comp ?_).div_const _
  unfold squash
  refine (continuous_const.mul h3).div
    (continuous_const.sub (continuous_const.mul (h3.abs.min continuous_const))) fun c => ?_
  linarith [(squash_den_ge (k := 1 / 16) ⟨le_rfl, by norm_num⟩
    ((sectionPoint c).re / sliceWidth (5 / 4 - (sectionPoint c).im))).1]

theorem mem_handle_fibre {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 :=
  ⟨mem_closedBall_zero_iff.1 hz.1, mem_closedBall_zero_iff.1 hz.2⟩

theorem continuousOn_kinkPoint (n : ℤ) :
    ContinuousOn (kinkPoint n) (closedBall 0 1 ×ˢ closedBall 0 1) := by
  have hf : Continuous fun z : ℂ × ℂ => kinkFibre (kinkShift n z.1) z.2 :=
    continuous_kinkFibre.comp (f := fun z : ℂ × ℂ => (kinkShift n z.1, z.2))
      ((continuous_const.mul (continuous_slabTilt.comp continuous_fst)).prodMk continuous_snd)
  have hw : Continuous fun z : ℂ × ℂ => sectionPoint z.1 :=
    continuous_sectionPoint.comp continuous_fst
  have h : Continuous fun z : ℂ × ℂ =>
      childPoint true (z.1, kinkFibre (kinkShift n z.1) z.2) := by
    simp only [childPoint_true]
    exact ((continuous_square.comp hf).fst.prodMk ((Complex.continuous_re.comp hw).prodMk
      (continuous_const.sub (Complex.continuous_im.comp hw)))).prodMk
      (continuous_square.comp hf).snd
  exact (continuousOn_twist n).comp h.continuousOn fun z hz => childPoint_true_mem_offHole
    (mem_handle_fibre hz).1 ((norm_kinkFibre _ _).trans_le (mem_handle_fibre hz).2)

theorem kinkPoint_mem (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    kinkPoint n z ∈ offHole :=
  mapsTo_twist n (childPoint_true_mem_offHole hc ((norm_kinkFibre _ _).trans_le hb))

theorem continuousOn_kinkCore (n : ℤ) :
    ContinuousOn (kinkCore n) (closedBall 0 1 ×ˢ closedBall 0 1) :=
  continuous_toHandle.comp_continuousOn (continuousOn_kinkPoint n)

theorem mapsTo_kinkCore (n : ℤ) :
    MapsTo (kinkCore n) (closedBall 0 1 ×ˢ closedBall 0 1) (closedBall 0 1) :=
  fun _ hz => bijOn_toHandle.mapsTo
    (kinkPoint_mem n (mem_handle_fibre hz).1 (mem_handle_fibre hz).2).1

theorem injOn_kinkCore (hn : n = 1 ∨ n = -1) :
    InjOn (kinkCore n) (closedBall 0 1 ×ˢ closedBall 0 1) := by
  intro z hz w hw h
  obtain ⟨hzc, hzb⟩ := mem_handle_fibre hz
  obtain ⟨hwc, hwb⟩ := mem_handle_fibre hw
  have h1 := bijOn_toHandle.injOn (kinkPoint_mem n hzc hzb).1 (kinkPoint_mem n hwc hwb).1 h
  have h2 := (bijOn_twist n).injOn
    (childPoint_true_mem_offHole hzc ((norm_kinkFibre _ _).trans_le hzb))
    (childPoint_true_mem_offHole hwc ((norm_kinkFibre _ _).trans_le hwb)) h1
  have h3 := injOn_childCore true (x₁ := (z.1, kinkFibre (kinkShift n z.1) z.2))
    (x₂ := (w.1, kinkFibre (kinkShift n w.1) w.2))
    ⟨hz.1, mem_closedBall_zero_iff.2 ((norm_kinkFibre _ _).trans_le hzb)⟩
    ⟨hw.1, mem_closedBall_zero_iff.2 ((norm_kinkFibre _ _).trans_le hwb)⟩
    (congrArg toHandle h2)
  simp only [Prod.mk.injEq] at h3
  refine Prod.ext h3.1 (kinkFibre_injective ?_ (h3.1 ▸ h3.2))
  linarith [abs_kinkShift_le hn hwc]

/-- The back of the twisted child is the part of it in the back of the handle. -/
theorem norm_kinkCore_snd_eq_one_iff (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    ‖(kinkCore n z).2‖ = 1 ↔ ‖z.2‖ = 1 := by
  have hb' := (norm_kinkFibre (kinkShift n z.1) z.2).trans_le hb
  rw [kinkCore, kinkPoint,
    norm_toHandle_twist_snd_eq_one_iff n (childPoint_true_mem_offHole hc hb')]
  exact (norm_childCore_snd_eq_one_iff true
    (z := (z.1, kinkFibre (kinkShift n z.1) z.2)) hc hb').trans (by rw [norm_kinkFibre])

/-- The fibre coordinate of the twisted child on the back at a time. -/
def kinkBack (n : ℤ) (c : ℂ) (t : ℝ) : ℂ := (kinkCore n (c, unitPoint t)).2

/-- The fibre of the child at a time. -/
def childTime (n : ℤ) (c : ℂ) (t : ℝ) : ℂ := unitPoint (kinkTime (kinkShift n c) t)

theorem kinkBack_eq (n : ℤ) (c : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kinkBack n c t = (toHandle (twist n (childPoint true (c, childTime n c t)))).2 := by
  have h : kinkFibre (kinkShift n c) (unitPoint t) = childTime n c t := by
    rw [kinkFibre, norm_unitPoint, one_smul, angleOf_unitPoint, kinkCircle_coe _ ht]
    rfl
  show (toHandle (twist n (childPoint true (c, kinkFibre _ (unitPoint t))))).2 = _
  rw [h]

theorem kinkBack_of_outside (n : ℤ) (c : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : 1 / 2 < |(square (childTime n c t)).1|) :
    kinkBack n c t = backFibre true c (kinkTime (kinkShift n c) t) := by
  rw [kinkBack_eq n c ht, twist_of_le n (Or.inl (by rwa [childPoint_true]))]
  rfl

/-- The place in the back disc of a pass of the child in the slab. -/
def passPoint (c : ℂ) (u : ℝ) : ℂ :=
  discHeight (5 / 4 - (sectionPoint c).im) • round
    (squash (1 / 16) ((sectionPoint c).re / sliceWidth (5 / 4 - (sectionPoint c).im)), u)

theorem passPoint_bounds {c : ℂ} (hc : ‖c‖ ≤ 1) {u : ℝ} (hu : |u| = 1) :
    ‖passPoint c u‖ ≤ 1 ∧ 12 / 25 ≤ u * (passPoint c u).re ∧ u * (passPoint c u).re ≤ 51 / 100 ∧
      |(passPoint c u).im| ≤ 1 / 40 := by
  obtain ⟨⟨hz, hz'⟩, -⟩ := sectionPoint_bounds hc
  have hsq := abs_squash_tilt hc
  set z := 5 / 4 - (sectionPoint c).im
  set η := squash (1 / 16) ((sectionPoint c).re / sliceWidth z)
  have hρ : discHeight z ∈ Icc (49 / 100 : ℝ) (51 / 100) := by
    rw [(discHeight_pieces z).2.1 ⟨hz, hz'⟩]
    exact ⟨by linarith, by linarith⟩
  have hn : ‖((η, u) : ℝ × ℝ)‖ = 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hu]
    exact max_eq_right (by linarith)
  have hu2 : u * u = 1 := by rw [← abs_mul_abs_self, hu, one_mul]
  have hr : ‖(⟨u, η⟩ : ℂ)‖ ^ 2 = 1 + η ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show u * u + η * η = _
    rw [hu2]; ring
  set N := ‖(⟨u, η⟩ : ℂ)‖
  have hη : η ^ 2 ≤ (3 / 64) ^ 2 := by
    rw [← sq_abs]; gcongr
  have hN : 1 ≤ N ∧ N ≤ 501 / 500 := by
    constructor <;> nlinarith [sq_nonneg η, norm_nonneg (⟨u, η⟩ : ℂ)]
  have hq : passPoint c u = (discHeight z * N⁻¹) • (⟨u, η⟩ : ℂ) := by
    rw [passPoint, round_of_norm_eq_one hn, smul_smul]
  have hNi : N⁻¹ ≤ 1 ∧ 500 / 501 ≤ N⁻¹ := by
    refine ⟨inv_le_one_of_one_le₀ hN.1, ?_⟩
    rw [le_inv_comm₀ (by norm_num) (by linarith)]
    linarith [hN.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [passPoint, norm_smul, norm_round, hn, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]
    linarith [hρ.2]
  all_goals rw [hq]; simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · rw [show u * (discHeight z * N⁻¹ * u) = u * u * (discHeight z * N⁻¹) by ring, hu2, one_mul]
    nlinarith [hρ.1, hNi.2]
  · rw [show u * (discHeight z * N⁻¹ * u) = u * u * (discHeight z * N⁻¹) by ring, hu2, one_mul]
    nlinarith [hρ.1, hρ.2, hNi.1]
  · have h0 : 0 ≤ discHeight z * N⁻¹ := mul_nonneg (by linarith [hρ.1]) (by linarith [hNi.2])
    rw [abs_mul, abs_of_nonneg h0]
    have : discHeight z * N⁻¹ ≤ 51 / 100 := by nlinarith [hρ.1, hρ.2, hNi.1]
    nlinarith [abs_nonneg η]

/-- In the slab the fibre of the twisted child comes from the turned pass. -/
theorem kinkBack_of_slab (n : ℤ) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : |(square (childTime n c t)).1| < 1) :
    kinkBack n c t = (toHandle (blockOf (square (childTime n c t)).1 (backPoint (spinDisc
      (n * slabRamp (square (childTime n c t)).1)
        (passPoint c (square (childTime n c t)).2))))).2 := by
  obtain ⟨⟨hz, hz'⟩, -⟩ := sectionPoint_bounds hc
  set b := childTime n c t
  have hP : childPoint true (c, b) ∈ upperSlab := by
    refine ⟨childPoint_mem true hc (norm_unitPoint _).le, ?_, ?_⟩ <;> rw [childPoint_true]
    exacts [hx, by linarith]
  have hback : cubeOf (childPoint true (c, b)) ∈ cubeBack :=
    (norm_toHandle_snd_eq_one_iff hP).1 ((norm_childCore_snd_eq_one_iff true (z := (c, b)) hc
      (norm_unitPoint _).le).2 (norm_unitPoint _))
  have hq : backDisc (cubeOf (childPoint true (c, b))) = passPoint c (square b).2 := by
    rw [backDisc, cubeHeight_cubeOf, childPoint_true]
    have hs : squeeze (5 / 4 - (sectionPoint c).im) = 1 / 16 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [cubeOf, hs]
    rfl
  rw [kinkBack_eq n c ht, twist_of_upperSlab n hP, spinCube,
    cone_of_eq_one (fun v : (ℝ × ℝ) × ℝ => ‖v‖) _ hback.1, spinBoundary, if_pos hback, hq,
    childPoint_true]

theorem square_childTime_side (n : ℤ) (c : ℂ) (hd : |kinkShift n c| ≤ 1 / 4) {t : ℝ}
    (ht : t ∈ Icc (3 / 16 : ℝ) (13 / 16)) :
    square (childTime n c t) = (sidePath (kinkShift n c) t, -1) := by
  rw [childTime, (kinkTime_pieces _ t).2.1 ht, ← round_side (abs_sidePath_le hd t), square_round]

/-! ### The fold -/

theorem angleOf_of_re_neg {b : ℂ} (h : b.re < 0) :
    angleOf b = ((1 / 2 + (-b).arg / (2 * π) : ℝ) : UnitAddCircle) :=
  angleOf_eq_arg_neg fun e => by simp [e] at h

theorem unitPoint_mul_unitPoint (s t : ℝ) : unitPoint s * unitPoint t = unitPoint (s + t) :=
  (unitPoint_add s t).symm

theorem unitPoint_abs {e : ℝ} (he : |e| ≤ 1 / 2) :
    (unitPoint |e|).re = (unitPoint e).re ∧ (unitPoint |e|).im = |(unitPoint e).im| := by
  have h0 : 0 ≤ Real.sin (2 * π * |e|) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg e])
  simp only [unitPoint_re, unitPoint_im]
  rcases abs_choice e with h | h <;> rw [h] at h0 ⊢
  · exact ⟨rfl, (abs_of_nonneg h0).symm⟩
  · rw [mul_neg, Real.sin_neg] at h0
    rw [mul_neg, Real.cos_neg, Real.sin_neg]
    exact ⟨rfl, (abs_of_nonpos (by linarith)).symm⟩

theorem spinDisc_pass (τ : ℝ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ spinDisc τ (passPoint c (-1)) = r • unitPoint (1 / 2 - slabTilt c + τ) ∧
      1 / 16 < r := by
  obtain ⟨hn, h1, -, -⟩ := passPoint_bounds hc (u := -1) (by norm_num)
  set q := passPoint c (-1) with hqdef
  have hcr := circleRadius_sq q
  have hl : 13 / 20 ≤ circleRadius q := by
    nlinarith [sq_nonneg q.im, circleRadius_nonneg q]
  obtain ⟨r, hr, he⟩ := exists_spinDisc_eq_smul τ hn (by linarith)
  have hη := abs_squash_tilt hc
  have hq : q = discHeight (5 / 4 - (sectionPoint c).im) • unitPoint (1 / 2 - slabTilt c) := by
    rw [hqdef, passPoint, round_side (by linarith)]
    rfl
  obtain ⟨⟨hz, hz'⟩, -⟩ := sectionPoint_bounds hc
  have hρ : 0 < discHeight (5 / 4 - (sectionPoint c).im) := by
    rw [(discHeight_pieces _).2.1 ⟨hz, hz'⟩]
    linarith
  refine ⟨r * discHeight (5 / 4 - (sectionPoint c).im), mul_pos hr hρ, ?_, ?_⟩
  · rw [he, hq, mul_smul_comm, unitPoint_mul_unitPoint, smul_smul, add_comm]
  · have h2 := circleRadius_sq (spinDisc τ q)
    rw [circleRadius_spinDisc τ hn] at h2
    have h3 : ‖spinDisc τ q‖ = r * discHeight (5 / 4 - (sectionPoint c).im) := by
      rw [he, norm_smul, norm_unitPoint_mul, hq, norm_smul, norm_unitPoint, mul_one,
        Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hρ.le]
    rw [← h3]
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨h4, h5⟩ := abs_le.1 ((Complex.abs_re_le_norm (spinDisc τ q)).trans hle)
    obtain ⟨h6, h7⟩ := abs_le.1 ((Complex.abs_im_le_norm (spinDisc τ q)).trans hle)
    nlinarith [circleRadius_le_one hn]

/-- In the two end windows the child stays at the window. -/
theorem exists_angle_end {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 16) ∪ Icc (15 / 16) 1) :
    ∃ θ ∈ Icc (-(1 / 8) : ℝ) (1 / 8), angleOf (kinkBack n c t) = (θ : UnitAddCircle) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht.elim (fun h => ⟨h.1, by linarith [h.2]⟩)
    fun h => ⟨by linarith [h.1], h.2⟩
  suffices h : 0 < (kinkBack n c t).re ∧ |(kinkBack n c t).im| ≤ (kinkBack n c t).re by
    refine ⟨(kinkBack n c t).arg / (2 * π), ?_, angleOf_eq_arg fun e => by
      rw [e] at h; simp at h⟩
    exact abs_le.1 (abs_div_two_pi_le (abs_arg_le h.1 h.2))
  set s := kinkTime (kinkShift n c) t with hs
  have hq : |(unitPoint s).im| ≤ (unitPoint s).re := by
    rcases ht with h | h
    · refine (unitPoint_quarters s).2.2.1 ?_
      rw [hs, (kinkTime_pieces _ t).1 (by linarith [h.2])]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [← unitPoint_add_int s (-1)]
      refine (unitPoint_quarters _).2.2.1 ?_
      rw [hs, (kinkTime_pieces _ t).2.2 (by linarith [h.1])]
      push_cast
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set b := childTime n c t
  have hsn : |(square b).2| = 1 :=
    square_of_abs_im_le (norm_unitPoint s) (hq.trans (le_abs_self _))
  by_cases hx : |(square b).1| < 1
  · have hu : (square b).2 = 1 := by
      obtain ⟨k, hk, he⟩ := exists_square_eq_smul b
      have hp : 0 ≤ (square b).2 := by
        rw [he]
        exact mul_nonneg hk ((abs_nonneg _).trans hq)
      rwa [abs_of_nonneg hp] at hsn
    rw [kinkBack_of_slab n hc ht' hx]
    obtain ⟨hn, h1, h2, h3⟩ := passPoint_bounds hc hsn
    rw [hu] at h1 h2 h3 hn ⊢
    rw [one_mul] at h1 h2
    set q := passPoint c 1
    have hl : circleRadius q ≤ 1 / 10 := by
      have := circleRadius_sq q
      nlinarith [abs_le.1 h3, circleRadius_nonneg q]
    obtain ⟨h4, h5⟩ := spinDisc_near ((n : ℝ) * slabRamp (square b).1) hn hl
    set q' := spinDisc ((n : ℝ) * slabRamp (square b).1) q with hq'
    have hq2 : ‖q'‖ ≤ 1 := spinDisc_mem _ hn
    have hq3 : 1 / 16 < ‖q'‖ := lt_of_lt_of_le (by linarith) (Complex.re_le_norm q')
    have := (fibre_blockOf hx hq2 hq3).2 1 (Or.inl rfl) (by linarith)
    simpa using this
  · rw [kinkBack_of_outside n c ht' (by linarith [not_lt.1 hx])]
    have := backFibre_window true hc (t := s) (Or.inl (rfl : (1 : ℝ) = 1)) (by simpa using hq)
    simpa [turn] using this

/-- Along the removed curve the child runs at uniform speed. -/
theorem angle_straight {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (1 / 16 : ℝ) (3 / 16) ∪ Icc (13 / 16) (15 / 16)) :
    angleOf (kinkBack n c t) = (tent 0 1 t : UnitAddCircle) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht.elim (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have habs : |(square (childTime n c t)).1| = 1 := by
    refine square_of_abs_re_le (norm_unitPoint _) ?_
    rcases ht with h | h
    · rw [childTime, (kinkTime_pieces _ t).1 (by linarith [h.2])]
      exact ((unitPoint_quarters _).1 ⟨by linarith [h.1], by linarith [h.2]⟩).trans (le_abs_self _)
    · rw [childTime, (kinkTime_pieces _ t).2.2 (by linarith [h.1])]
      exact ((unitPoint_quarters _).2.1 ⟨by linarith [h.1], by linarith [h.2]⟩).trans (neg_le_abs _)
  rw [kinkBack_of_outside n c ht' (by rw [habs]; norm_num)]
  rcases ht with h | h
  · rw [(kinkTime_pieces _ t).1 (by linarith [h.2]),
      (backFibre_middle true hc).1 ⟨by linarith [h.1], by linarith [h.2]⟩, angleOf_unitPoint,
      tent_of_le (by linarith [h.2])]
    simp [halfStart]
  · rw [(kinkTime_pieces _ t).2.2 (by linarith [h.1]),
      (backFibre_middle true hc).2 ⟨by linarith [h.1], by linarith [h.2]⟩, angleOf_unitPoint,
      tent_of_ge (by linarith [h.1])]
    simp only [halfStart]
    ring_nf

/-- Next to the detour the child stays within the middle window. -/
theorem exists_angle_middle (hn : n = 1 ∨ n = -1) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (3 / 16 : ℝ) (5 / 16) ∪ Icc (11 / 16) (13 / 16)) :
    ∃ θ ∈ Icc (5 / 16 : ℝ) (11 / 16), angleOf (kinkBack n c t) = (θ : UnitAddCircle) := by
  have hwin : ∀ b : ℂ, 0 < -1 * b.re → |b.im| ≤ -1 * b.re →
      ∃ θ ∈ Icc (5 / 16 : ℝ) (11 / 16), angleOf b = (θ : UnitAddCircle) := fun b h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_le.1 (abs_div_two_pi_le (abs_arg_le (b := -b) (by simpa using h1)
      (by simpa using h2)))
    exact ⟨_, ⟨by linarith, by linarith⟩, angleOf_of_re_neg (by linarith)⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht.elim (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have htm : t ∈ Icc (3 / 16 : ℝ) (13 / 16) := ht.elim (fun h => ⟨h.1, by linarith [h.2]⟩)
    fun h => ⟨by linarith [h.1], h.2⟩
  have hs := abs_slabTilt_le hc
  set d := kinkShift n c with hd
  have hd64 : |d| ≤ 1 / 64 := abs_kinkShift_le hn hc
  have hsq := square_childTime_side n c (by linarith) htm
  set x := sidePath d t with hx0
  have hQ : |(unitPoint (kinkTime d t)).im| ≤ -1 * (unitPoint (kinkTime d t)).re := by
    rw [(kinkTime_pieces d t).2.1 htm, neg_one_mul]
    refine (unitPoint_quarters _).2.2.2 ?_
    have hA : |Real.arctan x| ≤ π / 4 := by
      rw [← Real.arctan_one, abs_le, ← Real.arctan_neg]
      obtain ⟨h1, h2⟩ := abs_le.1 (abs_sidePath_le (d := d) (by linarith) t)
      exact ⟨Real.arctan_mono h1, Real.arctan_mono h2⟩
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_div_two_pi_le hA)
    exact ⟨by linarith, by linarith⟩
  by_cases hx : |x| < 1
  · rw [kinkBack_of_slab n hc ht' (by rwa [hsq]), hsq]
    obtain ⟨hd1, hd2⟩ := abs_le.1 hd64
    obtain ⟨m, hm, hmr⟩ : ∃ m : ℤ, (m = 0 ∨ m = n) ∧
        |(n : ℝ) * slabRamp x - m| ≤ 1 / 8 + 1 / 64 := by
      have hn1 : |(n : ℝ)| = 1 := by rcases hn with rfl | rfl <;> simp
      rcases ht with h | h
      · refine ⟨0, Or.inl rfl, ?_⟩
        have hxx : 3 / 8 + d ≤ x := by
          rw [hx0, (sidePath_pieces d t).2.1 h]
          nlinarith [h.1, h.2]
        rw [Int.cast_zero, sub_zero, abs_mul, hn1, one_mul, slabRamp,
          abs_of_nonneg (le_max_left _ _)]
        exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      · refine ⟨n, Or.inr rfl, ?_⟩
        have hxx : x ≤ -(3 / 8) + d := by
          rw [hx0, (sidePath_pieces d t).2.2.2.1 h]
          nlinarith [h.1, h.2]
        have h1 : slabRamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have h2 : 7 / 8 - 1 / 64 ≤ slabRamp x :=
          le_max_of_le_right (le_min (by norm_num) (by linarith))
        rw [show (n : ℝ) * slabRamp x - n = n * (slabRamp x - 1) by ring, abs_mul, hn1, one_mul,
          abs_of_nonpos (by linarith)]
        linarith
    obtain ⟨r, hr, he, hr'⟩ := spinDisc_pass ((n : ℝ) * slabRamp x) hc
    set e := -slabTilt c + ((n : ℝ) * slabRamp x - m) with hedef
    have he' : |e| ≤ 3 / 16 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith
    rw [show (1 / 2 - slabTilt c + n * slabRamp x) = e + 1 / 2 + (m : ℝ) by rw [hedef]; ring,
      unitPoint_add_int, unitPoint_add_half] at he
    set q := spinDisc ((n : ℝ) * slabRamp x) (passPoint c (-1)) with hqdef
    have hq1 : ‖q‖ ≤ 1 := spinDisc_mem ((n : ℝ) * slabRamp x)
      (passPoint_bounds hc (u := -1) (by norm_num)).1
    have hqn : ‖q‖ = r := by
      rw [he, norm_smul, norm_neg, norm_unitPoint, mul_one, Real.norm_of_nonneg hr.le]
    obtain ⟨ha, hb⟩ := fibre_blockOf hx hq1 (hr'.trans_eq hqn.symm)
    by_cases hcase : |q.im| ≤ -1 * q.re
    · obtain ⟨h1, h2⟩ := hb (-1) (Or.inr rfl) hcase
      exact hwin _ h1 h2
    · have hpos : 0 ≤ (unitPoint e).re := by
        rw [unitPoint_re]
        exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_le.1 he', Real.pi_pos],
          by nlinarith [abs_le.1 he', Real.pi_pos]⟩
      have hre : |q.re| ≤ |q.im| := by
        rw [not_le, neg_one_mul] at hcase
        rw [abs_of_nonpos (by rw [he, Complex.smul_re, Complex.neg_re, smul_eq_mul]; nlinarith)]
        exact hcase.le
      refine ⟨1 / 2 + |e|, ⟨by linarith [abs_nonneg e], by linarith⟩, ?_⟩
      obtain ⟨hc1, hc2⟩ := unitPoint_abs (e := e) (by linarith)
      have hv : (⟨q.re, -|q.im|⟩ : ℂ) = r • unitPoint (1 / 2 + |e|) := by
        rw [add_comm (1 / 2 : ℝ), unitPoint_add_half]
        apply Complex.ext <;> simp [he, hc1, hc2, abs_mul, abs_of_pos hr]
      rw [ha hre, hqn, hv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, angleOf_unitPoint]
  · rw [kinkBack_of_outside n c ht' (by rw [hsq]; show 1 / 2 < |x|; linarith [not_lt.1 hx])]
    obtain ⟨h1, h2⟩ := backFibre_window true hc (t := kinkTime d t) (Or.inr (rfl : (-1 : ℝ) = -1))
      hQ
    exact hwin _ (by simpa [turn] using h1) (by simpa [turn] using h2)

/-- The detour goes round at uniform speed, in the upper window at its far end. -/
theorem angle_detour (hn : n = 1 ∨ n = -1) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (5 / 16 : ℝ) (11 / 16)) :
    (|2 * t - 1| ∈ Icc (1 / 8 : ℝ) (3 / 8) →
      angleOf (kinkBack n c t) = (tent 0 1 t : UnitAddCircle)) ∧
    (|2 * t - 1| ≤ 1 / 8 →
      ∃ θ ∈ Icc (7 / 8 : ℝ) (9 / 8), angleOf (kinkBack n c t) = (θ : UnitAddCircle)) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set d := kinkShift n c with hd
  have hd64 : |d| ≤ 1 / 64 := abs_kinkShift_le hn hc
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd64
  have hsq : square (childTime n c t) = (1 - 2 * t + d, -1) := by
    rw [square_childTime_side n c (by linarith) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (sidePath_pieces d t).2.2.1 ht]
  have hx : |1 - 2 * t + d| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [kinkBack_of_slab n hc ht' (by rw [hsq]; linarith), hsq]
  obtain ⟨r, hr, he, hr'⟩ := spinDisc_pass ((n : ℝ) * slabRamp (1 - 2 * t + d)) hc
  have hτ : slabRamp (1 - 2 * t + d) = 2 * t - 1 / 2 - d := by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [slabRamp, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 1 / 2 - slabTilt c + n * slabRamp (1 - 2 * t + d) =
      n * (2 * t - 1) + m := by
    rw [hτ, hd, kinkShift]
    rcases hn with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
  rw [hm, unitPoint_add_int] at he
  set e := (n : ℝ) * (2 * t - 1)
  have hee : |e| = |2 * t - 1| := by
    rcases hn with rfl | rfl <;> simp [e, abs_sub_comm]
  set q := spinDisc ((n : ℝ) * slabRamp (1 - 2 * t + d)) (passPoint c (-1)) with hqdef
  have hq1 : ‖q‖ ≤ 1 := spinDisc_mem ((n : ℝ) * slabRamp (1 - 2 * t + d))
    (passPoint_bounds hc (u := -1) (by norm_num)).1
  have hqn : ‖q‖ = r := by
    rw [he, norm_smul, norm_unitPoint, mul_one, Real.norm_of_nonneg hr.le]
  obtain ⟨ha, hb⟩ := fibre_blockOf (by linarith : |1 - 2 * t + d| < 1) hq1 (hr'.trans_eq hqn.symm)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hQ : |(unitPoint e).re| ≤ |(unitPoint e).im| := by
      rcases le_total 0 e with h0 | h0
      · rw [← hee, abs_of_nonneg h0] at h
        exact ((unitPoint_quarters e).1 h).trans (le_abs_self _)
      · rw [← hee, abs_of_nonpos h0] at h
        rw [← unitPoint_add_int e 1]
        exact ((unitPoint_quarters _).2.1 ⟨by push_cast; linarith [h.2],
          by push_cast; linarith [h.1]⟩).trans (neg_le_abs _)
    rw [ha (by
      rw [he, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)), hqn]
    have hv : (⟨q.re, -|q.im|⟩ : ℂ) = r • unitPoint (tent 0 1 t) := by
      obtain ⟨hc1, hc2⟩ := unitPoint_abs (e := e) (by rw [hee]; linarith [h.2])
      rw [show tent 0 1 t = -|e| + (1 : ℤ) by rw [tent, hee]; push_cast; ring, unitPoint_add_int]
      simp only [unitPoint_re] at hc1
      simp only [unitPoint_im] at hc2
      apply Complex.ext <;>
        simp [he, unitPoint_re, unitPoint_im, ← hc1, ← hc2, abs_mul, abs_of_pos hr]
    rw [hv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, angleOf_unitPoint]
  · have hQ : |(unitPoint e).im| ≤ (unitPoint e).re :=
      (unitPoint_quarters e).2.2.1 (abs_le.1 (hee.trans_le h))
    obtain ⟨h1, h2⟩ := hb 1 (Or.inl rfl) (by
      rw [he, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_pos hr, one_mul]
      exact mul_le_mul_of_nonneg_left hQ hr.le)
    rw [one_mul] at h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 (abs_div_two_pi_le (abs_arg_le h1 h2))
    set b := (toHandle (blockOf (1 - 2 * t + d) (backPoint q))).2
    refine ⟨1 + b.arg / (2 * π), ⟨by linarith, by linarith⟩, ?_⟩
    rw [angleOf_eq_arg fun e => by rw [e] at h1; simp at h1, AddCircle.coe_add,
      AddCircle.coe_period, zero_add]

/-- The angle of the twisted child, lifted so as to follow the fold. -/
theorem exists_kinkAngle (hn : n = 1 ∨ n = -1) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ θ : ℝ, angleOf (kinkBack n c t) = (θ : UnitAddCircle) ∧
      θ ∈ Icc (-(3 / 16)) (1 + 3 / 16) ∧ ∀ q ∈ Icc (3 / 16 : ℝ) (1 - 3 / 16),
        q ∉ Ioo (1 / 2 - 3 / 16 : ℝ) (1 / 2 + 3 / 16) →
          (tent 0 1 t ≤ q → θ ≤ q) ∧ (q ≤ tent 0 1 t → q ≤ θ) := by
  have hT : tent 0 1 t = 1 - |2 * t - 1| := by rw [tent]; ring
  have hT1 : tent 0 1 t ∈ Icc (0 : ℝ) 1 := by
    rw [hT]
    have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * t - 1)]⟩
  have exact_case : angleOf (kinkBack n c t) = (tent 0 1 t : UnitAddCircle) →
      ∃ θ : ℝ, angleOf (kinkBack n c t) = (θ : UnitAddCircle) ∧
      θ ∈ Icc (-(3 / 16)) (1 + 3 / 16) ∧ ∀ q ∈ Icc (3 / 16 : ℝ) (1 - 3 / 16),
        q ∉ Ioo (1 / 2 - 3 / 16 : ℝ) (1 / 2 + 3 / 16) →
          (tent 0 1 t ≤ q → θ ≤ q) ∧ (q ≤ tent 0 1 t → q ≤ θ) := fun h =>
    ⟨_, h, ⟨by linarith [hT1.1], by linarith [hT1.2]⟩, fun _ _ _ => ⟨id, id⟩⟩
  rcases le_total |2 * t - 1| (7 / 8) with h7 | h7
  rotate_left
  · obtain ⟨θ, hθ, he⟩ := exists_angle_end (n := n) hc (t := t) (by
      rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨ht.1, by rw [abs_of_nonpos (by linarith)] at h7; linarith⟩
      · exact Or.inr ⟨by rw [abs_of_nonneg (by linarith)] at h7; linarith, ht.2⟩)
    refine ⟨θ, he, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, fun q hq _ => ⟨fun _ => ?_, fun h => ?_⟩⟩
    · linarith [hθ.2, hq.1]
    · linarith [hq.1]
  rcases le_total |2 * t - 1| (5 / 8) with h5 | h5
  rotate_left
  · refine exact_case (angle_straight hc ?_)
    rcases le_total t (1 / 2) with h | h
    · rw [abs_of_nonpos (by linarith)] at h5 h7
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith)] at h5 h7
      exact Or.inr ⟨by linarith, by linarith⟩
  rcases le_total |2 * t - 1| (3 / 8) with h3 | h3
  rotate_left
  · obtain ⟨θ, hθ, he⟩ := exists_angle_middle hn hc (t := t) (by
      rcases le_total t (1 / 2) with h | h
      · rw [abs_of_nonpos (by linarith)] at h5 h3
        exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith)] at h5 h3
        exact Or.inr ⟨by linarith, by linarith⟩)
    refine ⟨θ, he, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, fun q hq hqn => ?_⟩
    simp only [mem_Ioo, not_and, not_lt] at hqn
    rcases le_or_gt q (1 / 2 - 3 / 16) with h | h
    · exact ⟨fun h' => by linarith, fun _ => by linarith [hθ.1]⟩
    · exact ⟨fun _ => by linarith [hqn h, hθ.2], fun h' => by linarith [hqn h]⟩
  have htD : t ∈ Icc (5 / 16 : ℝ) (11 / 16) := by
    obtain ⟨h1, h2⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hex, hwin⟩ := angle_detour hn hc htD
  rcases le_total |2 * t - 1| (1 / 8) with h1 | h1
  · obtain ⟨θ, hθ, he⟩ := hwin h1
    refine ⟨θ, he, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, fun q hq _ => ⟨fun h => ?_, fun _ => ?_⟩⟩
    · linarith [hq.2]
    · linarith [hθ.1, hq.2]
  · exact exact_case (hex ⟨h1, h3⟩)

/-- The back of the twisted child, as a map of the solid torus. -/
def kinkPattern (n : ℤ) : C(SolidTorus ℂ, SolidTorus ℂ) where
  toFun p := (intoDisc (kinkCore n ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ))).1,
    angleOf (kinkCore n ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ))).2)
  continuous_toFun := by
    have hL : Continuous fun p : SolidTorus ℂ => ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd))
    have hm : ∀ p : SolidTorus ℂ, ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)) ∈
        closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun p =>
      ⟨p.1.2, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
    have h := (continuousOn_kinkCore n).comp_continuous hL hm
    refine (?_ : Continuous fun p : SolidTorus ℂ =>
      intoDisc (kinkCore n ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ))).1).prodMk
      (continuousOn_angleOf.comp_continuous h.snd fun p => norm_ne_zero_iff.1 ?_)
    · have hle : ∀ p : SolidTorus ℂ,
          ‖(kinkCore n ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ))).1‖ ≤ 1 := fun p =>
        (_root_.norm_fst_le _).trans (mem_closedBall_zero_iff.1 (mapsTo_kinkCore n (hm p)))
      refine (Continuous.subtype_mk h.fst fun p => mem_closedBall_zero_iff.2 (hle p)).congr
        fun p => Subtype.ext ?_
      show _ = (intoDisc _ : ℂ)
      rw [intoDisc, dif_pos (hle p)]
      rfl
    · rw [(norm_kinkCore_snd_eq_one_iff n (norm_fst_le p) (Circle.norm_coe _).le).2
        (Circle.norm_coe _)]
      norm_num

/-- **The back of the twisted child may be used in a Whitehead stage.** -/
theorem allows_kinkPattern (hn : n = 1 ∨ n = -1) :
    StageKind.whitehead.Allows (kinkPattern n) := by
  refine ⟨3 / 16, by norm_num, by norm_num, ?_⟩
  classical
  let Θ : closedBall (0 : ℂ) 1 → ℝ → ℝ := fun x t =>
    if h : t ∈ Icc (0 : ℝ) 1 then
      (exists_kinkAngle hn (mem_closedBall_zero_iff.1 x.2) h).choose else 0
  refine ⟨Θ, fun x t ht => ?_⟩
  simp only [Θ, dif_pos ht]
  exact (exists_kinkAngle hn (mem_closedBall_zero_iff.1 x.2) ht).choose_spec

end

end StageHandle

end DiscEmbedding
