/-
Two caps that face each other are two parallel planes, and the neck is a tube between them.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlaneImplant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet

/-!
# The caps of a neck as two parallel planes

In an explicit window around the axis of a neck the two caps into which the neck is cut are two
parallel planes.  The round tube between these planes gives the neck back, up to isotopy.

## Main definitions

* `RefinedNotions.EmbeddedLocal.capsWindow`: the window.

## Main results

* `RefinedNotions.EmbeddedLocal.capsWindow_mem_caps_iff`: the caps are the planes at the real parts `1`
  and `2`.
* `RefinedNotions.EmbeddedLocal.isotopicIn_neck`: the neck is the tube between them.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The coordinates across the axis of the numbers that are real. -/
def across (q : ℂ × ℝ) : ℂ := ⟨q.1.im, q.2⟩

theorem sq_norm_across (q : ℂ × ℝ) : ‖across q‖ ^ 2 = q.1.im ^ 2 + q.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, across]
  ring

theorem contDiff_across : ContDiff ℝ ∞ across := by
  have h : across = fun q : ℂ × ℝ => (q.1.im : ℂ) + q.2 * Complex.I := funext fun q => by
    apply Complex.ext <;> simp [across]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

/-- The window in which the two caps of a neck are two parallel planes. -/
def capsWindow (q : ℂ × ℝ) : ℂ × ℝ :=
  ((√(1 + ‖across q‖ ^ 2))⁻¹ • across q,
    (2 * q.1.re - 3) * √(2 - (1 + ‖across q‖ ^ 2)⁻¹) / 4)

theorem sq_norm_capsWindow (q : ℂ × ℝ) :
    ‖(capsWindow q).1‖ ^ 2 = 1 - (1 + ‖across q‖ ^ 2)⁻¹ := by
  have h : 0 < 1 + ‖across q‖ ^ 2 := by positivity
  rw [capsWindow, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h.le]
  field_simp
  ring

/-- The window carries the axis of the real numbers to the axis of the neck. -/
theorem capsWindow_ofReal (x : ℝ) : capsWindow ((x : ℂ), (0 : ℝ)) = (0, (2 * x - 3) / 4) := by
  have h : across ((x : ℂ), (0 : ℝ)) = 0 := by simp [across, Complex.ext_iff]
  rw [capsWindow, h]
  norm_num

theorem norm_capsWindow_lt (q : ℂ × ℝ) : ‖(capsWindow q).1‖ < 1 := by
  have h : 0 < (1 + ‖across q‖ ^ 2)⁻¹ := by positivity
  have := sq_norm_capsWindow q
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)

theorem sq_capsWindow (q : ℂ × ℝ) : 16 * (capsWindow q).2 ^ 2 =
    (2 * q.1.re - 3) ^ 2 * (1 + ‖(capsWindow q).1‖ ^ 2) := by
  have h1 : (1 + ‖across q‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (across q)])
  rw [sq_norm_capsWindow, capsWindow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- The inverse of the window of the caps. -/
def capsChart (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨(3 + 4 * p.2 / √(1 + ‖p.1‖ ^ 2)) / 2, p.1.re / √(1 - ‖p.1‖ ^ 2)⟩, p.1.im / √(1 - ‖p.1‖ ^ 2))

theorem capsChart_capsWindow (q : ℂ × ℝ) : capsChart (capsWindow q) = q := by
  have h0 : 0 < 1 + ‖across q‖ ^ 2 := by positivity
  have h1 : 1 - ‖(capsWindow q).1‖ ^ 2 = (1 + ‖across q‖ ^ 2)⁻¹ := by
    rw [sq_norm_capsWindow]
    ring
  have h2 : 1 + ‖(capsWindow q).1‖ ^ 2 = 2 - (1 + ‖across q‖ ^ 2)⁻¹ := by
    rw [sq_norm_capsWindow]
    ring
  have h3 : 0 < 2 - (1 + ‖across q‖ ^ 2)⁻¹ := by
    rw [← h2]
    positivity
  have h4 := Real.sqrt_pos.2 h0
  have h5 := Real.sqrt_pos.2 h3
  rw [capsChart, h1, h2, Real.sqrt_inv]
  simp only [capsWindow, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  generalize √(2 - (1 + ‖across q‖ ^ 2)⁻¹) = r at *
  generalize √(1 + ‖across q‖ ^ 2) = s at *
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · show (3 + 4 * ((2 * q.1.re - 3) * r / 4) / r) / 2 = q.1.re
    field_simp
    ring
  · show s⁻¹ * q.1.im / s⁻¹ = q.1.im
    field_simp
  · show s⁻¹ * q.2 / s⁻¹ = q.2
    field_simp

theorem capsWindow_capsChart {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) : capsWindow (capsChart p) = p := by
  have h0 : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
  have h1 : across (capsChart p) = (√(1 - ‖p.1‖ ^ 2))⁻¹ • p.1 := by
    refine Complex.ext ?_ ?_
    · rw [Complex.smul_re, smul_eq_mul, ← div_eq_inv_mul]
      rfl
    · rw [Complex.smul_im, smul_eq_mul, ← div_eq_inv_mul]
      rfl
  have h2 : 1 + ‖across (capsChart p)‖ ^ 2 = (1 - ‖p.1‖ ^ 2)⁻¹ := by
    rw [h1, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h0.le]
    field_simp
    ring
  have h3 : 0 < 1 + ‖p.1‖ ^ 2 := by positivity
  have h4 := (Real.sqrt_pos.2 h0).ne'
  have h5 := (Real.sqrt_pos.2 h3).ne'
  rw [capsWindow, h2, h1, inv_inv, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ h4, one_smul]
  refine Prod.ext rfl ?_
  simp only [capsChart]
  rw [show 2 - (1 - ‖p.1‖ ^ 2) = 1 + ‖p.1‖ ^ 2 by ring]
  field_simp
  ring

theorem range_capsWindow : range capsWindow = {p | ‖p.1‖ < 1} :=
  Subset.antisymm (range_subset_iff.2 norm_capsWindow_lt)
    fun _ hp => ⟨_, capsWindow_capsChart hp⟩

theorem isWindow_capsWindow : IsWindow univ capsWindow := by
  have hn : ContDiff ℝ ∞ fun q => 1 + ‖across q‖ ^ 2 :=
    contDiff_const.add (contDiff_across.norm_sq ℝ)
  have hn0 : ∀ q, 1 + ‖across q‖ ^ 2 ≠ 0 := fun q => by positivity
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hw : ContDiff ℝ ∞ capsWindow := by
    refine (((hn.sqrt hn0).inv fun q => (Real.sqrt_pos.2 (by positivity)).ne').smul
      contDiff_across).prodMk ((((contDiff_const.mul hre).sub contDiff_const).mul
        ((contDiff_const.sub (hn.inv hn0)).sqrt fun q => ?_)).div_const _)
    have h1 : (1 + ‖across q‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (across q)])
    show 2 - (1 + ‖across q‖ ^ 2)⁻¹ ≠ 0
    linarith
  have hc : ∀ q, DifferentiableAt ℝ capsChart (capsWindow q) := fun q => by
    have h1 : 0 < 1 - ‖(capsWindow q).1‖ ^ 2 := by
      nlinarith [norm_nonneg (capsWindow q).1, norm_capsWindow_lt q]
    have h2 : 0 < 1 + ‖(capsWindow q).1‖ ^ 2 := by positivity
    have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖ ^ 2) (capsWindow q) :=
      (contDiff_fst.norm_sq ℝ).contDiffAt
    have h4 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => √(1 - ‖p.1‖ ^ 2)) (capsWindow q) :=
      (contDiffAt_const.sub h3).sqrt h1.ne'
    have h5 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => √(1 + ‖p.1‖ ^ 2)) (capsWindow q) :=
      (contDiffAt_const.add h3).sqrt h2.ne'
    have h6 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.re) (capsWindow q) :=
      (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
    have h7 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.im) (capsWindow q) :=
      (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt
    have h8 : capsChart = fun p : ℂ × ℝ =>
        ((((3 + 4 * p.2 / √(1 + ‖p.1‖ ^ 2)) / 2 : ℝ) : ℂ) +
          ((p.1.re / √(1 - ‖p.1‖ ^ 2) : ℝ) : ℂ) * Complex.I, p.1.im / √(1 - ‖p.1‖ ^ 2)) :=
      funext fun p => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [capsChart]
    rw [h8]
    refine ContDiffAt.differentiableAt (n := ∞) (.prodMk (.add ?_ (.mul ?_ contDiffAt_const)) ?_)
      (by simp)
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_const.add
        ((contDiffAt_const.mul contDiffAt_snd).div h5 (Real.sqrt_pos.2 h2).ne')).div_const _)
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h6.div h4 (Real.sqrt_pos.2 h1).ne')
    · exact h7.div h4 (Real.sqrt_pos.2 h1).ne'
  refine ⟨hw, LeftInverse.injective capsChart_capsWindow, fun q => ?_, subset_univ _⟩
  have h1 := ((hc q).hasFDerivAt.comp q (hw.differentiable (by simp) q).hasFDerivAt).fderiv
  rw [show capsChart ∘ capsWindow = id from funext capsChart_capsWindow, fderiv_id] at h1
  have h2 : Injective (fderiv ℝ capsWindow q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) := LeftInverse.injective
    (g := fderiv ℝ capsChart (capsWindow q)) fun v => (DFunLike.congr_fun h1 v).symm
  exact ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩

theorem neg_one_le_capProfile (t : ℝ) : -1 ≤ capProfile t := by
  rcases le_total (1 / 8) (t ^ 2) with h | h
  · linarith [one_le_capProfile_of_eighth_le h]
  · rw [capProfile_of_le (by linarith)]
    nlinarith [sq_nonneg t]

/-- In their window the caps are two parallel planes, in a form that leaves room for a tube. -/
theorem capsWindow_zero_iff {q : ℂ × ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖(capsWindow q).1‖ ^ 2 - capProfile (capsWindow q).2 -
      4 * (1 + ‖(capsWindow q).1‖ ^ 2) * c = 0 ↔ (q.1.re - 1) * (q.1.re - 2) + c = 0 := by
  have h1 := sq_capsWindow q
  have h2 : ‖(capsWindow q).1‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (capsWindow q).1, norm_capsWindow_lt q]
  have h3 : 0 ≤ ‖(capsWindow q).1‖ ^ 2 := by positivity
  generalize ‖(capsWindow q).1‖ ^ 2 = ρ at *
  generalize (capsWindow q).2 = t at *
  rcases le_or_gt (t ^ 2) (9 / 64) with h | h
  · rw [capProfile_of_le h]
    have h4 : ρ - (16 * t ^ 2 - 1) - 4 * (1 + ρ) * c =
        -4 * (1 + ρ) * ((q.1.re - 1) * (q.1.re - 2) + c) := by
      rw [h1]
      ring
    rw [h4, mul_eq_zero, or_iff_right]
    have : 0 < 1 + ρ := by linarith
    exact (mul_neg_of_neg_of_pos (by norm_num) this).ne
  · have h4 := one_le_capProfile_of_eighth_le (t := t) (by linarith)
    have h5 : 0 ≤ 4 * (1 + ρ) * c := by positivity
    have h6 : 0 < (q.1.re - 1) * (q.1.re - 2) := by nlinarith
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- In their window the caps are the planes at the real parts `1` and `2`. -/
theorem capsWindow_mem_caps_iff {q : ℂ × ℝ} :
    capsWindow q ∈ caps ↔ q.1.re = 1 ∨ q.1.re = 2 := by
  have := capsWindow_zero_iff (q := q) le_rfl
  rw [mul_zero, sub_zero, add_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at this
  exact this

/-- **The neck is a tube between two planes.**  The tube is round, and is thinnest where the profile
`c` takes the value `1 / 4`. -/
theorem isotopicIn_neck {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x, 0 ≤ c x) (hca : Antitone c)
    {R : ℝ} (hcR : ∀ x, R ≤ x → c x = 0) (hc1 : 1 / 4 < c 0)
    (hcd : ∀ x, c x = 1 / 4 → deriv c x ≠ 0) :
    IsotopicIn univ neck (implant capsWindow caps
      {q | (q.1.re - 1) * (q.1.re - 2) + c (q.1.im ^ 2 + q.2 ^ 2) = 0}) := by
  -- the profile as a function of the squared distance from the axis
  let C : ℝ → ℝ := fun ρ => if ρ < 1 then c (ρ / (1 - ρ)) else 0
  have hC0 : ∀ ρ, 0 ≤ C ρ := fun ρ => by
    simp only [C]
    split_ifs
    exacts [hc0 _, le_rfl]
  have hC1 : ∀ ρ, ρ < 1 → C =ᶠ[𝓝 ρ] fun ρ => c (ρ / (1 - ρ)) := fun ρ hρ => by
    filter_upwards [Iio_mem_nhds hρ] with x hx using if_pos hx
  have hC2 : ∀ ρ, 1 ≤ ρ → C =ᶠ[𝓝 ρ] fun _ => 0 := fun ρ hρ => by
    have h1 : 0 < |R| + 1 := by positivity
    have h2 : |R| / (|R| + 1) < 1 := (div_lt_one h1).2 (by linarith)
    filter_upwards [Ioi_mem_nhds (h2.trans_le hρ)] with x hx
    simp only [C]
    split_ifs with h
    · refine hcR _ ((le_abs_self R).trans ?_)
      rw [le_div_iff₀ (by linarith)]
      rw [mem_Ioi, div_lt_iff₀ h1] at hx
      linarith
    · rfl
  have hC : ContDiff ℝ ∞ C := contDiff_iff_contDiffAt.2 fun ρ => by
    rcases lt_or_ge ρ 1 with h | h
    · exact ((hc.contDiffAt.comp ρ (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
        (by simpa [sub_eq_zero] using h.ne'))).congr_of_eventuallyEq (hC1 ρ h))
    · exact contDiffAt_const.congr_of_eventuallyEq (hC2 ρ h)
  have hCd : ∀ ρ, deriv C ρ ≤ 0 ∧ (C ρ = 1 / 4 → deriv C ρ < 0) := fun ρ => by
    rcases lt_or_ge ρ 1 with h | h
    · have h1 : 1 - ρ ≠ 0 := by linarith
      have h2 : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - ρ) ^ 2) ρ := by
        refine ((hasDerivAt_id ρ).div ((hasDerivAt_id ρ).const_sub 1) h1).congr_deriv ?_
        simp
      have h3 : deriv C ρ = deriv c (ρ / (1 - ρ)) * (1 / (1 - ρ) ^ 2) := by
        rw [(hC1 ρ h).deriv_eq]
        exact ((hc.differentiable (by simp) _).hasDerivAt.comp ρ h2).deriv
      have h4 : 0 < 1 / (1 - ρ) ^ 2 := by positivity
      have h5 : deriv c (ρ / (1 - ρ)) ≤ 0 := hca.deriv_nonpos
      rw [h3]
      refine ⟨mul_nonpos_of_nonpos_of_nonneg h5 h4.le, fun h6 => ?_⟩
      rw [(hC1 ρ h).self_of_nhds] at h6
      exact mul_neg_of_neg_of_pos (h5.lt_of_ne (hcd _ h6)) h4
    · rw [(hC2 ρ h).deriv_eq, (hC2 ρ h).self_of_nhds]
      norm_num
  have hC3 : ∀ ρ, 1 ≤ ρ → C ρ = 0 := fun ρ h => (hC2 ρ h).self_of_nhds
  have hC4 : C 0 = c 0 := by simp [C]
  -- the family
  let G : ℝ → ℂ × ℝ → ℝ := fun s q => ‖q.1‖ ^ 2 - 1 - s * (capProfile q.2 - 1) -
    s * (4 * (1 + ‖q.1‖ ^ 2) * C (‖q.1‖ ^ 2))
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => G p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => ‖p.2.1‖ ^ 2 :=
      (contDiff_fst.comp contDiff_snd).norm_sq ℝ
    exact ((h1.sub contDiff_const).sub (contDiff_fst.mul ((contDiff_capProfile.comp
      (contDiff_snd.comp contDiff_snd)).sub contDiff_const))).sub (contDiff_fst.mul
        ((contDiff_const.mul (contDiff_const.add h1)).mul (hC.comp h1)))
  have hGd : ∀ s q, HasDerivAt (fun x : ℝ => G s (q + x • (q.1, (0 : ℝ))))
      (2 * ‖q.1‖ ^ 2 * (1 - s * (4 * C (‖q.1‖ ^ 2) +
        4 * (1 + ‖q.1‖ ^ 2) * deriv C (‖q.1‖ ^ 2)))) 0 := fun s q => by
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ 2 * ‖q.1‖ ^ 2) (2 * ‖q.1‖ ^ 2) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖q.1‖ ^ 2)).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun x : ℝ => C ((1 + x) ^ 2 * ‖q.1‖ ^ 2))
        (deriv C (‖q.1‖ ^ 2) * (2 * ‖q.1‖ ^ 2)) 0 := by
      refine HasDerivAt.comp (0 : ℝ) (h₂ := C) ?_ h1
      simpa using (hC.differentiable (by simp) (‖q.1‖ ^ 2)).hasDerivAt
    have h3 := ((h1.sub_const 1).sub_const (s * (capProfile q.2 - 1))).sub
      ((((h1.const_add 1).const_mul 4).mul h2).const_mul s)
    refine (h3.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · have h4 : q + x • (q.1, (0 : ℝ)) = ((1 + x) • q.1, q.2) :=
        Prod.ext (by simp [add_mul]) (by simp)
      simp only [h4, G, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rfl
    · simp
      ring
  -- outside a ball the surfaces of the family agree
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, G s q = 0 →
      q ∈ closedBall (0 : ℂ × ℝ) 2 ∨ ∀ s, G s q = 0 := fun s hs q hq => by
    rw [or_iff_not_imp_left, mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or, not_le,
      not_le, Real.norm_eq_abs]
    have h1 := hC0 (‖q.1‖ ^ 2)
    have h2 : 0 ≤ s * (4 * (1 + ‖q.1‖ ^ 2) * C (‖q.1‖ ^ 2)) := mul_nonneg hs.1 (by positivity)
    have h3 := capProfile_le_three q.2
    simp only [G] at hq ⊢
    rintro (h | h)
    · rw [hC3 _ (by nlinarith)] at hq
      nlinarith [hs.1, hs.2]
    · have h4 : capProfile q.2 = 1 := capProfile_of_ge (by rw [← sq_abs]; nlinarith)
      rw [h4] at hq ⊢
      have h5 : 1 ≤ ‖q.1‖ ^ 2 := by linarith
      rw [hC3 _ h5] at hq ⊢
      intro s'
      linarith
  -- the family is regular
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : ℂ × ℝ) 2, G s q = 0 →
      fderiv ℝ (G s) q ≠ 0 := fun s hs q _ hq hd => by
    have h1 : HasDerivAt (fun x : ℝ => G s (q + x • (q.1, (0 : ℝ)))) 0 0 := by
      have h2 : HasDerivAt (fun x : ℝ => q + x • (q.1, (0 : ℝ))) (q.1, (0 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q.1, (0 : ℝ))).const_add q
      have h3 : HasFDerivAt (G s) (0 : ℂ × ℝ →L[ℝ] ℝ) (q + (0 : ℝ) • (q.1, (0 : ℝ))) := by
        rw [zero_smul, add_zero, ← hd]
        exact ((hG.comp (contDiff_prodMk_right s)).differentiable (by simp) q).hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h2 := (hGd s q).unique h1
    have h3 := hCd (‖q.1‖ ^ 2)
    have h4 := hC0 (‖q.1‖ ^ 2)
    have h5 : 0 ≤ ‖q.1‖ ^ 2 := by positivity
    have h6 := neg_one_le_capProfile q.2
    simp only [G] at hq
    generalize ‖q.1‖ ^ 2 = ρ at *
    have h7 : 0 < ρ := h5.lt_of_ne fun h => by
      rw [← h, hC4] at hq
      have h8 := mul_nonneg hs.1 (by linarith : 0 ≤ capProfile q.2 + 1)
      have h9 := mul_nonneg hs.1 (by linarith : 0 ≤ 4 * c 0 - 1)
      have h10 : s = 1 := le_antisymm hs.2 (by linarith)
      subst h10
      linarith
    have h8 : 1 - s * (4 * C ρ + 4 * (1 + ρ) * deriv C ρ) = 0 := by
      simpa [h7.ne'] using h2
    have h9 : 0 ≤ -(s * (4 * (1 + ρ) * deriv C ρ)) := by
      rw [← mul_neg]
      exact mul_nonneg hs.1 (by nlinarith [h3.1])
    have h10 : 1 ≤ s * (4 * C ρ) := by linarith
    have h11 : s = 1 := le_antisymm hs.2 (by
      linarith [mul_nonneg (by linarith : 0 ≤ 1 + ρ) (by linarith : 0 ≤ s * (4 * C ρ) - 1),
        mul_nonneg hs.1 (by linarith : 0 ≤ capProfile q.2 + 1)])
    subst h11
    have h12 : C ρ = 1 / 4 := by
      refine le_antisymm ?_ (by linarith)
      by_contra! h
      nlinarith
    have := h3.2 h12
    nlinarith
  obtain ⟨Θ, hΘ, h⟩ := FurtherNotions.exists_isSupportedFamily_of_regular hG isOpen_univ
    (isCompact_closedBall 0 2) (subset_univ _) hfix hreg
  refine ⟨Θ, hΘ, fun q => ?_⟩
  have h0 : ∀ q, G 0 q = 0 ↔ q ∈ neck := fun q => by
    have : ‖q.1‖ ^ 2 - 1 = 0 ↔ ‖q.1‖ = 1 := by
      rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    rw [neck, mem_ofPred_eq, ← this]
    simp [G]
  have h1 : ∀ q, G 1 q = 0 ↔ q ∈ implant capsWindow caps
      {q | (q.1.re - 1) * (q.1.re - 2) + c (q.1.im ^ 2 + q.2 ^ 2) = 0} := fun q => by
    by_cases hq : q ∈ range capsWindow
    · obtain ⟨q, rfl⟩ := hq
      rw [mem_implant isWindow_capsWindow.injective, mem_ofPred_eq,
        ← capsWindow_zero_iff (hc0 _), ← sq_norm_across]
      have h2 : ‖(capsWindow q).1‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (capsWindow q).1, norm_capsWindow_lt q]
      have h3 : C (‖(capsWindow q).1‖ ^ 2) = c (‖across q‖ ^ 2) := by
        have h3 : 1 + ‖across q‖ ^ 2 ≠ 0 := by positivity
        simp only [C]
        rw [if_pos h2, sq_norm_capsWindow, sub_sub_cancel]
        congr 1
        field_simp
        ring
      simp only [G, h3]
      constructor <;> intro h <;> linarith
    · rw [mem_implant_of_notMem hq]
      rw [range_capsWindow, mem_ofPred_eq, not_lt] at hq
      simp only [G, hC3 _ (one_le_pow₀ hq), mul_zero, sub_zero, one_mul, caps, mem_ofPred_eq]
      constructor <;> intro h <;> linarith
  rw [← h1, ← h0]
  exact h q

end RefinedNotions.EmbeddedLocal
