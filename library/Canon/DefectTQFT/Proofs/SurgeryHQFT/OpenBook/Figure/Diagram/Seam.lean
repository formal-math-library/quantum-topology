/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Space
import Canon.Lemmas.Analysis.SmoothSaturation

/-!
# Flattening the screen near the seam

At the seam finitely many strands of the picture plane with distinct places across are moved to
the middle depth and a given direction at each is stood towards the viewer.  This is done by a
shear of the depth by the place across, followed nearer the seam by a shear across by the
saturated depth: an isotopy of space that at each of the points is affine, keeps the place across
and fixes the points that are in the middle with the direction of the viewer already.

## Main definitions

* `Coordinates.seamShift`: the map of the pages.

## Main results

* `Coordinates.seamShift_near`, `Coordinates.seamShift_of_far`: what it does.
* `Coordinates.exists_seamFamily`: it is an isotopy of space.
-/

open Set Filter Function Manifold Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A bump of the time, one within `w` of the integers and zero outside `2 * w`. -/
def seamBump (w t : ℝ) : ℝ :=
  smoothTransition
    ((cos (2 * π * t) - cos (4 * π * w)) / (cos (2 * π * w) - cos (4 * π * w)))

/-- A bump across, one within `ρ`. -/
def plateau (ρ u : ℝ) : ℝ :=
  smoothTransition (2 - (u / ρ) ^ 2)

/-- The weighted sum of the plateaus at the places across of `q`. -/
def plateauSum (q : ι → ℂ) (v : ι → ℝ) (ρ x : ℝ) : ℝ :=
  ∑ i, v i * plateau ρ (x - (q i).re)

/-- **The flattening** in the proportion `r`: near the point `q i` the depth moves to the middle
and, nearer the seam, the direction with the slope `m i` across is stood towards the viewer. -/
def seamShift (q : ι → ℂ) (m : ι → ℝ) (ε ρ η r t : ℝ) (y : ℂ) : ℂ :=
  let h := y.im - r * seamBump ε t * plateauSum q (fun i => (q i).im) ρ y.re
  ⟨y.re - r * seamBump (ε / 2) t * plateauSum q m ρ y.re * smoothSaturation η h, h⟩

theorem contDiff_seamBump (w : ℝ) : ContDiff ℝ ∞ (seamBump w) :=
  smoothTransition.contDiff.comp
    (((contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)

theorem seamBump_add_int (w t : ℝ) (j : ℤ) : seamBump w (t + j) = seamBump w t := by
  simp only [seamBump, mul_add, show 2 * π * (j : ℝ) = j * (2 * π) by ring,
    cos_add_int_mul_two_pi]

theorem seamBump_mem (w t : ℝ) : seamBump w t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem cos_seamBump_pos {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4) :
    0 < cos (2 * π * w) - cos (4 * π * w) :=
  sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    (by nlinarith [pi_pos]))

theorem seamBump_eq_one {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4) (ht : |t| ≤ w) :
    seamBump w t = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (cos_seamBump_pos hw hw')).2 ?_)
  rw [← cos_abs (2 * π * t), abs_mul, abs_of_pos two_pi_pos]
  linarith [cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2 * π * |t| by positivity)
    (show 2 * π * w ≤ π by nlinarith [pi_pos]) (by gcongr)]

theorem seamBump_eq_zero {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4)
    (ht : t ∈ Icc (2 * w) (1 - 2 * w)) : seamBump w t = 0 := by
  refine smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (cos_seamBump_pos hw hw').le)
  rcases le_or_gt (2 * π * t) π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) h (by nlinarith [ht.1, pi_pos])
  · rw [← cos_two_pi_sub (2 * π * t)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (by nlinarith [ht.2, pi_pos])

/-- Where the narrow bump does not vanish the wide one is one. -/
theorem seamBump_eq_one_of_half {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4)
    (h : seamBump (w / 2) t ≠ 0) : seamBump w t = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (cos_seamBump_pos hw hw')).2 ?_)
  have h' := mt smoothTransition.zero_of_nonpos h
  rw [not_le, lt_div_iff₀ (cos_seamBump_pos (half_pos hw) (by linarith)), zero_mul,
    show 4 * π * (w / 2) = 2 * π * w by ring] at h'
  linarith

theorem contDiff_plateauSum (q : ι → ℂ) (v : ι → ℝ) (ρ : ℝ) :
    ContDiff ℝ ∞ (plateauSum q v ρ) :=
  ContDiff.sum fun i _ => contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const ρ).pow 2)))

theorem plateauSum_near {q : ι → ℂ} (v : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : Pairwise fun i j => 3 * ρ ≤ |(q i).re - (q j).re|) {i : ι} {x : ℝ}
    (hx : |x - (q i).re| ≤ ρ) : plateauSum q v ρ x = v i := by
  rw [plateauSum, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
  · rw [plateau, smoothTransition.one_of_one_le, mul_one]
    have : ((x - (q i).re) / ρ) ^ 2 ≤ 1 := by
      rw [← sq_abs, abs_div, abs_of_pos hρ]
      exact pow_le_one₀ (by positivity) ((div_le_one hρ).2 hx)
    linarith
  · rw [plateau, smoothTransition.zero_of_nonpos, mul_zero]
    have h2 : 2 ≤ |x - (q j).re| / ρ := by
      rw [le_div_iff₀ hρ]
      linarith [hq hj, abs_sub_le (q j).re x (q i).re, abs_sub_comm x (q j).re]
    have := pow_le_pow_left₀ zero_le_two h2 2
    rw [← abs_of_pos hρ, ← abs_div, sq_abs] at this
    linarith

/-- **Near each point the flattening is affine.** -/
theorem seamShift_near {q : ι → ℂ} (m : ι → ℝ) {ε ρ η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hρ : 0 < ρ) (hη : 0 < η) (hq : Pairwise fun i j => 3 * ρ ≤ |(q i).re - (q j).re|) (t : ℝ)
    {i : ι} {y : ℂ} (hre : |y.re - (q i).re| ≤ ρ) (him : |y.im - (q i).im| ≤ η) :
    seamShift q m ε ρ η 1 t y =
      ⟨y.re - seamBump (ε / 2) t * m i * (y.im - (q i).im),
        y.im - seamBump ε t * (q i).im⟩ := by
  simp only [seamShift, plateauSum_near _ hρ hq hre, one_mul]
  rcases eq_or_ne (seamBump (ε / 2) t) 0 with h | h
  · simp [h]
  · rw [seamBump_eq_one_of_half hε hε' h, one_mul, smoothSaturation.of_abs_le hη him]

/-- Off the seam it is the identity. -/
theorem seamShift_of_far (q : ι → ℂ) (m : ι → ℝ) {ε : ℝ} (ρ η r : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) {t : ℝ} (ht : t ∈ Icc (2 * ε) (1 - 2 * ε)) (y : ℂ) :
    seamShift q m ε ρ η r t y = y := by
  simp [seamShift, seamBump_eq_zero hε hε' ht,
    seamBump_eq_zero (half_pos hε) (by linarith) (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]

/-- **The flattening is an isotopy of space** for every small enough saturation: its germs at a
compact periodic set of points of the pages off the axis. -/
theorem exists_seamFamily (q : ι → ℂ) (m : ι → ℝ) (ε ρ : ℝ) {K : Set (ℝ × ℂ)}
    (hper : ∀ t z (k : ℤ), (t, z) ∈ K → (t + k, z) ∈ K)
    (hK : IsCompact (K ∩ Icc (0 : ℝ) 1 ×ˢ univ)) (hre : ∀ y ∈ K, y.2.re < n) :
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsSupportedFamily univ Θ ∧ ∀ y ∈ K, ∀ᶠ x in 𝓝 y,
        Θ 1 (spot n x.2 x.1) = spot n (seamShift q m ε ρ η 1 x.1 x.2) x.1 := by
  set Dm := plateauSum q m ρ with hDm
  set Dd := plateauSum q (fun i => (q i).im) ρ
  have hcm : ContDiff ℝ ∞ Dm := contDiff_plateauSum q m ρ
  have hcd : ContDiff ℝ ∞ Dd := contDiff_plateauSum q _ ρ
  have hslice : ∀ y ∈ K, (Int.fract y.1, y.2) ∈ K ∩ Icc (0 : ℝ) 1 ×ˢ univ := fun y hy =>
    ⟨by simpa [Int.fract, sub_eq_add_neg] using hper y.1 y.2 (-⌊y.1⌋) hy,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_univ _⟩
  set S := (fun y : ℝ × ℂ => y.2.re) '' (K ∩ Icc (0 : ℝ) 1 ×ˢ univ)
  have hS : IsCompact S := hK.image (Complex.continuous_re.comp continuous_snd)
  have hmem : ∀ y ∈ K, y.2.re ∈ S := fun y hy => ⟨_, hslice y hy, rfl⟩
  obtain ⟨a, ha, a', ha'⟩ : ∃ a : ℝ, (∀ x ∈ S, a ≤ x) ∧ ∃ a' : ℝ, a' < (n : ℝ) ∧ ∀ x ∈ S, x ≤ a' := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h], (n : ℝ) - 1, by linarith, by simp [h]⟩
    · obtain ⟨x₀, hx₀, h₀⟩ := hS.exists_isLeast h
      obtain ⟨_, ⟨y, hy, rfl⟩, h₁⟩ := hS.exists_isGreatest h
      exact ⟨x₀, fun x hx => h₀ hx, y.2.re, hre y hy.1, fun x hx => h₁ hx⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := a')).exists_bound_of_continuousOn
    ((hcm.continuous.abs.add ((hcm.continuous_deriv (by simp)).abs)).continuousOn)
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  have hgap : 0 < (n : ℝ) - a' := sub_pos.2 ha'.1
  refine ⟨min (1 / (4 * B')) (((n : ℝ) - a') / (4 * B')), lt_min (by positivity) (by positivity),
    fun η hη => ?_⟩
  obtain ⟨hη₁, hη₂⟩ := le_min_iff.1 hη.2
  rw [le_div_iff₀ (by positivity)] at hη₁ hη₂
  have hbound : ∀ x ∈ Icc a a', |Dm x| ≤ B' ∧ |deriv Dm x| ≤ B' := fun x hx => by
    have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hB x hx))
    simp only [Pi.add_apply] at h
    constructor <;>
      linarith [le_max_left B 0, abs_nonneg (Dm x), abs_nonneg (deriv Dm x)]
  have hsat : ∀ h, |smoothSaturation η h| ≤ 2 * η := smoothSaturation.abs_le hη.1
  have hsmall : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t u h : ℝ, |u| ≤ B' →
      |r * seamBump (ε / 2) t * u * smoothSaturation η h| ≤ 2 * η * B' := fun r hr t u h hu => by
    have hb := seamBump_mem (ε / 2) t
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hr.1 hb.1)]
    calc r * seamBump (ε / 2) t * |u| * |smoothSaturation η h| ≤ 1 * B' * (2 * η) :=
          mul_le_mul (mul_le_mul (mul_le_one₀ hr.2 hb.1 hb.2) hu (abs_nonneg _) zero_le_one)
            (hsat h) (abs_nonneg _) (by positivity)
      _ = 2 * η * B' := by ring
  -- across is strictly monotone at every depth
  have hmono : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t h : ℝ, ∀ x ∈ Icc a a',
      0 < 1 - r * seamBump (ε / 2) t * deriv Dm x * smoothSaturation η h := fun r hr t h x hx => by
    have := (le_abs_self _).trans (hsmall r hr t _ h (hbound x hx).2)
    nlinarith
  set f : ℝ → ℝ → ℂ → ℂ := fun r t y => seamShift q m ε ρ η r t y with hf
  obtain ⟨Θ, hΘ, hgerm⟩ := exists_pageFamily (n := n) (f := f)
    (Ω := {y : ℝ × ℂ | y.2.re < n}) (K := K)
    (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const) (fun y hy => hy)
    (fun t z k h => h) hre hper hK
    (by
      refine ContDiff.contDiffOn ?_
      have hre' : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2.re :=
        Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
      have hh : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
          x.2.2.im - x.1 * seamBump ε x.2.1 * Dd x.2.2.re :=
        (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).sub
          ((contDiff_fst.mul ((contDiff_seamBump ε).comp (contDiff_fst.comp contDiff_snd))).mul
            (hcd.comp hre'))
      exact Complex.equivRealProdCLM.symm.contDiff.comp ((hre'.sub
        (((contDiff_fst.mul ((contDiff_seamBump _).comp (contDiff_fst.comp contDiff_snd))).mul
          (hcm.comp hre')).mul ((smoothSaturation.contDiff η).comp hh))).prodMk hh))
    (fun r t z k => by simp only [hf, seamShift, seamBump_add_int])
    (fun y _ => by simp [hf, seamShift])
    (fun r hr y hy => by
      have h := (abs_le.1 (hsmall r hr y.1 _
        (y.2.im - r * seamBump ε y.1 * Dd y.2.re)
        (hbound _ ⟨ha _ (hmem y hy), ha'.2 _ (hmem y hy)⟩).1)).1
      show y.2.re - _ < (n : ℝ)
      nlinarith [ha'.2 _ (hmem y hy)])
    (fun r hr t z z' hz hz' e => by
      have him := congrArg Complex.im e
      have hre₁ := congrArg Complex.re e
      simp only [hf, seamShift] at him hre₁
      rw [him] at hre₁
      set h := z'.im - r * seamBump ε t * Dd z'.re
      have hm : StrictMonoOn
          (fun x => x - r * seamBump (ε / 2) t * Dm x * smoothSaturation η h) (Icc a a') := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a a')
          (continuous_id.sub ((continuous_const.mul hcm.continuous).mul
            continuous_const)).continuousOn fun x hx => ?_
        rw [((hasDerivAt_id' x).fun_sub (((hcm.differentiable (by simp) x).hasDerivAt.const_mul
          _).mul_const _)).deriv]
        exact hmono r hr t h x (interior_subset hx)
      have ex : z.re = z'.re := hm.injOn ⟨ha _ (hmem _ hz), ha'.2 _ (hmem _ hz)⟩
        ⟨ha _ (hmem _ hz'), ha'.2 _ (hmem _ hz')⟩ hre₁
      exact Complex.ext ex (by rw [ex] at him; linarith))
    (fun r hr y hy => by
      set κ := r * seamBump (ε / 2) y.1
      set κ' := r * seamBump ε y.1
      set h := y.2.im - κ' * Dd y.2.re
      have hDd := (hcd.differentiable (by simp) y.2.re).hasDerivAt.comp_hasFDerivAt y.2
        Complex.reCLM.hasFDerivAt
      have hDm' := (hcm.differentiable (by simp) y.2.re).hasDerivAt.comp_hasFDerivAt y.2
        Complex.reCLM.hasFDerivAt
      have hh := Complex.imCLM.hasFDerivAt (x := y.2) |>.fun_sub (hDd.const_mul κ')
      have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp y.2
        (((Complex.reCLM.hasFDerivAt (x := y.2)).fun_sub ((hDm'.const_mul κ).mul
          ((smoothSaturation.hasDerivAt η h).comp_hasFDerivAt y.2 hh))).prodMk hh)
      rw [show fderiv ℝ (f r y.1) y.2 = _ from hd.fderiv]
      refine ⟨?_, LinearMap.surjective_of_injective
        (f := (_ : ℂ →L[ℝ] ℂ).toLinearMap) ?_⟩ <;>
      · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
          ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
          Complex.reCLM_apply, Complex.imCLM_apply, comp_apply] at hv
        obtain ⟨h₁, h₂⟩ := hv
        rw [h₂] at h₁
        have hz : v.re = 0 := (mul_eq_zero.1 (show
            (1 - κ * deriv Dm y.2.re * smoothSaturation η h) * v.re = 0 by
          linear_combination h₁)).resolve_left
          (hmono r hr y.1 h _ ⟨ha _ (hmem y hy), ha'.2 _ (hmem y hy)⟩).ne'
        rw [hz] at h₂
        exact Complex.ext hz (by simpa using h₂))
  exact ⟨Θ, hΘ, hgerm⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
