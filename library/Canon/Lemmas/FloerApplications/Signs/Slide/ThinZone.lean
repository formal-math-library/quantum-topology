/-
The thin slid circle off the arc of the slide is made of two round circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinFamily

/-!
# The zone of the band

For small parameters the thin slid circle differs from the displaced old circle and the displaced
copy of the kept one only inside a given neighbourhood of the arc of the slide.  Off it, it is
tangent to them, so it crosses transversally whatever crosses them transversally.

## Main results

* `FarFloer.Signs.exists_thinZone`: the two circles off a neighbourhood of the arc.
* `FarFloer.Signs.im_conj_velocity_ne_zero_of_form`: a planar curve on a round circle crosses as it
  does.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Signs

/-- A box about a real segment lies in a given neighbourhood of it. -/
theorem exists_box_subset {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (hseg : segment ℝ (a : ℂ) b ⊆ U) :
    ∃ ε > 0, ∀ z : ℂ, z.re ∈ Icc (a - ε) (b + ε) → |z.im| ≤ ε → z ∈ U := by
  have himg : segment ℝ (a : ℂ) b = (fun x : ℝ => (x : ℂ)) '' Icc a b := by
    rw [← segment_eq_Icc hab, show (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealCLM from rfl]
    exact (image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap a b).symm
  rw [himg] at hseg
  obtain ⟨r, hr, hsub⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hU hseg
  refine ⟨r / 3, by positivity, fun z hz hy => hsub (Metric.mem_thickening_iff.2
    ⟨(max a (min z.re b) : ℝ), ⟨_, ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, rfl⟩, ?_⟩)⟩
  have hx : |z.re - max a (min z.re b)| ≤ r / 3 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      rcases le_total z.re b with h | h <;> rcases le_total a z.re with h' | h' <;>
        simp [h, h', hab] <;> linarith [hz.1, hz.2]
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The plane curve of the thin slid circle. -/
def thinCurve (ν η : ℝ) : Circle → ℂ :=
  profileMap (slidProfile B ν η) ∘ roundCurve (B.shape.oldLeft + η) (B.shape.keptRight + η)

/-- The thin slid circle is the image of its plane curve. -/
theorem thinFamily_slid (ν η : ℝ) : thinFamily B ν η B.slid = B.chart ∘ thinCurve B ν η := by
  funext u
  simp [thinFamily, thinFamilyAt, thinCurve, movingProfile, profileMap]

/-- The old and the copied circle that the thin circle follows. -/
def followed (ν η : ℝ) : Set ℂ :=
  roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) ∪
    roundCircle (B.shape.keptLeft - η) (B.shape.keptRight + η)

variable {B}

/-- **Off a neighbourhood of the arc** the thin circle is the two circles that it follows, and
stays out of the abscissas where it leaves them. -/
theorem exists_thinZone {U : Set ℂ} (hU : IsOpen U)
    (hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U) :
    ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧ ∀ z ∉ U,
      (z ∈ range (thinCurve B ν η) ↔ z ∈ followed B ν η) ∧
      (z ∈ range (thinCurve B ν η) → z.re < B.shape.oldRight + ν * η - 2 * thinSigma B ν ∨
        B.shape.keptLeft - η + 2 * thinSigma B ν < z.re) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  obtain ⟨ε, hε, hbox⟩ := exists_box_subset hU B.shape.oldRight_lt.le hseg
  have hW : 0 < outWidth B := by
    unfold outWidth; linarith [B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt]
  have hO : 0 < oldWidth B := by linarith
  have hKW : 0 < keptWidth B := by linarith
  refine ⟨min (min (1 / 2) (B.δ / oldWidth B)) (min (oldWidth B * keptWidth B /
      (16 * outWidth B ^ 2)) (min (ε / oldWidth B) (ε ^ 2 / (4 * outWidth B ^ 2)))),
    by positivity, fun ν hν => ?_⟩
  obtain ⟨hν0, hν'⟩ := hν
  simp only [lt_min_iff] at hν'
  obtain ⟨⟨hν1, hν2⟩, hν3, hν4, hν5⟩ := hν'
  rw [lt_div_iff₀ hO] at hν2 hν4
  rw [lt_div_iff₀ (by positivity)] at hν3 hν5
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
    min (min B.δ 1) (min (ε / 2) (ε ^ 2 / (8 * outWidth B))) by positivity)] with η hη
  obtain ⟨hη0, hη'⟩ := hη
  simp only [lt_min_iff] at hη'
  obtain ⟨⟨hη1, hη2⟩, hη3, hη4⟩ := hη'
  rw [lt_div_iff₀ (by positivity)] at hη4
  have P : IsThinParam B ν η :=
    ⟨hν0, hν1.le, hν2.le, by linarith [hν3], hη0, hη1.le, hη2⟩
  refine ⟨P, fun z hz => ?_⟩
  have H := P.isThinShape
  have hσ : 2 * thinSigma B ν = oldWidth B * ν / 4 := by unfold thinSigma; ring
  have hνη : ν * η ≤ η / 2 := by nlinarith
  have hνη0 : 0 ≤ ν * η := by positivity
  simp only [oldWidth, keptWidth] at b1 b2
  set l₁ := B.shape.oldLeft + η with hl₁
  set r₁ := B.shape.oldRight + ν * η with hr₁
  set l₂ := B.shape.keptLeft - η with hl₂
  set r₂ := B.shape.keptRight + η with hr₂
  set g := ν * outWidth B ^ 2 + 2 * outWidth B * η
  have hg : g ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  -- in the zone of the band everything low is in `U`
  have hzone : z.re ∈ Icc (r₁ - 2 * thinSigma B ν) (l₂ + 2 * thinSigma B ν) → ¬ z.im ^ 2 ≤ g :=
    fun hx hy => hz (hbox z ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      (abs_le_of_sq_le_sq (hy.trans hg) hε.le))
  have hleft : ∀ x, r₁ - 2 * thinSigma B ν ≤ x → l₁ ≤ x → x ≤ r₁ →
      (x - l₁) * (r₁ - x) ≤ g := fun x h1 h2 h3 => by
    have e : (x - l₁) * (r₁ - x) ≤ outWidth B * (oldWidth B * ν / 4) :=
      mul_le_mul (by unfold outWidth; linarith) (by linarith) (by linarith) hW.le
    have : oldWidth B ≤ outWidth B := by unfold oldWidth outWidth; linarith
    linarith [mul_nonneg hW.le hη0.le, mul_le_mul_of_nonneg_left this (mul_nonneg hW.le hν0.le),
      mul_nonneg hν0.le (sq_nonneg (outWidth B))]
  have hright : ∀ x, x ≤ l₂ + 2 * thinSigma B ν → l₂ ≤ x → x ≤ r₂ →
      (x - l₂) * (r₂ - x) ≤ g := fun x h1 h2 h3 => by
    have e : (x - l₂) * (r₂ - x) ≤ oldWidth B * ν / 4 * outWidth B :=
      mul_le_mul (by linarith) (by unfold outWidth; linarith) (by linarith) (by positivity)
    have : oldWidth B ≤ outWidth B := by unfold oldWidth outWidth; linarith
    linarith [mul_nonneg hW.le hη0.le, mul_le_mul_of_nonneg_left this (mul_nonneg hW.le hν0.le),
      mul_nonneg hν0.le (sq_nonneg (outWidth B))]
  have hl : l₁ < r₂ := by linarith
  rw [thinCurve, mem_range_profileCurve_iff hl fun x _ => P.slidProfile_pos x]
  have hmem : ∀ l r : ℝ, z ∈ roundCircle l r ↔ z.im ^ 2 = (z.re - l) * (r - z.re) := fun l r => by
    show roundForm l r z = 0 ↔ _
    rw [roundForm_eq]
    constructor <;> intro h <;> linarith
  -- the thin circle is in the zone only where it is low
  have hthin : z.re ∈ Icc l₁ r₂ → z.im ^ 2 = (z.re - l₁) * (r₂ - z.re) * slidProfile B ν η z.re →
      z.re < r₁ - 2 * thinSigma B ν ∨ l₂ + 2 * thinSigma B ν < z.re := fun hI him => by
    by_contra! hx
    have hx' : z.re ∈ Ioo l₁ r₂ :=
      ⟨by linarith [H.left, hx.1], by linarith [H.right, hx.2]⟩
    refine hzone hx (him.le.trans ?_)
    unfold slidProfile
    refine H.mul_thinProfile_le hx' (fun a => ?_) (fun a => ?_) fun _ _ => ?_
    · exact hleft _ hx.1 hI.1 (by linarith [H.pos])
    · exact hright _ hx.2 (by linarith [H.pos]) hI.2
    · rw [mul_pow, Real.sq_sqrt hν0.le]
      linarith [mul_nonneg hW.le hη0.le]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => hthin h.1 h.2⟩
  · obtain ⟨hI, him⟩ := h
    rcases hthin hI him with hx | hx
    · left
      rw [hmem, him]
      exact H.mul_thinProfile_of_le hx.le
    · right
      rw [hmem, him]
      exact H.mul_thinProfile_of_ge hx.le
  · have hI' : ∀ l r : ℝ, l < r → z.im ^ 2 = (z.re - l) * (r - z.re) → l ≤ z.re ∧ z.re ≤ r :=
      fun l r hlr h => by
        constructor <;> by_contra! hlt <;>
          nlinarith only [sq_nonneg z.im, h, hlt, hlr]
    rcases h with h | h <;> rw [hmem] at h
    · have hI : l₁ ≤ z.re ∧ z.re ≤ r₁ := hI' _ _ (by linarith [H.left, H.pos]) h
      have hx : z.re ≤ r₁ - 2 * thinSigma B ν := by
        by_contra! hx
        exact hzone ⟨hx.le, by linarith [H.gap, H.pos]⟩ (h ▸ hleft _ hx.le hI.1 hI.2)
      exact ⟨⟨hI.1, by linarith [H.gap, H.right, H.pos]⟩,
        h.trans (H.mul_thinProfile_of_le hx).symm⟩
    · have hI : l₂ ≤ z.re ∧ z.re ≤ r₂ := hI' _ _ (by linarith [H.right, H.pos]) h
      have hx : l₂ + 2 * thinSigma B ν ≤ z.re := by
        by_contra! hx
        exact hzone ⟨by linarith [H.gap, H.pos], hx.le⟩ (h ▸ hright _ hx.le hI.1 hI.2)
      exact ⟨⟨by linarith [H.gap, H.left, H.pos], hI.2⟩,
        h.trans (H.mul_thinProfile_of_ge hx).symm⟩

omit B in
/-- Under a disc, a regular plane curve that lies near an angle on a round circle crosses a curve
there as transversally as the circle. -/
theorem im_conj_velocity_ne_zero_of_form {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) {f : Circle → ℂ} {θ : ℝ}
    (hO : f (Circle.exp θ) ∈ O)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => ψ (f (Circle.exp t)))
    (hd : DifferentiableAt ℝ (fun t : ℝ => f (Circle.exp t)) θ) {l r : ℝ} (hlr : l < r)
    (hform : ∀ᶠ t in 𝓝 θ, f (Circle.exp t) ∈ roundCircle l r) {u : ℂ}
    (hne : velocity (ψ ∘ f) (Circle.exp θ) ≠ 0)
    (htr : ∀ v, ψ (roundCurve l r v) = ψ (f (Circle.exp θ)) → roundCurve l r v ∈ O →
      (conj u * velocity (ψ ∘ roundCurve l r) v).im ≠ 0) :
    (conj u * velocity (ψ ∘ f) (Circle.exp θ)).im ≠ 0 := by
  set w : ℝ → ℂ := fun t => f (Circle.exp t)
  set z := w θ
  obtain ⟨v, hv⟩ : z ∈ range (roundCurve l r) := by
    rw [range_roundCurve hlr]
    exact hform.self_of_nhds
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z with hL
  have hvel : velocity (ψ ∘ f) (Circle.exp θ) = L (deriv w θ) := by
    rw [← RegionIndex.curveVelocity_comp_exp (c := ψ ∘ f) hc θ, curveVelocity]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (ψ ∘ w) θ (1 : ℝ) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (w θ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) w θ (1 : ℝ)) :=
      mfderiv_comp_apply θ (h.mdifferentiableAt hO) hd.mdifferentiableAt _
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  -- the velocity is orthogonal to the radius
  have hperp : ((w θ).re - (l + r) / 2) * (deriv w θ).re + (w θ).im * (deriv w θ).im = 0 := by
    have hd' := hd.hasDerivAt
    have e1 : HasDerivAt (fun t => (w t).re) (deriv w θ).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd'
    have e2 : HasDerivAt (fun t => (w t).im) (deriv w θ).im θ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hd'
    have e3 := (((e1.sub_const l).mul (e1.sub_const r)).add (e2.pow 2))
    have e4 : HasDerivAt (fun t => ((w t).re - l) * ((w t).re - r) + (w t).im ^ 2) 0 θ :=
      (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (hform.mono fun t ht =>
        (roundForm_eq l r (w t)).symm.trans ht)
    have := e3.unique e4
    norm_num at this
    linarith
  have hR : (r - l) / 2 ≠ 0 := by linarith
  have hre : (w θ).re - (l + r) / 2 = (r - l) / 2 * (v : ℂ).re := by
    show z.re - _ = _
    rw [← hv]; simp [roundCurve]
  have him : (w θ).im = (r - l) / 2 * (v : ℂ).im := by
    show z.im = _
    rw [← hv]; simp [roundCurve]
  have hunit : (v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [hre, him] at hperp
  have hperp' : (v : ℂ).re * (deriv w θ).re + (v : ℂ).im * (deriv w θ).im = 0 :=
    mul_left_cancel₀ hR (by linear_combination hperp)
  set s := ((deriv w θ).im * (v : ℂ).re - (deriv w θ).re * (v : ℂ).im) / ((r - l) / 2) with hs
  have hw : deriv w θ = s • ((((r - l) / 2 : ℝ) : ℂ) * ((v : ℂ) * Complex.I)) := by
    have hs' : s * ((r - l) / 2) =
        (deriv w θ).im * (v : ℂ).re - (deriv w θ).re * (v : ℂ).im := div_mul_cancel₀ _ hR
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_I_re,
        Complex.mul_I_im] <;> rw [← mul_assoc, hs']
    · linear_combination -(deriv w θ).re * hunit + (v : ℂ).re * hperp'
    · linear_combination -(deriv w θ).im * hunit + (v : ℂ).im * hperp'
  have hvO : roundCurve l r v ∈ O := hv.symm ▸ hO
  have hround : velocity (ψ ∘ roundCurve l r) v =
      L ((((r - l) / 2 : ℝ) : ℂ) * ((v : ℂ) * Complex.I)) := by
    rw [velocity_comp_roundCurve h hvO, hL, ← hv]
    rfl
  rw [hvel, hw, map_smul, ← hround] at hne
  rw [hvel, hw, map_smul, ← hround]
  have hs0 : s ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
  rw [Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]
  exact mul_ne_zero hs0 (htr v (congrArg ψ hv) hvO)

end FarFloer.Signs
