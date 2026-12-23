/-
Radial changes of coordinates of discs and annuli, and the correction of an embedded disc.
-/
import Canon.Lemmas.Analysis.SupportedLinearisation
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Normalisation of plane regions

A disc is carried radially onto the plane, and an annulus onto the punctured plane, by
diffeomorphisms which are the identity on a given smaller disc, respectively on a given smaller
annulus.  An embedded disc is made affine on a smaller disc by a diffeomorphism of the plane with
support in the embedded disc, the affine map being as small as we please.

## Main results

* `PlanarNormalisation.exists_radial_partialDiffeomorph`: radial diffeomorphisms from a profile.
* `PlanarNormalisation.exists_discToPlane`, `PlanarNormalisation.exists_annulusToPlane`.
* `PlanarNormalisation.exists_planeCorrection`.
-/

open Set Filter Metric Function Real
open scoped Topology ContDiff Manifold

noncomputable section

namespace PlanarNormalisation

/-- A smooth monotone function on `Iio q`, zero up to `p`, which tends to infinity at `q`. -/
theorem exists_ramp {p q : ℝ} (hpq : p < q) : ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (Iio q) ∧
    MonotoneOn G (Iio q) ∧ (∀ t ≤ p, G t = 0) ∧ Tendsto G (𝓝[<] q) atTop := by
  have hd : 0 < q - p := sub_pos.2 hpq
  refine ⟨fun t => smoothTransition (2 * (t - p) / (q - p)) * (q - t)⁻¹, ?_, ?_, fun t ht => ?_,
    ?_⟩
  · exact ((smoothTransition.contDiff.comp ((contDiff_const.mul
      (contDiff_id.sub contDiff_const)).div_const _)).contDiffOn).mul
      ((contDiff_const.sub contDiff_id).contDiffOn.inv fun t ht => (sub_pos.2 (mem_Iio.1 ht)).ne')
  · intro s hs t ht hst
    have h1 : 2 * (s - p) / (q - p) ≤ 2 * (t - p) / (q - p) := by gcongr
    exact mul_le_mul (smoothTransition.monotone h1)
      (inv_anti₀ (sub_pos.2 (mem_Iio.1 ht)) (by linarith))
      (inv_nonneg.2 (sub_pos.2 (mem_Iio.1 hs)).le)
      (smoothTransition.nonneg _)
  · simp only
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), zero_mul]
  · have h1 : Tendsto (fun t => q - t) (𝓝[<] q) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto' (by fun_prop) _ _ (sub_self q)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Iio.1 ht)
    refine h1.inv_tendsto_nhdsGT_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (p + q) / 2 < q by linarith)] with t ht
    rw [smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith [ht.1])), one_mul]
    rfl

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared norm of the image under the radial map with exponent `g`. -/
theorem norm_exp_smul_sq (g : ℝ → ℝ) (x : E) :
    ‖exp (g (‖x‖ ^ 2) / 2) • x‖ ^ 2 = ‖x‖ ^ 2 * exp (g (‖x‖ ^ 2)) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← exp_nat_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- If `g` is smooth and monotone on an open interval `J`, zero near its nonpositive points, and
`t ↦ t eᵍ` maps `J` onto the open set `K`, then `x ↦ e^(g(‖x‖²)/2) x` is a diffeomorphism of
`{x | ‖x‖² ∈ J}` onto `{y | ‖y‖² ∈ K}`, with increasing profile. -/
theorem exists_radial_partialDiffeomorph {g : ℝ → ℝ} {J K : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) (hK : IsOpen K) (hg : ContDiffOn ℝ ∞ g J) (hm : MonotoneOn g J)
    (h0 : ∀ t ∈ J, t ≤ 0 → g =ᶠ[𝓝 t] fun _ => 0)
    (himg : (fun t => t * exp (g t)) '' J = K) :
    ∃ P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      P.source = {x | ‖x‖ ^ 2 ∈ J} ∧ P.target = {y | ‖y‖ ^ 2 ∈ K} ∧
      (∀ x, P x = exp (g (‖x‖ ^ 2) / 2) • x) ∧
      StrictMonoOn (fun r => r * exp (g (r ^ 2) / 2)) {r | 0 ≤ r ∧ r ^ 2 ∈ J} := by
  let h : ℝ → ℝ := fun t => t * exp (g t)
  have hhs : ∀ t ∈ J, ContDiffAt ℝ ∞ h t := fun t ht =>
    contDiffAt_id.mul (hg.contDiffAt (hJ.mem_nhds ht)).exp
  have hd : ∀ t ∈ J, HasDerivAt h (exp (g t) * (1 + t * deriv g t)) t := fun t ht => by
    have h1 := ((hg.contDiffAt (hJ.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    exact ((hasDerivAt_id t).mul h1.exp).congr_deriv (by simp only [id]; ring)
  have hpos : ∀ t ∈ J, 0 < exp (g t) * (1 + t * deriv g t) := fun t ht => by
    refine mul_pos (exp_pos _) ?_
    rcases le_or_gt t 0 with h' | h'
    · rw [(h0 t ht h').deriv_eq, deriv_const, mul_zero, add_zero]
      exact one_pos
    · have h2 : 0 ≤ deriv g t := by
        rw [← derivWithin_of_isOpen hJ ht]
        exact hm.derivWithin_nonneg
      positivity
  have hmono : StrictMonoOn h J :=
    strictMonoOn_of_deriv_pos hJc (fun t ht => (hhs t ht).continuousAt.continuousWithinAt)
      fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hpos t (interior_subset ht)
  -- the inverse of the profile
  let k : ℝ → ℝ := invFunOn h J
  have hkJ : ∀ s ∈ K, k s ∈ J := fun s hs => invFunOn_mem (by rw [← himg] at hs; exact hs)
  have hhk : ∀ s ∈ K, h (k s) = s := fun s hs => invFunOn_eq (by rw [← himg] at hs; exact hs)
  have hkh : ∀ t ∈ J, k (h t) = t := fun t ht => hmono.injOn.leftInvOn_invFunOn ht
  have hhK : ∀ t ∈ J, h t ∈ K := fun t ht => himg ▸ mem_image_of_mem h ht
  have hks : ∀ s ∈ K, ContDiffAt ℝ ∞ k s := fun s hs => by
    have ht := hkJ s hs
    have hld : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h (k s) := by
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (eventually_of_mem (hJ.mem_nhds ht) hhs) (hd _ ht).hasFDerivAt ?_
      exact ⟨fun a b hab => mul_right_cancel₀ (hpos _ ht).ne' (by simpa using hab),
        fun b => ⟨b / (exp (g (k s)) * (1 + k s * deriv g (k s))), by
          simp [div_mul_cancel₀ _ (hpos _ ht).ne']⟩⟩
    have hl := hld.localInverse_contMDiffAt.contDiffAt
    have hr := hld.localInverse_eventuallyEq_right
    have hfix : hld.localInverse (h (k s)) = k s :=
      hld.localInverse_left_inv hld.localInverse_mem_target
    rw [hhk s hs] at hl hr hfix
    have hev : ∀ᶠ y in 𝓝 s, hld.localInverse y ∈ J :=
      hl.continuousAt.preimage_mem_nhds (by rw [hfix]; exact hJ.mem_nhds ht)
    refine hl.congr_of_eventuallyEq ?_
    filter_upwards [hr, hev] with y hy hyJ
    simp only [comp_apply, id] at hy
    show k y = _
    conv_lhs => rw [← hy]
    exact hkh _ hyJ
  let P : E → E := fun x => exp (g (‖x‖ ^ 2) / 2) • x
  let Q : E → E := fun y => exp (-(g (k (‖y‖ ^ 2)) / 2)) • y
  have hPn : ∀ x, ‖P x‖ ^ 2 = h (‖x‖ ^ 2) := norm_exp_smul_sq g
  have hQn : ∀ y : E, ‖y‖ ^ 2 ∈ K → ‖Q y‖ ^ 2 = k (‖y‖ ^ 2) := fun y hy => by
    have h1 := norm_exp_smul_sq (fun s => -g (k s)) y
    have h2 : k (‖y‖ ^ 2) * exp (g (k (‖y‖ ^ 2))) = ‖y‖ ^ 2 := hhk _ hy
    simp only [neg_div] at h1
    show ‖exp (-(g (k (‖y‖ ^ 2)) / 2)) • y‖ ^ 2 = _
    rw [h1]
    nth_rw 1 [← h2]
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  refine ⟨{ toFun := P
            invFun := Q
            source := {x | ‖x‖ ^ 2 ∈ J}
            target := {y | ‖y‖ ^ 2 ∈ K}
            map_source' := fun x hx => by
              show ‖P x‖ ^ 2 ∈ K
              rw [hPn]
              exact hhK _ hx
            map_target' := fun y hy => by
              show ‖Q y‖ ^ 2 ∈ J
              rw [hQn y hy]
              exact hkJ _ hy
            left_inv' := fun x hx => by
              show exp (-(g (k (‖P x‖ ^ 2)) / 2)) • P x = x
              rw [hPn, hkh _ hx, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
            right_inv' := fun y hy => by
              show exp (g (‖Q y‖ ^ 2) / 2) • Q y = y
              rw [hQn y hy, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
            open_source := hJ.preimage (by fun_prop)
            open_target := hK.preimage (by fun_prop)
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, rfl, rfl, fun x => rfl, fun r hr t ht hrt => ?_⟩
  · refine ContDiffOn.contMDiffOn fun x hx => ContDiffAt.contDiffWithinAt ?_
    exact ((((hg.contDiffAt (hJ.mem_nhds hx)).comp x (contDiff_norm_sq ℝ).contDiffAt).div_const
      2).exp).smul contDiffAt_id
  · refine ContDiffOn.contMDiffOn fun y hy => ContDiffAt.contDiffWithinAt ?_
    exact (((((hg.contDiffAt (hJ.mem_nhds (hkJ _ hy))).comp _ (hks _ hy)).comp y
      (contDiff_norm_sq ℝ).contDiffAt).div_const 2).neg.exp).smul contDiffAt_id
  · have e : ∀ u : ℝ, (u * exp (g (u ^ 2) / 2)) ^ 2 = h (u ^ 2) := fun u => by
      show _ = u ^ 2 * exp (g (u ^ 2))
      rw [mul_pow, ← exp_nat_mul]
      congr 2
      push_cast
      ring
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ht.1 (exp_pos _).le) ?_
    rw [e, e]
    exact hmono hr.2 ht.2 (pow_lt_pow_left₀ hrt hr.1 two_ne_zero)

/-- The open ball of radius `R` is carried radially, with strictly increasing profile, onto the
whole space by a diffeomorphism which is the identity up to radius `ρ` and tends to infinity at
the boundary sphere. -/
theorem exists_discToPlane {ρ R : ℝ} (hρ : ρ < R) (hR : 0 < R) :
    ∃ P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞, P.source = ball 0 R ∧ P.target = univ ∧
      (∀ u, ‖u‖ ≤ ρ → P u = u) ∧
      (∃ s : ℝ → ℝ, (∀ r, 0 < s r) ∧ (∀ u, P u = s ‖u‖ • u) ∧
        StrictMonoOn (fun r => r * s r) (Ico 0 R)) ∧
      ∀ H : ℝ, ∃ η > 0, ∀ u : E, R - η < ‖u‖ → ‖u‖ < R → H < ‖P u‖ := by
  obtain ⟨ρ', hρ', hρ'0, hρ'R⟩ : ∃ ρ', ρ ≤ ρ' ∧ 0 < ρ' ∧ ρ' < R :=
    ⟨max ρ (R / 2), le_max_left _ _, lt_max_of_lt_right (half_pos hR),
      max_lt hρ (half_lt_self hR)⟩
  have hpq : ρ' ^ 2 < R ^ 2 := pow_lt_pow_left₀ hρ'R hρ'0.le two_ne_zero
  obtain ⟨g, hg, hm, h0, htop⟩ := exists_ramp hpq
  have hh : Tendsto (fun t => t * exp (g t)) (𝓝[<] (R ^ 2)) atTop :=
    Tendsto.pos_mul_atTop (pow_pos hR 2) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_exp_atTop.comp htop)
  have himg : (fun t => t * exp (g t)) '' Iio (R ^ 2) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨t, hty, ht⟩ := ((hh.eventually_ge_atTop y).and self_mem_nhdsWithin).exists
    have hs : min y 0 ∈ Iio (R ^ 2) := mem_Iio.2 ((min_le_right _ _).trans_lt (pow_pos hR 2))
    have hsy : min y 0 * exp (g (min y 0)) ≤ y := by
      rw [h0 _ ((min_le_right _ _).trans (sq_nonneg _)), exp_zero, mul_one]
      exact min_le_left _ _
    exact isPreconnected_Iio.intermediate_value hs ht
      (continuousOn_id.mul hg.continuousOn.rexp) ⟨hsy, hty⟩
  obtain ⟨P, hPs, hPt, hP, hmono⟩ := exists_radial_partialDiffeomorph (E := E) isOpen_Iio
    (convex_Iio _) isOpen_univ hg hm (fun t _ ht => by
      filter_upwards [Iio_mem_nhds (ht.trans_lt (pow_pos hρ'0 2))] with s hs
      exact h0 s hs.le) himg
  refine ⟨P, ?_, by rw [hPt]; rfl, fun u hu => ?_,
    ⟨fun r => exp (g (r ^ 2) / 2), fun r => exp_pos _, hP,
      hmono.mono fun r hr => ⟨hr.1, mem_Iio.2 (pow_lt_pow_left₀ hr.2 hr.1 two_ne_zero)⟩⟩,
    fun H => ?_⟩
  · rw [hPs]
    ext u
    simp [pow_lt_pow_iff_left₀ (norm_nonneg u) hR.le two_ne_zero]
  · rw [hP, h0 _ (pow_le_pow_left₀ (norm_nonneg u) (hu.trans hρ') 2), zero_div, exp_zero,
      one_smul]
  · have hev : ∀ᶠ r in 𝓝[<] R, H ^ 2 < r ^ 2 * exp (g (r ^ 2)) := by
      refine (hh.comp (tendsto_nhdsWithin_iff.2
        ⟨((continuous_pow 2).tendsto R).mono_left nhdsWithin_le_nhds, ?_⟩)).eventually_gt_atTop _
      filter_upwards [Ioo_mem_nhdsLT hR] with r hr
        using mem_Iio.2 (pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero)
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    refine ⟨R - l, sub_pos.2 hl, fun u hu hu' => ?_⟩
    have h2 : H ^ 2 < ‖u‖ ^ 2 * exp (g (‖u‖ ^ 2)) := hl' ⟨by linarith, hu'⟩
    rw [hP]
    rw [← norm_exp_smul_sq g u] at h2
    exact (le_abs_self H).trans_lt (abs_lt_of_sq_lt_sq h2 (norm_nonneg _))

/-- The open annulus `a < ‖u‖ < b` is carried radially, with strictly increasing profile, onto
the punctured space by a diffeomorphism which is the identity for `ρ₁ ≤ ‖u‖ ≤ ρ₂`, tends to the
origin at the inner sphere and to infinity at the outer one. -/
theorem exists_annulusToPlane {a ρ₁ ρ₂ b : ℝ} (ha : 0 < a) (h₁ : a < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂)
    (h₂ : ρ₂ < b) :
    ∃ P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      P.source = {u | a < ‖u‖ ∧ ‖u‖ < b} ∧ P.target = {0}ᶜ ∧
      (∀ u, ρ₁ ≤ ‖u‖ → ‖u‖ ≤ ρ₂ → P u = u) ∧
      (∃ s : ℝ → ℝ, (∀ r, 0 < s r) ∧ (∀ u, P u = s ‖u‖ • u) ∧
        StrictMonoOn (fun r => r * s r) (Ioo a b)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ u : E, a < ‖u‖ → ‖u‖ < a + η → ‖P u‖ < ε) ∧
      ∀ H : ℝ, ∃ η > 0, ∀ u : E, b - η < ‖u‖ → ‖u‖ < b → H < ‖P u‖ := by
  have hρ₁ : 0 < ρ₁ := ha.trans h₁
  have hb : 0 < b := hρ₁.trans (h₁₂.trans_lt h₂)
  have ha1 : a ^ 2 < ρ₁ ^ 2 := pow_lt_pow_left₀ h₁ ha.le two_ne_zero
  have h2b : ρ₂ ^ 2 < b ^ 2 := pow_lt_pow_left₀ h₂ (hρ₁.le.trans h₁₂) two_ne_zero
  have h12 : ρ₁ ^ 2 ≤ ρ₂ ^ 2 := pow_le_pow_left₀ hρ₁.le h₁₂ 2
  obtain ⟨G, hG, hGm, hG0, hGtop⟩ := exists_ramp h2b
  obtain ⟨F, hF, hFm, hF0, hFtop⟩ := exists_ramp (neg_lt_neg ha1)
  let g : ℝ → ℝ := fun t => G t - F (-t)
  have hneg : ∀ t ∈ Ioi (a ^ 2), -t ∈ Iio (-a ^ 2) := fun t ht => mem_Iio.2 (neg_lt_neg ht)
  have hg : ContDiffOn ℝ ∞ g (Ioo (a ^ 2) (b ^ 2)) :=
    (hG.mono Ioo_subset_Iio_self).sub
      (hF.comp contDiff_neg.contDiffOn fun t ht => hneg t ht.1)
  have hgm : MonotoneOn g (Ioo (a ^ 2) (b ^ 2)) := fun s hs t ht hst =>
    sub_le_sub (hGm hs.2 ht.2 hst) (hFm (hneg _ ht.1) (hneg _ hs.1) (neg_le_neg hst))
  have hg0 : ∀ t, ρ₁ ^ 2 ≤ t → t ≤ ρ₂ ^ 2 → g t = 0 := fun t ht ht' => by
    simp [g, hG0 t ht', hF0 (-t) (neg_le_neg ht)]
  have hgt : Tendsto g (𝓝[<] (b ^ 2)) atTop := by
    refine hGtop.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h2b] with t ht
    simp [g, hF0 (-t) (neg_le_neg (h12.trans ht.1.le))]
  have hgb : Tendsto g (𝓝[>] (a ^ 2)) atBot := by
    have h1 : Tendsto (fun t : ℝ => -t) (𝓝[>] (a ^ 2)) (𝓝[<] (-a ^ 2)) :=
      tendsto_neg_nhdsGT
    refine (tendsto_neg_atTop_atBot.comp (hFtop.comp h1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha1] with t ht
    simp [g, hG0 t (ht.2.le.trans h12)]
  have hh : Tendsto (fun t => t * exp (g t)) (𝓝[<] (b ^ 2)) atTop :=
    Tendsto.pos_mul_atTop (pow_pos hb 2) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_exp_atTop.comp hgt)
  have hl : Tendsto (fun t => t * exp (g t)) (𝓝[>] (a ^ 2)) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 (a ^ 2))).mono_left nhdsWithin_le_nhds).mul
      (tendsto_exp_atBot.comp hgb)
  have hab : a ^ 2 < b ^ 2 := ha1.trans_le h12 |>.trans h2b
  have himg : (fun t => t * exp (g t)) '' Ioo (a ^ 2) (b ^ 2) = Ioi 0 := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht =>
      mem_Ioi.2 (mul_pos ((pow_pos ha 2).trans ht.1) (exp_pos _))) fun y hy => ?_
    obtain ⟨t, hty, ht⟩ := ((hh.eventually_ge_atTop y).and (Ioo_mem_nhdsLT hab)).exists
    obtain ⟨s, hsy, hs⟩ :=
      ((hl.eventually (eventually_le_nhds (mem_Ioi.1 hy))).and (Ioo_mem_nhdsGT hab)).exists
    exact isPreconnected_Ioo.intermediate_value hs ht
      (continuousOn_id.mul hg.continuousOn.rexp) ⟨hsy, hty⟩
  obtain ⟨P, hPs, hPt, hP, hmono⟩ := exists_radial_partialDiffeomorph (E := E) isOpen_Ioo
    (convex_Ioo _ _) isOpen_Ioi hg hgm
    (fun t ht ht' => absurd ((pow_pos ha 2).trans ht.1) ht'.not_gt) himg
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] a) (𝓝[>] (a ^ 2)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨((continuous_pow 2).tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using pow_lt_pow_left₀ hr ha.le two_ne_zero
  have hsq' : Tendsto (fun r : ℝ => r ^ 2) (𝓝[<] b) (𝓝[<] (b ^ 2)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨((continuous_pow 2).tendsto b).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hb] with r hr
      using mem_Iio.2 (pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero)
  refine ⟨P, ?_, ?_, fun u hu hu' => ?_,
    ⟨fun r => exp (g (r ^ 2) / 2), fun r => exp_pos _, hP,
      hmono.mono fun r hr => ⟨(ha.trans hr.1).le, pow_lt_pow_left₀ hr.1 ha.le two_ne_zero,
        pow_lt_pow_left₀ hr.2 (ha.trans hr.1).le two_ne_zero⟩⟩, fun ε hε => ?_, fun H => ?_⟩
  · rw [hPs]
    ext u
    simp [pow_lt_pow_iff_left₀ ha.le (norm_nonneg u) two_ne_zero,
      pow_lt_pow_iff_left₀ (norm_nonneg u) hb.le two_ne_zero]
  · rw [hPt]
    ext u
    simp [sq_pos_iff]
  · rw [hP, hg0 _ (pow_le_pow_left₀ hρ₁.le hu 2) (pow_le_pow_left₀ (norm_nonneg u) hu' 2),
      zero_div, exp_zero, one_smul]
  · obtain ⟨l, hl', hlε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hl.comp hsq).eventually (eventually_lt_nhds (pow_pos hε 2)))
    refine ⟨l - a, sub_pos.2 hl', fun u hu hu' => ?_⟩
    have h3 : ‖u‖ ^ 2 * exp (g (‖u‖ ^ 2)) < ε ^ 2 := hlε ⟨hu, by linarith⟩
    rw [← norm_exp_smul_sq g u] at h3
    rw [hP]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h3
  · obtain ⟨l, hl', hlH⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      ((hh.comp hsq').eventually_gt_atTop (H ^ 2))
    refine ⟨b - l, sub_pos.2 hl', fun u hu hu' => ?_⟩
    have h3 : H ^ 2 < ‖u‖ ^ 2 * exp (g (‖u‖ ^ 2)) := hlH ⟨by linarith, hu'⟩
    rw [← norm_exp_smul_sq g u] at h3
    rw [hP]
    exact (le_abs_self H).trans_lt (abs_lt_of_sq_lt_sq h3 (norm_nonneg _))

end Radial

/-- An embedded disc is made affine on a smaller closed disc, with as small a factor as we
please, by a diffeomorphism of the plane which is the identity off the embedded disc. -/
theorem exists_planeCorrection {μ : ℂ → ℂ} {m : ℂ} {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hμ : ∀ x ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ ∞ μ x)
    (hinj : InjOn μ (ball 0 r₁)) (hd : ∀ x ∈ ball (0 : ℂ) r₁, Injective (fderiv ℝ μ x))
    (hm : HasDerivAt μ m 0) (hm0 : m ≠ 0) :
    ∃ (C' : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (k : ℂ), k ≠ 0 ∧ ‖k‖ * r₀ < η ∧
      (∀ y ∉ μ '' ball 0 r₁, C' y = y) ∧ ∀ x, ‖x‖ ≤ r₀ → C' (μ x) = μ 0 + k * x := by
  obtain ⟨P, hPs, hPt, hPid, -, -⟩ := exists_discToPlane (E := ℂ) hr (hr₀.trans hr)
  let ψ : ℂ → ℂ := P.symm
  have hψm : ∀ z, ψ z ∈ ball (0 : ℂ) r₁ := fun z => hPs ▸ P.map_target (hPt ▸ mem_univ z)
  have hPψ : ∀ z, P (ψ z) = z := fun z => P.right_inv (hPt ▸ mem_univ z)
  have hψid : ∀ x : ℂ, ‖x‖ ≤ r₀ → ψ x = x := fun x hx => by
    have h := P.left_inv (x := x) (hPs ▸ mem_ball_zero_iff.2 (hx.trans_lt hr))
    rwa [hPid x hx] at h
  have hψs : ContDiff ℝ ∞ ψ :=
    contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 (hPt ▸ P.contMDiffOn_invFun))
  -- the embedded disc as an embedded plane
  let q : ℂ → ℂ := fun z => μ (ψ z)
  have hqs : ∀ z, ContDiffAt ℝ ∞ q z := fun z => (hμ _ (hψm z)).comp z hψs.contDiffAt
  have hqinj : Injective q := fun z w h => by
    rw [← hPψ z, ← hPψ w, hinj (hψm z) (hψm w) h]
  have hql : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q := fun z => by
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ z) z := (hψs.differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt P (fderiv ℝ P (ψ z)) (ψ z) :=
      (mdifferentiableAt_iff_differentiableAt.1
        (P.mdifferentiableAt (by simp) (hPs ▸ hψm z))).hasFDerivAt
    have h3 : HasFDerivAt q ((fderiv ℝ μ (ψ z)).comp (fderiv ℝ ψ z)) z :=
      ((hμ _ (hψm z)).differentiableAt (by simp)).hasFDerivAt.comp z h1
    have h4 : (fderiv ℝ P (ψ z)).comp (fderiv ℝ ψ z) = ContinuousLinearMap.id ℝ ℂ :=
      (h2.comp z h1).unique ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall hPψ))
    have h5 : Injective ((fderiv ℝ μ (ψ z)).comp (fderiv ℝ ψ z)) :=
      (hd _ (hψm z)).comp fun v w h => by
        have h6 := congrArg (fderiv ℝ P (ψ z)) h
        simpa using (DFunLike.congr_fun h4 v).symm.trans (h6.trans (DFunLike.congr_fun h4 w))
    exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall hqs) h3 ⟨h5, (LinearMap.injective_iff_surjective
        (f := (((fderiv ℝ μ (ψ z)).comp (fderiv ℝ ψ z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))).1 h5⟩
  -- linearisation at the origin
  let A : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 m hm0)
  have hA : ∀ v, A v = m * v := fun v => rfl
  have hμd : HasFDerivAt (fun z => q z - μ 0) (A : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt μ (A : ℂ →L[ℝ] ℂ) 0 :=
      hm.complexToReal_fderiv.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hA])
    refine (h1.congr_of_eventuallyEq ?_).sub_const _
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr₀] with z hz
    show μ (ψ z) = μ z
    rw [hψid z (mem_closedBall_zero_iff.1 hz)]
  obtain ⟨G, κ, hκ, hGfix, -, hG, -⟩ :=
    SupportedLinearisation.exists_supported_linearisation (f := fun z => q z - μ 0) (A := A)
      (Eventually.of_forall fun z => (hqs z).sub contDiffAt_const)
      (by show μ (ψ 0) - μ 0 = 0; rw [hψid 0 (by simpa using hr₀.le), sub_self])
      hμd univ_mem hr₀ (lt_add_one r₀)
  obtain ⟨c, hc, hc1, hcη⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * (κ * ‖m‖ * r₀) < η := by
    have hM : 0 < κ * ‖m‖ * r₀ := by positivity
    refine ⟨min 1 (η / (2 * (κ * ‖m‖ * r₀))), lt_min one_pos (by positivity), min_le_left _ _,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le) ?_⟩
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
    linarith
  obtain ⟨S, -, -, hSc, hSfix⟩ :=
    SupportedLinearisation.exists_radial_shrink (E := ℂ) hc hc1 hr₀.le (lt_add_one r₀)
  obtain ⟨T, hTq, hT⟩ := Manifold.exists_diffeomorph_comp_eq hqinj hql
    (isCompact_closedBall (0 : ℂ) (r₀ + 1)) (S.trans G) fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      show G (S z) = z
      rw [hSfix z hz.le, hGfix z hz.le]
  refine ⟨T, (κ * c : ℝ) * m, mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hm0, ?_,
    fun y hy => hT y fun ⟨z, hz⟩ => hy ⟨ψ z, hψm z, hz⟩, fun x hx => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hκ hc)]
    calc κ * c * ‖m‖ * r₀ = c * (κ * ‖m‖ * r₀) := by ring
      _ < η := hcη
  · have e : q x = μ x := congrArg μ (hψid x hx)
    rw [← e, hTq]
    show q (G (S x)) = _
    have hcx : ‖c • x‖ ≤ r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_of_le_one_left (norm_nonneg x) hc1).trans hx
    rw [hSc x hx, ← sub_add_cancel (q (G (c • x))) (μ 0), (hG _ hcx).2.2, hA,
      Complex.real_smul, Complex.real_smul]
    push_cast
    ring

end PlanarNormalisation

end
