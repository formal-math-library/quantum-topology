import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic
import Canon.Lemmas.Planar.NetworkUnion
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Crossing

/-!
# Charts of the boxes of a planar network

The strings of a planar network end at the marked points of the boxes, where they cross the edges.
Every box has a chart in which the strings near the box are straight: they run on the rays from the
centre of the standard box.

## Main results

* `Checks.BoxTangle.exists_push`: a large disc is pushed into a neighbourhood of a rectangle.
* `Checks.BoxTangle.exists_rays`: strings that leave a rectangle become rays.
* `Checks.BoxTangle.inner`: the chart of a box.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-! ### Pushing along rays -/

/-- A map of the plane along the rays from the origin is a diffeomorphism if its factor does not
decrease along the rays. -/
theorem exists_isOrientedDiffeo_radial {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hq0 : ∀ z, 0 < q z)
    (hmono : ∀ z, Monotone fun u : ℝ => q (Real.exp u * z)) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ ∀ z, φ z = q z * z := by
  have hle : ∀ (z : ℂ) {s : ℝ}, 1 ≤ s → q z ≤ q (s * z) := fun z s hs => by
    simpa [Real.exp_log (one_pos.trans_le hs)] using hmono z (Real.log_nonneg hs)
  refine exists_isOrientedDiffeo_of_bijective ((Complex.ofRealCLM.contDiff.comp hq).mul contDiff_id)
    ⟨fun z w h => ?_, fun w => ?_⟩ fun z => ?_
  · have key : ∀ z w : ℂ, (q z : ℂ) * z = q w * w → q z ≤ q w := by
      intro z w h
      by_contra! hlt
      have h1 : ((q z / q w : ℝ) : ℂ) * z = w := by
        have := (Complex.ofReal_ne_zero.2 (hq0 w).ne')
        push_cast
        field_simp
        linear_combination h
      exact absurd (h1 ▸ hle z ((one_le_div (hq0 w)).2 hlt.le)) (not_le.2 hlt)
    have h1 : q z = q w := le_antisymm (key z w h) (key w z h.symm)
    have h2 : (q w : ℂ) * z = q w * w := by simpa only [h1] using h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hq0 w).ne') h2
  · have hc : Continuous fun t : ℝ => q (t * w) * t :=
      (hq.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_id
    have h1 : 1 ≤ max 1 (q w)⁻¹ := le_max_left _ _
    have h2 := mul_le_mul (hle w h1) (le_max_right 1 (q w)⁻¹) (inv_nonneg.2 (hq0 w).le) (hq0 _).le
    rw [mul_inv_cancel₀ (hq0 w).ne'] at h2
    obtain ⟨t, -, ht : q (t * w) * t = 1⟩ := intermediate_value_Icc (zero_le_one.trans h1)
      hc.continuousOn ⟨by simp, h2⟩
    refine ⟨t * w, ?_⟩
    change (q (t * w) : ℂ) * (t * w) = w
    rw [← mul_assoc, ← Complex.ofReal_mul, ht, Complex.ofReal_one, one_mul]
  · have hd : HasFDerivAt (fun z => (q z : ℂ) * z)
        (q z • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ q z).smulRight z) z :=
      (hq.differentiable (by simp) z).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) z)
    have h1 : 0 ≤ fderiv ℝ q z z := by
      have h2 : HasDerivAt (fun u : ℝ => (Real.exp u : ℂ) * z) z 0 := by
        simpa using (Real.hasDerivAt_exp 0).ofReal_comp.mul_const z
      have h3 := (hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h2
      rw [Real.exp_zero, Complex.ofReal_one, one_mul] at h3
      exact h3.nonneg_of_monotone (hmono z)
    have h2 : fderiv ℝ q z z = z.re * fderiv ℝ q z 1 + z.im * fderiv ℝ q z Complex.I := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, Complex.real_smul,
        Complex.real_smul, mul_one, Complex.re_add_im]
    rw [h2] at h1
    refine (mul_pos (hq0 z) (add_pos_of_pos_of_nonneg (hq0 z) h1)).trans_eq ?_
    rw [hd.fderiv, det_complex]
    simp
    ring

/-- **A large disc is pushed into a neighbourhood of a rectangle.** The points move along the rays
from the centre of the rectangle, and the points of the rectangle do not move. -/
theorem exists_push {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {U : Set ℂ} (hU : IsOpen U)
    (hrU : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ h → z ∈ U) (R : ℝ) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ (∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ h → φ z = z) ∧
      φ '' closedBall 0 R ⊆ U ∧ ∀ z, ∃ t : ℝ, 0 < t ∧ φ z = t * z := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℝ, ∀ z, f z = expNegInvGlue (z.re ^ 2 - r ^ 2) +
      expNegInvGlue (z.im ^ 2 - h ^ 2) := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    rw [hf]
    exact add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  have hfs : ContDiff ℝ ∞ f := by
    rw [funext hf]
    exact (expNegInvGlue.contDiff.comp ((Complex.reCLM.contDiff.pow 2).sub contDiff_const)).add
      (expNegInvGlue.contDiff.comp ((Complex.imCLM.contDiff.pow 2).sub contDiff_const))
  have hfz : ∀ z, f z = 0 ↔ |z.re| ≤ r ∧ |z.im| ≤ h := fun z => by
    rw [hf, add_eq_zero_iff_of_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _),
      expNegInvGlue.zero_iff_nonpos, expNegInvGlue.zero_iff_nonpos, sub_nonpos, sub_nonpos,
      sq_le_sq, sq_le_sq, abs_of_pos hr, abs_of_pos hh]
  obtain ⟨δ, hδ, hδf⟩ := ((isCompact_closedBall (0 : ℂ) R).diff hU).exists_forall_le'
    (f := fun z => f z * ‖z‖) (hfs.continuous.mul continuous_norm).continuousOn (a := 0)
    (fun z hz => mul_pos ((hf0 z).lt_of_ne' fun h0 => hz.2 (and_imp.2 (hrU z) ((hfz z).1 h0)))
      (norm_pos_iff.2 fun h0 => hz.2 (h0 ▸ hrU 0 (by simpa using hr.le) (by simpa using hh.le))))
  obtain ⟨E, hE, hEz⟩ := exists_isOrientedDiffeo_radial (q := fun z => 1 + |R| / δ * f z)
    (contDiff_const.add (contDiff_const.mul hfs)) (fun z => by have := hf0 z; positivity)
    (fun z u v huv => by
      have h1 : ∀ x : ℝ, (Real.exp u * x) ^ 2 ≤ (Real.exp v * x) ^ 2 := fun x => by
        rw [mul_pow, mul_pow]
        gcongr
      have h2 : f (Real.exp u * z) ≤ f (Real.exp v * z) := by
        rw [hf, hf]
        simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        exact add_le_add (expNegInvGlue.monotone (sub_le_sub_right (h1 _) _))
          (expNegInvGlue.monotone (sub_le_sub_right (h1 _) _))
      simp only
      gcongr)
  refine ⟨E.symm, isOrientedDiffeo_iff.2 (isOrientedDiffeo_iff.1 hE).symm, fun z hz hz' => ?_, ?_,
    fun z => ?_⟩
  · rw [E.symm_apply_eq, hEz, (hfz z).2 ⟨hz, hz'⟩]
    simp
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := E.surjective z
    rw [E.symm_apply_apply]
    by_contra hwU
    have h1 : ‖E w‖ = ‖w‖ + |R| / δ * (f w * ‖w‖) := by
      have := hf0 w
      rw [hEz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    rw [mem_closedBall_zero_iff, h1] at hz
    have h2 : 0 ≤ |R| / δ * (f w * ‖w‖) := by
      have := hf0 w
      positivity
    have h3 := mul_le_mul_of_nonneg_left (hδf w ⟨mem_closedBall_zero_iff.2 (by linarith), hwU⟩)
      (show 0 ≤ |R| / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at h3
    have h4 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hwU (h0 ▸ hrU 0 (by simpa using hr.le)
      (by simpa using hh.le))
    linarith [le_abs_self R]
  · obtain ⟨w, rfl⟩ := E.surjective z
    have h1 : 0 < 1 + |R| / δ * f w := by have := hf0 w; positivity
    refine ⟨(1 + |R| / δ * f w)⁻¹, inv_pos.2 h1, ?_⟩
    rw [E.symm_apply_apply, hEz, Complex.ofReal_inv,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 h1.ne')]

/-! ### Straight strings -/

/-- A slide which carries the rays through finitely many points of the heights `h` and `-h` onto
given graphs near these points. -/
theorem exists_isSlide_rays {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {P : Set ℂ} (hP : P.Finite)
    (hPr : ∀ p ∈ P, |p.re| < r) (hPh : ∀ p ∈ P, |p.im| = h) {g : ℂ → ℝ → ℝ}
    (hg : ∀ p ∈ P, ContDiff ℝ ∞ (g p)) (hgp : ∀ p ∈ P, g p p.im = p.re) :
    ∃ F : ℂ → ℝ, IsSlide r F ∧ ∀ p ∈ P, ∀ᶠ z in 𝓝 p,
      F z = z.re + (g p z.im - z.im / p.im * p.re) := by
  have key : ∀ y ≠ 0, ∃ F : ℂ → ℝ, IsSlide r F ∧ ∀ p ∈ P, p.im = y → ∀ᶠ z in 𝓝 p,
      F z = z.re + (g p z.im - z.im / p.im * p.re) := by
    intro y hy
    obtain ⟨A, hA⟩ : ∃ A : Finset ℝ, ∀ a, a ∈ A ↔ (⟨a, y⟩ : ℂ) ∈ P :=
      ⟨(hP.preimage (f := fun a : ℝ => (⟨a, y⟩ : ℂ))
        fun a _ b _ hab => congrArg Complex.re hab).toFinset, fun a => by simp⟩
    have hμ : ∀ a ∈ A, ContDiff ℝ ∞ fun z : ℂ => z.re + (g ⟨a, y⟩ z.im - z.im / y * a) :=
      fun a ha => Complex.reCLM.contDiff.add (((hg _ ((hA a).1 ha)).comp Complex.imCLM.contDiff).sub
        ((Complex.imCLM.contDiff.div_const y).mul contDiff_const))
    have hμa : ∀ a ∈ A, a + (g ⟨a, y⟩ y - y / y * a) = a := fun a ha => by
      rw [hgp _ ((hA a).1 ha), div_self hy]
      ring
    obtain ⟨F, hF, hFA⟩ := exists_isSlide_germs (y₀ := y) hr A
      (fun a z => z.re + (g ⟨a, y⟩ z.im - z.im / y * a)) (fun a ha => hPr _ ((hA a).1 ha)) hμ
      (fun a ha z => by
        have h1 := hasDerivAt_mk_left ((hμ a ha).differentiable (by simp)) z.re z.im
        have h2 : HasDerivAt (fun x : ℝ => x + (g ⟨a, y⟩ z.im - z.im / y * a)) 1 z.re :=
          (hasDerivAt_id' _).add_const _
        exact one_pos.trans_eq (h2.unique h1))
      (fun a ha => by
        simp only [hμa a ha]
        exact hPr _ ((hA a).1 ha))
      (fun a ha b hb hab => by
        simp only [hμa a ha, hμa b hb]
        exact hab)
    refine ⟨F, hF, ?_⟩
    rintro ⟨a, _⟩ hp rfl
    exact hFA a ((hA a).2 hp)
  obtain ⟨F, hF, hFP⟩ := key h hh.ne'
  obtain ⟨G, hG, hGP⟩ := key (-h) (neg_ne_zero.2 hh.ne')
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, ∀ y, χ y = Real.smoothTransition (y / h + 1 / 2) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨mix χ G F, hG.mix hF ?_ (fun y => hχ y ▸ Real.smoothTransition.nonneg _)
    fun y => hχ y ▸ Real.smoothTransition.le_one _, fun p hp => ?_⟩
  · rw [funext hχ]
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.div_const h).add contDiff_const)
  have hc : Tendsto (fun z : ℂ => z.im / h + 1 / 2) (𝓝 p) (𝓝 (p.im / h + 1 / 2)) :=
    ((Complex.continuous_im.div_const h).add continuous_const).tendsto p
  rcases (abs_eq hh.le).1 (hPh p hp) with h1 | h1
  · rw [h1, div_self hh.ne'] at hc
    filter_upwards [hFP p hp h1, hc.eventually (lt_mem_nhds (show 1 < 1 + 1 / 2 by norm_num))]
      with z hz hz'
    rw [mix_of_eq_one ((hχ _).trans (Real.smoothTransition.one_of_one_le hz'.le)), hz]
  · rw [h1, neg_div, div_self hh.ne'] at hc
    filter_upwards [hGP p hp h1, hc.eventually (gt_mem_nhds (show -1 + 1 / 2 < 0 by norm_num))]
      with z hz hz'
    rw [mix_of_eq_zero ((hχ _).trans (Real.smoothTransition.zero_of_nonpos hz'.le)), hz]

/-- **Strings that leave a rectangle through its upper and lower edge become rays.** No point moves
up or down, and the ends of the strings do not move. -/
theorem exists_rays {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {K P : Set ℂ} (hK : IsClosed K)
    (hP : P.Finite) (hPr : ∀ p ∈ P, |p.re| < r) (hPh : ∀ p ∈ P, |p.im| = h)
    (hKP : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ h → (z ∈ K ↔ z ∈ P))
    (hg : ∀ p ∈ P, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g p.im = p.re ∧
      ∀ᶠ z in 𝓝 p, h ≤ |z.im| → (z ∈ K ↔ z.re = g z.im)) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ (∀ z, (φ z).im = z.im) ∧ (∀ z, |(φ z).re| ≤ r ↔ |z.re| ≤ r) ∧
      (∀ p ∈ P, φ p = p) ∧ ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ h →
        ∀ᶠ w in 𝓝 z, (φ w ∈ K ↔ ∃ p ∈ P, ∃ t : ℝ, 1 ≤ t ∧ w = t * p) := by
  choose! g hgs hgp hgK using hg
  obtain ⟨F, hF, hFP⟩ := exists_isSlide_rays hr hh hP hPr hPh hgs hgp
  obtain ⟨φ, hφ, hφF⟩ := hF.exists_isOrientedDiffeo
  have hp0 : ∀ p ∈ P, p.im ≠ 0 := fun p hp => abs_pos.1 (hh.trans_eq (hPh p hp).symm)
  have hφP : ∀ p ∈ P, φ p = p := fun p hp => by
    rw [hφF, (hFP p hp).self_of_nhds, hgp p hp, div_self (hp0 p hp)]
    exact Complex.ext (by simp) rfl
  have hφr : ∀ z, |(φ z).re| ≤ r ↔ |z.re| ≤ r := fun z => by
    have h1 := (hF.strictMono z.im).le_iff_le (a := -r) (b := z.re)
    have h2 := (hF.strictMono z.im).le_iff_le (a := z.re) (b := r)
    rw [hF.eq_re ⟨-r, z.im⟩ (by simp [le_abs_self])] at h1
    rw [hF.eq_re ⟨r, z.im⟩ (le_abs_self r)] at h2
    rw [hφF, abs_le, abs_le]
    exact and_congr h1 h2
  refine ⟨φ, hφ, fun z => by rw [hφF], hφr, hφP, fun z hzr hzh => ?_⟩
  have him : ∀ p ∈ P, ∀ t : ℝ, 1 ≤ t → |(t * p : ℂ).im| = t * h := fun p hp t ht => by
    rw [Complex.im_ofReal_mul, abs_mul, hPh p hp, abs_of_pos (one_pos.trans_le ht)]
  -- near the given point no ray passes that starts elsewhere
  have hrays : ∀ᶠ w in 𝓝 z, ∀ p ∈ P, p ≠ z → ∀ t : ℝ, 1 ≤ t → w ≠ t * p := by
    refine hP.eventually_all.2 fun p hp => ?_
    by_cases hpz : p = z
    · exact Eventually.of_forall fun w h => absurd hpz h
    have h1 := (isClosedMap_smul_left (𝕜 := ℝ) p _ isClosed_Ici).isOpen_compl.mem_nhds
      (x := z) (by
        rintro ⟨t, ht : 1 ≤ t, rfl⟩
        refine hpz ?_
        change |(t * p : ℂ).im| ≤ h at hzh
        rw [him p hp t ht] at hzh
        have : t = 1 := by nlinarith
        simp [this])
    filter_upwards [h1] with w hw _ t ht hwt
    exact hw ⟨t, ht, hwt.symm⟩
  by_cases hz : z ∈ P
  · have h1 : ∀ᶠ w in 𝓝 z, |w.re| ≤ r :=
      ((continuous_abs.comp Complex.continuous_re).continuousAt.eventually
        (gt_mem_nhds (hPr z hz))).mono fun w hw => le_of_lt hw
    have h2 : ∀ᶠ w in 𝓝 z, 0 < w.im / z.im :=
      (Complex.continuous_im.div_const z.im).continuousAt.eventually
        (lt_mem_nhds (by simp [hp0 z hz]))
    filter_upwards [hrays, (φ.continuous.tendsto' z z (hφP z hz)).eventually (hgK z hz),
      hFP z hz, h1, h2] with w h1 h2 h3 h4 h5
    have h6 : φ w = ⟨F w, w.im⟩ := hφF w
    by_cases hw : h ≤ |w.im|
    · rw [h2 (by rwa [h6]), h6, h3]
      constructor
      · intro h7
        refine ⟨z, hz, w.im / z.im, ?_, Complex.ext ?_ ?_⟩
        · rw [← abs_of_pos h5, abs_div, hPh z hz]
          exact (one_le_div hh).2 hw
        · rw [Complex.re_ofReal_mul]
          linarith
        · rw [Complex.im_ofReal_mul, div_mul_cancel₀ _ (hp0 z hz)]
      · rintro ⟨p, hp, t, ht, rfl⟩
        obtain rfl : p = z := by_contra fun h7 => h1 p hp h7 t ht rfl
        rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_div_cancel_right₀ _ (hp0 p hp)]
        ring
    · refine iff_of_false (fun h7 => hw ?_) ?_
      · rw [hKP (φ w) ((hφr w).2 h4) (by rw [h6]; exact (not_le.1 hw).le)] at h7
        have h8 := hPh _ h7
        rw [h6] at h8
        exact h8.ge
      · rintro ⟨p, hp, t, ht, rfl⟩
        rw [him p hp t ht] at hw
        exact hw (le_mul_of_one_le_left hh.le ht)
  · have h1 : φ z ∉ K := fun h1 => by
      have h2 := (hKP (φ z) ((hφr z).2 hzr) (by rwa [hφF])).1 h1
      exact hz (φ.injective (hφP _ h2) ▸ h2)
    filter_upwards [hrays, (hK.isOpen_compl.preimage φ.continuous).mem_nhds h1] with w h2 h3
    refine iff_of_false h3 ?_
    rintro ⟨p, hp, t, ht, hw⟩
    exact h2 p hp (fun h4 => hz (h4 ▸ hp)) t ht hw

/-! ### Strings near their ends -/

/-- **A string near its end.** If a string starts at the height `h` or `-h`, not horizontally, and
does not come nearer to the real axis, it is the graph of a function of the height. -/
theorem exists_graph {k : ℝ → ℂ} {K : Set ℂ} {h : ℝ} (hk : ContDiff ℝ ∞ k) (hd : (deriv k 0).im ≠ 0)
    (hh : 0 < h) (hk0 : |(k 0).im| = h) (hside : ∀ᶠ t in 𝓝[≥] 0, h ≤ |(k t).im|)
    (hK : map k (𝓝[≥] 0) = 𝓝[K] (k 0)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g (k 0).im = (k 0).re ∧
      ∀ᶠ z in 𝓝 (k 0), h ≤ |z.im| → (z ∈ K ↔ z.re = g z.im) := by
  have hy : ContDiff ℝ ∞ fun t => (k t).im := Complex.imCLM.contDiff.comp hk
  have hyd : HasDerivAt (fun t => (k t).im) (deriv k 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hk.differentiable (by simp) 0).hasDerivAt
  obtain ⟨g, hg, hgk⟩ := exists_comp_eventuallyEq hy (Complex.reCLM.contDiff.comp hk)
    (hyd.deriv.symm ▸ hd)
  -- the side of the string
  have habs : ∀ y : ℝ, h ≤ |y| ↔ 0 ≤ y ^ 2 - h ^ 2 := fun y => by
    rw [sub_nonneg, sq_le_sq, abs_of_pos hh]
  have hf : HasDerivAt (fun t => (k t).im ^ 2 - h ^ 2) (2 * (k 0).im * (deriv k 0).im) 0 := by
    simpa using (hyd.pow 2).sub_const (h ^ 2)
  have hf0 : (k 0).im ^ 2 - h ^ 2 = 0 := by rw [← sq_abs, hk0, sub_self]
  have hs : ∀ᶠ t in 𝓝 0, h ≤ |(k t).im| ↔ 0 ≤ t := by
    have hc : 2 * (k 0).im * (deriv k 0).im ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (abs_pos.1 (hk0 ▸ hh))) hd
    rcases hc.lt_or_gt with hc | hc
    · have h1 := eventually_nhdsWithin_sign_eq_of_deriv_neg (hf.deriv.trans_lt hc) hf0
      obtain ⟨t, ⟨h2, h3⟩, ht : 0 < t⟩ := (((h1.filter_mono nhdsWithin_le_nhds).and
        (hside.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self))).and self_mem_nhdsWithin).exists
      rw [habs, ← sign_nonneg_iff, h2, sign_nonneg_iff, zero_sub, neg_nonneg] at h3
      exact absurd h3 (not_le.2 ht)
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (hc.trans_eq hf.deriv.symm) hf0]
        with t ht
      rw [habs, ← sign_nonneg_iff, ht, sub_zero, sign_nonneg_iff]
  have h1 : ∀ᶠ z in 𝓝[K] (k 0), z.re = g z.im := by
    rw [← hK, eventually_map]
    exact (hgk.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.symm
  have h2 : ∀ᶠ t in 𝓝[≥] 0, k t ∈ K := by
    rw [← eventually_map (m := k) (P := (· ∈ K)), hK]
    exact self_mem_nhdsWithin
  have h3 : ∀ᶠ y in 𝓝 (k 0).im, h ≤ |y| → (⟨g y, y⟩ : ℂ) ∈ K := by
    rw [← (hy.hasStrictDerivAt (by simp)).map_nhds_eq (hyd.deriv.symm ▸ hd), eventually_map]
    filter_upwards [hgk, hs, eventually_nhdsWithin_iff.1 h2] with t h3 h4 h5 h6
    rw [h3]
    exact h5 (h4.1 h6)
  refine ⟨g, hg, hgk.self_of_nhds, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 h1, Complex.continuous_im.continuousAt.eventually h3]
    with z h4 h5 hz
  exact ⟨h4, fun h6 => (Complex.ext h6 rfl : z = ⟨g z.im, z.im⟩) ▸ h5 hz⟩

/-- An arc of a system of curves, seen from one of its end points. -/
theorem exists_arc (C : CurveSystem) (x : Fin C.m × Bool) :
    ∃ k : ℝ → ℂ, ContDiff ℝ ∞ k ∧ k 0 = C.endpoint x ∧
      (∃ c : ℝ, c ≠ 0 ∧ deriv k 0 = c • deriv (C.curve (.inl x.1)) (bif x.2 then 1 else 0)) ∧
      map k (𝓝[≥] 0) = 𝓝[C.support] (C.endpoint x) := by
  obtain ⟨a, b⟩ := x
  have hC := C.smooth (.inl a)
  cases b
  · refine ⟨_, hC, rfl, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, ?_⟩
    rw [← nhdsWithin_Icc_eq_nhdsGE one_pos]
    exact map_nhdsWithin_arc C a (left_mem_Icc.2 zero_le_one)
  · refine ⟨fun t => C.curve (.inl a) (1 - t), hC.comp (contDiff_const.sub contDiff_id), ?_,
      ⟨-1, by norm_num, ?_⟩, ?_⟩
    · exact congrArg (C.curve (.inl a)) (sub_zero 1)
    · rw [deriv_comp_const_sub, sub_zero, neg_one_smul]
      rfl
    · have h1 : map (fun t : ℝ => 1 - t) (𝓝[≥] 0) = 𝓝[≤] 1 := by
        simpa using (Homeomorph.subLeft (1 : ℝ)).isEmbedding.map_nhdsWithin_eq (Ici 0) 0
      rw [← nhdsWithin_Icc_eq_nhdsLE one_pos] at h1
      have h2 := map_nhdsWithin_arc C a (right_mem_Icc.2 zero_le_one)
      rw [← h1, map_map] at h2
      exact h2

/-! ### The box seen from its centre -/

/-- The standard box is symmetric about its centre. -/
theorem add_centre_mem_standardBox {m : ℕ} {z : ℂ} :
    z + centre m ∈ standardBox m ↔ |z.re| ≤ ((m : ℝ) + 1) / 2 ∧ |z.im| ≤ 1 / 2 := by
  change (0 ≤ z.re + ((m : ℝ) + 1) / 2 ∧ z.re + ((m : ℝ) + 1) / 2 ≤ m + 1) ∧
    (0 ≤ z.im + 1 / 2 ∧ z.im + 1 / 2 ≤ 1) ↔ _
  rw [abs_le, abs_le]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The interior of the standard box. -/
theorem add_centre_mem_interior {m : ℕ} {z : ℂ} :
    z + centre m ∈ interior (standardBox m) ↔ |z.re| < ((m : ℝ) + 1) / 2 ∧ |z.im| < 1 / 2 := by
  rw [show standardBox m = Icc 0 ((m : ℝ) + 1) ×ℂ Icc 0 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc]
  change (0 < z.re + ((m : ℝ) + 1) / 2 ∧ z.re + ((m : ℝ) + 1) / 2 < m + 1) ∧
    (0 < z.im + 1 / 2 ∧ z.im + 1 / 2 < 1) ↔ _
  rw [abs_lt, abs_lt]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The marked points of a standard box are not corners. -/
theorem abs_re_mark {m : ℕ} (j : Fin (2 * m)) :
    |(standardBoxMark m j - centre m).re| < ((m : ℝ) + 1) / 2 := by
  have hj := j.2
  rw [standardBoxMark, abs_lt]
  split_ifs with h
  · have h1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    constructor <;> simp [centre] <;> linarith
  · have h1 : (((2 * m - j : ℕ) : ℝ)) ≤ m := by exact_mod_cast (by omega : 2 * m - j ≤ m)
    have h2 : (1 : ℝ) ≤ ((2 * m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m - j)
    constructor <;> simp only [Complex.sub_re, centre] <;> linarith

/-- The marked points of a standard box lie on its upper and lower edge. -/
theorem abs_im_mark {m : ℕ} (j : Fin (2 * m)) : |(standardBoxMark m j - centre m).im| = 1 / 2 := by
  rw [standardBoxMark]
  split_ifs <;> norm_num [centre]

/-- The strings meet a box in its marked points. -/
theorem chart_mem_support (N : PlanarNetwork) {i : Fin N.b} {z : ℂ}
    (hz : z ∈ standardBox (N.size i)) :
    N.chart i z ∈ N.curves.support ↔ z ∈ range (standardBoxMark (N.size i)) := by
  constructor
  · intro h
    have h1 : N.chart i z ∈ range N.curves.endpoint := by
      by_contra h1
      exact disjoint_left.1 N.interior ⟨h, h1⟩ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩)
    obtain ⟨x, hx⟩ := h1
    obtain ⟨i', j, hj⟩ := N.ends.mapsTo (mem_univ x)
    rw [hx] at hj
    obtain rfl : i' = i := by
      by_contra h2
      exact disjoint_left.1 (N.disjoint h2) (mem_image_of_mem _ (standardBoxMark_mem _ j))
        (hj ▸ mem_image_of_mem _ hz)
    exact ⟨j, (N.chart i').injective hj⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨x, -, hx⟩ := N.ends.surjOn ⟨i, j, rfl⟩
    exact hx ▸ N.curves.endpoint_mem_support x

/-- Seen from the centre of a box, the string that ends at a marked point of the box is near this
point the graph of a function of the height. -/
theorem exists_graph_mark (N : PlanarNetwork) {i : Fin N.b} {d : ℂ ≃ₜ ℂ}
    (hd : ∀ z, d z = N.chart i (z + centre (N.size i))) (j : Fin (2 * N.size i)) {p : ℂ}
    (hp : p = standardBoxMark _ j - centre (N.size i)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g p.im = p.re ∧ ∀ᶠ z in 𝓝 p, 1 / 2 ≤ |z.im| →
      (d z ∈ N.curves.support ↔ z.re = g z.im) := by
  have hdp : d p = N.chart i (standardBoxMark _ j) := by rw [hd, hp, sub_add_cancel]
  have hsymm : ∀ w, d.symm w = (N.chart i).symm w - centre (N.size i) := fun w => by
    rw [d.symm_apply_eq, hd, sub_add_cancel, (N.chart i).apply_symm_apply]
  obtain ⟨x, -, hx⟩ := N.ends.surjOn ⟨i, j, rfl⟩
  obtain ⟨k, hk, hk0, ⟨c, hc, hkd⟩, hkm⟩ := exists_arc N.curves x
  have hk0' : d.symm (k 0) = p := by rw [hk0, hx, ← hdp, d.symm_apply_apply]
  have hs := (N.chart_diffeo i).2.1
  rw [← hk0']
  refine exists_graph (K := d ⁻¹' N.curves.support) (k := fun t => d.symm (k t)) ?_ ?_ one_half_pos
    ?_ ?_ ?_
  · simp only [hsymm]
    exact (hs.comp hk).sub contDiff_const
  · have h1 : HasDerivAt (fun t => d.symm (k t))
        (fderiv ℝ (N.chart i).symm (N.curves.endpoint x) (deriv k 0)) 0 := by
      simp only [hsymm, ← hk0]
      exact ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
        (hk.differentiable (by simp) 0).hasDerivAt).sub_const _
    rw [h1.deriv, hkd, map_smul, Complex.smul_im]
    exact mul_ne_zero hc (N.transversal x i j hx)
  · rw [hk0', hp, abs_im_mark]
  · have h1 : Tendsto (fun t => d.symm (k t)) (𝓝[≥] 0) (𝓝 p) :=
      ((d.symm.continuous.comp hk.continuous).tendsto' 0 p hk0').mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[≥] 0, k t ∈ N.curves.support := by
      rw [← eventually_map (m := k) (P := (· ∈ N.curves.support)), hkm]
      exact self_mem_nhdsWithin
    have h3 : ∀ᶠ z in 𝓝 p, |z.re| < ((N.size i : ℝ) + 1) / 2 :=
      (continuous_abs.comp Complex.continuous_re).continuousAt.eventually
        (gt_mem_nhds (hp ▸ abs_re_mark j))
    filter_upwards [h2, h1.eventually h3] with t h2 h3
    by_contra! h4
    rw [← d.apply_symm_apply (k t), hd, chart_mem_support N
      (add_centre_mem_standardBox.2 ⟨h3.le, h4.le⟩)] at h2
    obtain ⟨j', hj'⟩ := h2
    rw [eq_sub_of_add_eq hj'.symm, abs_im_mark] at h4
    exact lt_irrefl _ h4
  · have h1 := congrArg (map d.symm) hkm
    rw [map_map, d.symm.isEmbedding.map_nhdsWithin_eq, d.symm.image_eq_preimage_symm, d.symm_symm,
      ← hk0] at h1
    exact h1

/-- **Every box has a chart in which the strings near the box are spokes.** The radius `R` is
arbitrarily large, and `U` is any neighbourhood of the box. -/
theorem inner (N : PlanarNetwork) (i : Fin N.b) {U : Set ℂ} (hU : IsOpen U)
    (hiU : N.chart i '' standardBox (N.size i) ⊆ U) (R : ℝ) :
    ∃ c : ℂ ≃ₜ ℂ, IsOrientedDiffeo c ∧
      c '' standardBox (N.size i) = N.chart i '' standardBox (N.size i) ∧
      (∀ j, c (standardBoxMark (N.size i) j) = N.chart i (standardBoxMark (N.size i) j)) ∧
      c '' closedBall (centre (N.size i)) R ⊆ U ∧
      ∀ z ∈ closedBall (centre (N.size i)) R, (c z ∈ N.curves.support ↔
        z ∈ spokes (N.size i) ∧ z ∉ interior (standardBox (N.size i))) := by
  have hr : 0 < ((N.size i : ℝ) + 1) / 2 := by positivity
  -- the chart seen from the centre of the box
  obtain ⟨T, hT, hTz⟩ : ∃ T : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo T ∧
      ∀ z, T z = z + centre (N.size i) :=
    ⟨_, PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 (centre _) one_pos, fun z => by
      rw [PlaneDiffeo.affineHomeomorph_apply, one_smul, sub_zero, add_comm]⟩
  obtain ⟨d, hd', hd⟩ : ∃ d : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo d ∧
      ∀ z, d z = N.chart i (z + centre (N.size i)) :=
    ⟨T.trans (N.chart i), hT.trans (isOrientedDiffeo_iff.1 (N.chart_diffeo i)), fun z => by
      rw [Homeomorph.trans_apply, hTz]⟩
  obtain ⟨φ, hφ, hφi, hφr, hφp, hφK⟩ := exists_rays hr one_half_pos
    (K := d ⁻¹' N.curves.support) (P := range fun j => standardBoxMark _ j - centre (N.size i))
    ((isCompact_support _).isClosed.preimage d.continuous) (finite_range _)
    (by rintro _ ⟨j, rfl⟩; exact abs_re_mark j) (by rintro _ ⟨j, rfl⟩; exact abs_im_mark j)
    (fun z h1 h2 => by
      rw [mem_preimage, hd, chart_mem_support N (add_centre_mem_standardBox.2 ⟨h1, h2⟩)]
      simp only [mem_range, sub_eq_iff_eq_add])
    (by rintro _ ⟨j, rfl⟩; exact exists_graph_mark N hd j rfl)
  obtain ⟨κ, hκ, hκ0, hκV, hκr⟩ := exists_push hr one_half_pos
    (U := {z | d (φ z) ∈ U} ∩ interior {z | φ z ∈ d ⁻¹' N.curves.support ↔
      ∃ p ∈ range fun j => standardBoxMark _ j - centre (N.size i), ∃ t : ℝ, 1 ≤ t ∧ z = t * p})
    ((hU.preimage (d.continuous.comp φ.continuous)).inter isOpen_interior)
    (fun z h1 h2 => ⟨hiU ⟨φ z + centre _, add_centre_mem_standardBox.2 ⟨(hφr z).2 h1, by rwa [hφi]⟩,
      (hd _).symm⟩, mem_interior_iff_mem_nhds.2 (hφK z h1 h2)⟩) R
  obtain ⟨c, hc', hc⟩ : ∃ c : ℂ ≃ₜ ℂ, IsOrientedDiffeo c ∧
      ∀ z, c (z + centre (N.size i)) = d (φ (κ z)) :=
    ⟨T.symm.trans (κ.trans (φ.trans d)), isOrientedDiffeo_iff.2 (hT.symm.trans
      ((isOrientedDiffeo_iff.1 hκ).trans ((isOrientedDiffeo_iff.1 hφ).trans hd'))), fun z => by
      rw [← hTz, Homeomorph.trans_apply, T.symm_apply_apply]
      rfl⟩
  have hz : ∀ z, ∃ w, z = w + centre (N.size i) := fun z => ⟨_, (sub_add_cancel z _).symm⟩
  refine ⟨c, hc', Subset.antisymm ?_ ?_, fun j => ?_, ?_, fun z hzR => ?_⟩
  · rintro _ ⟨z, h1, rfl⟩
    obtain ⟨w, rfl⟩ := hz z
    rw [add_centre_mem_standardBox] at h1
    rw [hc, hκ0 w h1.1 h1.2, hd]
    refine mem_image_of_mem _ (add_centre_mem_standardBox.2 ?_)
    rwa [hφr, hφi]
  · rintro _ ⟨z, h1, rfl⟩
    obtain ⟨w, rfl⟩ := hz z
    obtain ⟨w, rfl⟩ := φ.surjective w
    rw [add_centre_mem_standardBox, hφr, hφi] at h1
    exact ⟨w + centre _, add_centre_mem_standardBox.2 h1, by rw [hc, hκ0 w h1.1 h1.2, hd]⟩
  · obtain ⟨w, hw⟩ := hz (standardBoxMark _ j)
    have h1 : standardBoxMark _ j - centre _ = w := sub_eq_of_eq_add hw
    rw [hw, hc, hκ0 w (h1 ▸ (abs_re_mark j).le) (h1 ▸ (abs_im_mark j).le), hφp w ⟨j, h1⟩, hd]
  · rintro _ ⟨z, h1, rfl⟩
    obtain ⟨w, rfl⟩ := hz z
    rw [hc]
    exact (hκV (mem_image_of_mem κ (by simpa using h1))).1
  · obtain ⟨w, rfl⟩ := hz z
    have h1 := interior_subset (hκV (mem_image_of_mem κ (by simpa using hzR))).2
    rw [mem_ofPred_eq] at h1
    obtain ⟨s, hs, hsw⟩ := hκr w
    rw [hc]
    refine h1.trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, rfl⟩, t, ht, h2⟩
      refine ⟨mem_iUnion.2 ⟨j, t / s, by positivity, ?_⟩, fun h3 => ?_⟩
      · rw [add_comm, add_right_inj, Complex.ofReal_div, div_mul_eq_mul_div, ← h2, hsw,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
      · rw [add_centre_mem_interior] at h3
        rw [hκ0 w h3.1.le h3.2.le] at h2
        rw [h2, Complex.im_ofReal_mul, abs_mul, abs_im_mark] at h3
        linarith [le_abs_self t]
    · rintro ⟨h2, h3⟩
      obtain ⟨j, t, ht, h4⟩ := mem_iUnion.1 h2
      rw [add_comm, add_right_inj] at h4
      have h5 : κ w = (s * t : ℝ) * (standardBoxMark _ j - centre (N.size i)) := by
        rw [hsw, h4, Complex.ofReal_mul, mul_assoc]
      refine ⟨_, ⟨j, rfl⟩, s * t, ?_, h5⟩
      by_contra! h6
      have h7 : |(κ w).re| < ((N.size i : ℝ) + 1) / 2 := by
        rw [h5, Complex.re_ofReal_mul, abs_mul, abs_of_pos (mul_pos hs ht)]
        exact (mul_le_of_le_one_left (abs_nonneg _) h6.le).trans_lt (abs_re_mark j)
      have h8 : |(κ w).im| < 1 / 2 := by
        rw [h5, Complex.im_ofReal_mul, abs_mul, abs_of_pos (mul_pos hs ht), abs_im_mark]
        linarith
      have h9 := κ.injective (hκ0 _ h7.le h8.le)
      rw [h9] at h7 h8
      exact h3 (add_centre_mem_interior.2 ⟨h7, h8⟩)

end Checks.BoxTangle

end
