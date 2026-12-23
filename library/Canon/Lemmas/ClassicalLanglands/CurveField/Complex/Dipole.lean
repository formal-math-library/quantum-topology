/-
Weak solutions with one zero and one pole in a coordinate disc, and their pairings with forms.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.WeakSolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Dipoles

Let `a`, `b` lie in a small disc of a coordinate.  The logarithm of `(z - a) / (z - b)` is
holomorphic off the disc, so cut off it gives a weak solution of the divisor `a - b`.  Its form
pairs with a holomorphic form `θ` to `π (H a - H b)`, for a primitive `H` of `θ` on the disc.

## Main results

* `exists_form_of_chart`: a compactly supported coefficient in a chart extends to a form.
* `exists_dipole_exp`: weak solutions for two nearby points, with a logarithm off a disc.
* `exists_dipole`: the weak solutions with their pairing alone.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace CurveField.Complex

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- A smooth function times a form of type `(0, 1)` is one. -/
theorem mul_mem_zeroOneForms {u : X → ℂ} (hu : IsSmoothFunction u)
    {τ : atlas ℂ X → ℂ → ℂ} (hτ : τ ∈ zeroOneForms X) :
    (fun (e : atlas ℂ X) z => u (e.1.symm z) * τ e z) ∈ zeroOneForms X := fun e e' => by
  refine ⟨(hu e).mul (hτ e e).1, fun z hz => by simp [(hτ e e).2.1 hz], fun z hz => ?_⟩
  simp only [(hτ e e').2.2 z hz, symm_transition e e' hz]
  ring

/-- A compactly supported coefficient in a chart is the coefficient of a form supported there. -/
theorem exists_form_of_chart (e : atlas ℂ X) {s : ℂ → ℂ} (hs : ContDiff ℝ ∞ s) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : closedBall c (3 * R) ⊆ e.1.target)
    (hsupp : tsupport s ⊆ closedBall c R) :
    ∃ σ ∈ zeroOneForms X, (∀ z ∈ e.1.target, σ e z = s z) ∧
      ∀ e' : atlas ℂ X, ∀ z, e'.1.symm z ∉ e.1.symm '' closedBall c R → σ e' z = 0 := by
  obtain ⟨φ, hφi, hφo⟩ : ∃ φ : ContDiffBump c, φ.rIn = 2 * R ∧ φ.rOut = 3 * R :=
    ⟨⟨2 * R, 3 * R, by positivity, by linarith⟩, rfl, rfl⟩
  have hk : ContDiff ℝ ∞ fun z => (φ z : ℂ) * conj z :=
    (Complex.ofRealCLM.contDiff.comp φ.contDiff).mul Complex.conjCLE.contDiff
  have hks : tsupport (fun z => (φ z : ℂ) * conj z) ⊆ closedBall c (3 * R) := by
    refine (tsupport_mul_subset_left (g := fun z => conj z)).trans ?_
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [← hφo, ← φ.tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [h])
  have hkc : HasCompactSupport fun z => (φ z : ℂ) * conj z :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hks
  have hsc : HasCompactSupport s :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hbig : closedBall c R ⊆ e.1.target :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  set κ := e.1.source.indicator fun x => (φ (e.1 x) : ℂ) * conj (e.1 x)
  set u := e.1.source.indicator (s ∘ e.1)
  have hκ : IsSmoothFunction κ := (isSmoothFunction_indicator e hk hkc (hks.trans hball)).1
  obtain ⟨hu, hut⟩ := isSmoothFunction_indicator e hs hsc (hsupp.trans hbig)
  refine ⟨_, mul_mem_zeroOneForms hu (dbar_mem hκ), fun z hz => ?_, fun e' z hz => ?_⟩
  · simp only [indicator_of_mem (e.1.map_target hz), Function.comp_apply, e.1.right_inv hz,
      dbar, indicator_of_mem hz]
    by_cases hz' : z ∈ tsupport s
    · have h : κ ∘ e.1.symm =ᶠ[𝓝 z] fun w => conj w := by
        filter_upwards [e.1.open_target.mem_nhds hz, isOpen_ball.mem_nhds (x := z)
          (s := ball c (2 * R)) (mem_ball.2 ((mem_closedBall.1 (hsupp hz')).trans_lt
            (by linarith)))] with w hw hw'
        simp only [Function.comp_apply, κ, indicator_of_mem (e.1.map_target hw),
          e.1.right_inv hw, φ.one_of_mem_closedBall (hφi.symm ▸ ball_subset_closedBall hw'),
          Complex.ofReal_one, one_mul]
      have hconj := (wirtinger_conj (f := fun w : ℂ => w) (z := z) differentiableAt_fun_id).2
      rw [(wirtinger_of_differentiableAt (differentiableAt_fun_id (𝕜 := ℂ))).1, deriv_id'',
        map_one] at hconj
      rw [(wirtinger_congr h).2, hconj, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz', zero_mul]
  · suffices hz0 : u (e'.1.symm z) = 0 from mul_eq_zero_of_left hz0 _
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    obtain ⟨w, hw, hw'⟩ := hut h
    exact ⟨w, hsupp hw, hw'⟩

omit [RiemannSurface X] in
/-- Where `(z - a) / (z - b)` is not a negative number or zero: off a disc holding `a` and `b`. -/
theorem div_mem_slitPlane {a b c z : ℂ} {r : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r)
    (hz : z ∉ ball c r) : (z - a) / (z - b) ∈ Complex.slitPlane := by
  have hzb : z - b ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ hb)
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  set t : ℝ := -((z - a) / (z - b)).re with ht
  have ht0 : 0 ≤ t := neg_nonneg.2 h.1
  have hw : (z - a) / (z - b) = -(t : ℂ) := Complex.ext (by simp [ht]) (by simp [h.2])
  rw [div_eq_iff hzb] at hw
  refine hz (convex_ball c r |>.segment_subset ha hb ⟨1 / (1 + t), t / (1 + t), by positivity,
    by positivity, by field_simp, ?_⟩)
  have h1 : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + t).ne'
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_one, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h1,
    Complex.ofReal_add, Complex.ofReal_one]
  linear_combination -hw

/-- The derivative of the logarithm of `(z - a) / (z - b)`. -/
theorem hasDerivAt_log_div {a b z : ℂ} (h : (z - a) / (z - b) ∈ Complex.slitPlane)
    (ha : z - a ≠ 0) (hb : z - b ≠ 0) :
    HasDerivAt (fun w => Complex.log ((w - a) / (w - b))) ((z - a)⁻¹ - (z - b)⁻¹) z := by
  refine ((((hasDerivAt_id z).sub_const a).div ((hasDerivAt_id z).sub_const b) hb).clog h
    ).congr_deriv ?_
  simp only [id_eq, Pi.div_apply]
  field_simp

/-- The plane integral of the `∂̄` of a cut-off against `θ log ((z - a) / (z - b))`. -/
theorem integral_wirtingerBar_mul_log {a b c : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ ball c r)
    (hb : b ∈ ball c r) (χ : ContDiffBump c) (hχi : χ.rIn = 3 * r) (hχo : χ.rOut = 4 * r)
    {θ H : ℂ → ℂ} (hH : ∀ z ∈ ball c (5 * r), HasDerivAt H (θ z) z) :
    ∫ z, wirtingerBar (fun w => (χ w : ℂ)) z * Complex.log ((z - a) / (z - b)) * θ z =
      π * (H a - H b) := by
  set U := ball c (5 * r) with hU
  set χ' : ℂ → ℂ := fun w => (χ w : ℂ) with hχ'
  obtain ⟨χ₀, hi, ho⟩ : ∃ χ₀ : ContDiffBump c, χ₀.rIn = r ∧ χ₀.rOut = 2 * r :=
    ⟨⟨r, 2 * r, hr, by linarith⟩, rfl, rfl⟩
  have hχs : ContDiff ℝ ∞ χ' := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχt : tsupport χ' ⊆ closedBall c (4 * r) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [← hχo, ← χ.tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [χ', h])
  have hχU : tsupport χ' ⊆ U := hχt.trans (closedBall_subset_ball (by linarith))
  have hχc : HasCompactSupport χ' :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχt
  have hHd : DifferentiableOn ℂ H U := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hHs : ∀ z ∈ U, ContDiffAt ℝ ∞ H z := fun z hz =>
    ((hHd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
  set M : ℂ → ℂ := fun z => Complex.log ((z - a) / (z - b)) with hM
  have hne : ∀ z, z ∉ ball c r → z - a ≠ 0 ∧ z - b ≠ 0 := fun z hz =>
    ⟨sub_ne_zero.2 fun h => hz (h ▸ ha), sub_ne_zero.2 fun h => hz (h ▸ hb)⟩
  have hMd : ∀ z, z ∉ ball c r → HasDerivAt M ((z - a)⁻¹ - (z - b)⁻¹) z := fun z hz =>
    hasDerivAt_log_div (div_mem_slitPlane ha hb hz) (hne z hz).1 (hne z hz).2
  set A : ℂ → ℂ := fun z => (1 - (χ₀ z : ℂ)) * (H z * M z) with hA
  have hAs : ContDiffOn ℝ 1 A U := fun z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz' : z ∈ ball c r
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
      simp [A, χ₀.one_of_mem_closedBall (hi.symm ▸ ball_subset_closedBall hw)]
    · exact (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.comp χ₀.contDiff).contDiffAt).mul
        (((hHs z hz).of_le (by simp)).mul
          (((Complex.contDiffAt_log (div_mem_slitPlane ha hb hz')).comp z
            ((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const)
              (hne z hz').2)).restrict_scalars ℝ))
  have hGreen := integral_wirtinger_mul_sub_eq_zero isOpen_ball hAs (hχs.of_le (by simp)) hχc hχU
  set J : ℂ → ℂ := fun z => wirtingerBar (fun w => χ' w * H w) z / (z - a) -
    wirtingerBar (fun w => χ' w * H w) z / (z - b)
  set E : ℂ → ℂ := fun z => wirtingerBar χ' z * M z * θ z
  have hpt : ∀ z, wirtinger A z * wirtingerBar χ' z - wirtingerBar A z * wirtinger χ' z =
      E z + J z := fun z => by
    by_cases h : z ∈ closedBall c (4 * r) \ ball c (3 * r)
    · have hzU : z ∈ U := closedBall_subset_ball (by linarith) h.1
      have hdz : 3 * r ≤ dist z c := not_lt.1 fun h' => h.2 (mem_ball.2 h')
      have hzr : z ∉ ball c r := fun h' => by rw [mem_ball] at h'; linarith
      have hAeq : A =ᶠ[𝓝 z] fun w => H w * M w := by
        have hev : ∀ᶠ w in 𝓝 z, 2 * r < dist w c :=
          (continuous_id.dist continuous_const).continuousAt.eventually_const_lt
            (show 2 * r < dist z c by linarith)
        filter_upwards [hev] with w hw
        have hw0 : χ₀ w = 0 := χ₀.zero_of_le_dist (ho ▸ hw.le)
        simp [A, hw0]
      have hHM : HasDerivAt (fun w => H w * M w)
          (θ z * M z + H z * ((z - a)⁻¹ - (z - b)⁻¹)) z := (hH z hzU).mul (hMd z hzr)
      have hmul := (wirtinger_mul (f := χ') (g := H) (z := z)
        (hχs.differentiable (by simp) z) ((hH z hzU).differentiableAt.restrictScalars ℝ)).2
      rw [(wirtinger_congr hAeq).1, (wirtinger_congr hAeq).2,
        (wirtinger_of_differentiableAt hHM.differentiableAt).1,
        (wirtinger_of_differentiableAt hHM.differentiableAt).2, hHM.deriv]
      simp only [J, E, hmul, (wirtinger_of_differentiableAt (hH z hzU).differentiableAt).2]
      ring
    · have hflat : (∀ᶠ w in 𝓝 z, χ' w = 0) ∨ ∀ᶠ w in 𝓝 z, χ' w = 1 ∧ w ∈ U := by
        by_cases h' : z ∈ ball c (3 * r)
        · refine Or.inr ?_
          filter_upwards [isOpen_ball.mem_nhds h'] with w hw
          exact ⟨by simp [χ', χ.one_of_mem_closedBall (hχi.symm ▸ ball_subset_closedBall hw)],
            ball_subset_ball (by linarith) hw⟩
        · refine Or.inl ?_
          filter_upwards [(isClosed_tsupport χ').isOpen_compl.mem_nhds
            (show z ∉ tsupport χ' from fun ht => h ⟨hχt ht, h'⟩)] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
      have h0 : wirtinger χ' z = 0 ∧ wirtingerBar χ' z = 0 ∧
          wirtingerBar (fun w => χ' w * H w) z = 0 := by
        rcases hflat with hw | hw
        · have e1 : χ' =ᶠ[𝓝 z] fun _ => (0 : ℂ) := hw
          have e2 : (fun w => χ' w * H w) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
            filter_upwards [hw] with w hw' using by simp [hw']
          simp [(wirtinger_congr e1).1, (wirtinger_congr e1).2, (wirtinger_congr e2).2,
            wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))]
        · have e1 : χ' =ᶠ[𝓝 z] fun _ => (1 : ℂ) := hw.mono fun w hw' => hw'.1
          have e2 : (fun w => χ' w * H w) =ᶠ[𝓝 z] H := by
            filter_upwards [hw] with w hw' using by simp [hw'.1]
          simp [(wirtinger_congr e1).1, (wirtinger_congr e1).2, (wirtinger_congr e2).2,
            wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ)),
            (wirtinger_of_differentiableAt (hH z hw.self_of_nhds.2).differentiableAt).2]
      simp [E, J, h0.1, h0.2.1, h0.2.2]
  -- the two Cauchy integrals
  have hφs : ContDiff ℝ 1 fun w => χ' w * H w := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ'
    · exact (hχs.of_le (by simp)).contDiffAt.mul ((hHs z (hχU hz)).of_le (by simp))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ').isOpen_compl.mem_nhds hz] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hφc : HasCompactSupport fun w => χ' w * H w := hχc.mul_right
  have hcauchy : ∀ p ∈ ball c r, Integrable (fun z => wirtingerBar (fun w => χ' w * H w) z /
      (z - p)) ∧ ∫ z, wirtingerBar (fun w => χ' w * H w) z / (z - p) = -π * H p := by
    intro p hp
    set φ : ℂ → ℂ := fun w => χ' (w + p) * H (w + p)
    have hs : ContDiff ℝ 1 φ := hφs.comp (contDiff_id.add contDiff_const)
    have hc : HasCompactSupport φ := hφc.comp_homeomorph (Homeomorph.addRight p)
    have hshift : ∀ z, wirtingerBar φ z = wirtingerBar (fun w => χ' w * H w) (z + p) := fun z => by
      have := (wirtinger_comp_holomorphic (u := fun w => χ' w * H w) (w := fun w => w + p) (z := z)
        (hφs.differentiable one_ne_zero _) (differentiableAt_id.add_const p)).2
      simpa [φ, Function.comp_def, deriv_add_const] using this
    have hcont : Continuous (wirtingerBar φ) := by
      have := fun v : ℂ => (hs.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
      exact ((this 1).add (continuous_const.mul (this Complex.I))).div_const 2
    have hint : Integrable fun z => wirtingerBar φ z / z := by
      simpa [smul_eq_mul, div_eq_mul_inv] using
        locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport hcont
          (hasCompactSupport_wirtinger hc).2
    have hfun : (fun z => wirtingerBar (fun w => χ' w * H w) z / (z - p)) =
        fun z => wirtingerBar φ (z - p) / (z - p) := funext fun z => by
      rw [hshift, sub_add_cancel]
    refine ⟨hfun ▸ hint.comp_sub_right p, ?_⟩
    rw [hfun, integral_sub_right_eq_self (fun z => wirtingerBar φ z / z) p,
      integral_wirtingerBar_div hs hc]
    have hp' : p ∈ closedBall c χ.rIn :=
      mem_closedBall.2 ((mem_ball.1 hp).le.trans (by linarith))
    simp [φ, χ', χ.one_of_mem_closedBall hp']
  obtain ⟨hia, hJa⟩ := hcauchy a ha
  obtain ⟨hib, hJb⟩ := hcauchy b hb
  have hiP : Integrable fun z =>
      wirtinger A z * wirtingerBar χ' z - wirtingerBar A z * wirtinger χ' z := by
    have hcd := fun v : ℂ =>
      (hAs.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        (continuousOn_const (c := v))
    have hwc := continuousOn_wirtinger isOpen_ball hAs
    have hwχ := hasCompactSupport_wirtinger hχc
    have hχw := contDiff_wirtinger hχs
    refine (integrable_mul_of_tsupport_subset isOpen_ball hwc.1 hχw.2.continuous hwχ.2 ?_).sub
      (integrable_mul_of_tsupport_subset isOpen_ball hwc.2 hχw.1.continuous hwχ.1 ?_)
    all_goals
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport χ') |>.trans hχU
      by_contra hzt
      exact hz (by simp [wirtinger_of_notMem_tsupport hzt])
  have hJi : Integrable J := hia.sub hib
  have hEi : Integrable E := by
    refine (hiP.sub hJi).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, hpt]
    ring
  have hEJ : ∫ z, E z + J z = 0 := by
    rw [← hGreen]
    exact integral_congr_ae (Eventually.of_forall fun z => (hpt z).symm)
  rw [integral_add hEi hJi, show ∫ z, J z = -π * H a - -π * H b by
    rw [← hJa, ← hJb]; exact integral_sub hia hib] at hEJ
  linear_combination hEJ

variable [CompactSpace X]

/-- **Dipoles in a disc.** Two nearby points `a`, `b` carry a weak solution of `a - b` which is
`(z - a) / (z - b)` on a disc and has off a smaller disc a continuous logarithm which vanishes off
a larger one; its pairing with every holomorphic form is `π` times the difference of a primitive. -/
theorem exists_dipole_exp (e : atlas ℂ X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall c (12 * r) ⊆ e.1.target) {a b : ℂ} (ha : a ∈ ball c r)
    (hb : b ∈ ball c r) :
    ∃ f σ, IsWeakSolution
        (Finsupp.single (e.1.symm a) 1 - Finsupp.single (e.1.symm b) 1 : X →₀ ℤ) f σ ∧
      (∀ θ ∈ holomorphicOneForms X, ∀ H : ℂ → ℂ,
        (∀ z ∈ ball c (5 * r), HasDerivAt H (θ e z) z) →
          formPairing σ θ = π * (H a - H b)) ∧
      (∀ z ∈ closedBall c (3 * r), f (e.1.symm z) = (z - a) / (z - b)) ∧
      ∃ A : X → ℂ, ContinuousOn A (e.1.symm '' ball c r)ᶜ ∧
        (∀ y ∉ e.1.symm '' ball c r, f y = Complex.exp (A y)) ∧
        (∀ y ∉ e.1.symm '' closedBall c (4 * r), A y = 0) ∧
        ∀ z ∈ closedBall c (3 * r) \ ball c r,
          A (e.1.symm z) = Complex.log ((z - a) / (z - b)) := by
  classical
  set χ : ContDiffBump c := ⟨3 * r, 4 * r, by positivity, by linarith⟩
  set χ' : ℂ → ℂ := fun w => (χ w : ℂ)
  set M : ℂ → ℂ := fun z => Complex.log ((z - a) / (z - b))
  have hχs : ContDiff ℝ ∞ χ' := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have h12 : ∀ {s : ℝ}, s ≤ 12 * r → closedBall c s ⊆ e.1.target := fun hs =>
    (closedBall_subset_closedBall hs).trans hball
  have ht : ∀ p ∈ ball c r, p ∈ e.1.target := fun p hp =>
    h12 (by linarith) (ball_subset_closedBall hp)
  have hne : ∀ z, z ∉ ball c r → z - a ≠ 0 ∧ z - b ≠ 0 := fun z hz =>
    ⟨sub_ne_zero.2 fun h => hz (h ▸ ha), sub_ne_zero.2 fun h => hz (h ▸ hb)⟩
  have hMd : ∀ z, z ∉ ball c r → DifferentiableAt ℂ M z := fun z hz =>
    (hasDerivAt_log_div (div_mem_slitPlane ha hb hz) (hne z hz).1 (hne z hz).2).differentiableAt
  have hMs : ∀ z, z ∉ ball c r → ContDiffAt ℝ ∞ M z := fun z hz =>
    ((Complex.contDiffAt_log (div_mem_slitPlane ha hb hz)).comp z
      ((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const)
        (hne z hz).2)).restrict_scalars ℝ
  have hχ1 : ∀ z ∈ ball c (3 * r), ∀ᶠ w in 𝓝 z, χ' w = 1 := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [χ', χ.one_of_mem_closedBall (ball_subset_closedBall hw : w ∈ closedBall c χ.rIn)]
  have hχw : ∀ z ∈ ball c (3 * r), wirtingerBar χ' z = 0 := fun z hz => by
    rw [(wirtinger_congr (show χ' =ᶠ[𝓝 z] fun _ => 1 from hχ1 z hz)).2,
      (wirtinger_of_differentiableAt (differentiableAt_const _)).2]
  set s : ℂ → ℂ := fun z => wirtingerBar χ' z * M z
  have hχt : tsupport χ' ⊆ closedBall c (4 * r) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [show (4 * r : ℝ) = χ.rOut from rfl, ← χ.tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [χ', h])
  have hss : ContDiff ℝ ∞ s := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ball c r
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [s, hχw w (ball_subset_ball (by linarith) hw)]
    · exact (contDiff_wirtinger hχs).2.contDiffAt.mul (hMs z hz)
  have hst : tsupport s ⊆ closedBall c (4 * r) := by
    refine closure_minimal (fun z hz => by_contra fun hzn => hz ?_) isClosed_closedBall
    simp [s, (wirtinger_of_notMem_tsupport (fun h => hzn (hχt h))).2]
  obtain ⟨σ, hσ, hσe, hσ0⟩ := exists_form_of_chart e hss (by positivity : 0 < 4 * r)
    (h12 (by linarith)) hst
  set F : ℂ → ℂ := fun z =>
    if z ∈ closedBall c (2 * r) then (z - a) / (z - b) else Complex.exp (χ' z * M z)
  have hF1 : ∀ z, z ∉ ball c r → F z = Complex.exp (χ' z * M z) := fun z hz => by
    by_cases h : z ∈ closedBall c (2 * r)
    · have : χ' z = 1 := by
        simp [χ', χ.one_of_mem_closedBall
          (closedBall_subset_closedBall (by linarith) h : z ∈ closedBall c χ.rIn)]
      rw [show F z = (z - a) / (z - b) from if_pos h, this, one_mul,
        Complex.exp_log (div_ne_zero (hne z hz).1 (hne z hz).2)]
    · exact if_neg h
  set f : X → ℂ := fun y => if y ∈ e.1.source then F (e.1 y) else 1
  have hfe : ∀ z ∈ e.1.target, f (e.1.symm z) = F z := fun z hz => by
    simp [f, e.1.map_target hz, e.1.right_inv hz]
  have hsym : ∀ p ∈ ball c r, ∀ y ∈ e.1.source,
      (Finsupp.single (e.1.symm p) (1 : ℤ)) y = if e.1 y = p then 1 else 0 := fun p hp y hy => by
    rw [Finsupp.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← h, e.1.right_inv (ht p hp)]
    · rw [← h, e.1.left_inv hy]
  have hval : ∀ z ∈ closedBall c (3 * r), f (e.1.symm z) = (z - a) / (z - b) := fun z hz => by
    rw [hfe z (h12 (by linarith) hz)]
    by_cases h : z ∈ closedBall c (2 * r)
    · exact if_pos h
    · have h' := hne z fun h' =>
        h (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h'))
      have h1 : χ' z = 1 := by simp [χ', χ.one_of_mem_closedBall (hz : z ∈ closedBall c χ.rIn)]
      rw [show F z = Complex.exp (χ' z * M z) from if_neg h, h1, one_mul,
        Complex.exp_log (div_ne_zero h'.1 h'.2)]
  have hχ0 : ∀ z ∉ closedBall c (4 * r), χ' z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hχt h)
  have hA : ∃ A : X → ℂ, ContinuousOn A (e.1.symm '' ball c r)ᶜ ∧
      (∀ y ∉ e.1.symm '' ball c r, f y = Complex.exp (A y)) ∧
      (∀ y ∉ e.1.symm '' closedBall c (4 * r), A y = 0) ∧
      ∀ z ∈ closedBall c (3 * r) \ ball c r, A (e.1.symm z) = Complex.log ((z - a) / (z - b)) := by
    set A : X → ℂ := e.1.source.indicator fun y => χ' (e.1 y) * M (e.1 y)
    have hA0 : ∀ y ∉ e.1.symm '' closedBall c (4 * r), A y = 0 := fun y hy => by
      by_cases h : y ∈ e.1.source
      · rw [show A y = χ' (e.1 y) * M (e.1 y) from indicator_of_mem h _,
          hχ0 _ fun h' => hy ⟨_, h', e.1.left_inv h⟩, zero_mul]
      · exact indicator_of_notMem h _
    have hK : IsClosed (e.1.symm '' closedBall c (4 * r)) :=
      ((isCompact_closedBall c (4 * r)).image_of_continuousOn
        (e.1.continuousOn_symm.mono (h12 (by linarith)))).isClosed
    refine ⟨A, fun y hy => ContinuousAt.continuousWithinAt ?_, fun y hy => ?_, hA0, fun z hz => ?_⟩
    · by_cases h : y ∈ e.1.source
      · have h' : e.1 y ∉ ball c r := fun h' => hy ⟨_, h', e.1.left_inv h⟩
        refine ContinuousAt.congr (f := fun y => χ' (e.1 y) * M (e.1 y)) ?_ ?_
        · exact ContinuousAt.comp (g := fun z => χ' z * M z)
            (hχs.continuous.continuousAt.mul (hMs _ h').continuousAt) (e.1.continuousAt h)
        · filter_upwards [e.1.open_source.mem_nhds h] with w hw
          exact (indicator_of_mem hw fun y => χ' (e.1 y) * M (e.1 y)).symm
      · have hyK : y ∉ e.1.symm '' closedBall c (4 * r) := by
          rintro ⟨w, hw, rfl⟩
          exact h (e.1.map_target (h12 (by linarith) hw))
        refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [hK.isOpen_compl.mem_nhds hyK] with w hw
        exact (hA0 w hw).symm
    · by_cases h : y ∈ e.1.source
      · rw [show f y = F (e.1 y) from if_pos h, hF1 _ fun h' => hy ⟨_, h', e.1.left_inv h⟩]
        exact congrArg Complex.exp (indicator_of_mem h fun y => χ' (e.1 y) * M (e.1 y)).symm
      · rw [show f y = 1 from if_neg h, show A y = 0 from indicator_of_notMem h _,
          Complex.exp_zero]
    · have ht := h12 (by linarith) hz.1
      rw [show A (e.1.symm z) = _ from indicator_of_mem (e.1.map_target ht) _, e.1.right_inv ht,
        show χ' z = 1 by simp [χ', χ.one_of_mem_closedBall (hz.1 : z ∈ closedBall c χ.rIn)],
        one_mul]
  refine ⟨f, σ, ⟨hσ, fun p => ?_⟩, fun θ hθ H hH => ?_, hval, hA⟩
  · by_cases hp : p ∈ e.1.source
    · refine isLocalSolution_chartAt hσ e hp ?_
      rw [Finsupp.sub_apply, hsym a ha p hp, hsym b hb p hp]
      set z := e.1 p with hzdef
      have hzt : z ∈ e.1.target := e.1.map_source hp
      by_cases hz : z ∈ ball c r
      · have hnear : ∀ᶠ w in 𝓝 z, (f ∘ e.1.symm) w = (w - a) / (w - b) ∧ σ e w = 0 := by
          filter_upwards [isOpen_ball.mem_nhds hz, e.1.open_target.mem_nhds hzt] with w hw hwt
          refine ⟨?_, ?_⟩
          · rw [Function.comp_apply, hfe w hwt]
            exact if_pos (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
          · rw [hσe w hwt, show s w = wirtingerBar χ' w * M w from rfl,
              hχw w (ball_subset_ball (by linarith) hw), zero_mul]
        have key : ∀ (n : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g z → g z ≠ 0 →
            (∀ᶠ w in 𝓝[≠] z, (w - a) / (w - b) = (w - z) ^ n * g w) →
            IsLocalSolution n (f ∘ e.1.symm) (σ e) z := fun n g hg hg0 hgF => by
          refine ⟨g, hg0, hg.contDiffAt.restrict_scalars ℝ, ?_, ?_⟩
          · filter_upwards [hnear, hg.eventually_analyticAt] with w hw hw'
            rw [hw.2, zero_mul, (wirtinger_of_differentiableAt hw'.differentiableAt).2]
          · filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, hgF] with w hw hw'
            rw [hw.1, hw']
        by_cases hza : z = a <;> by_cases hzb : z = b
        · refine key _ (fun _ => 1) analyticAt_const one_ne_zero ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          rw [← hza, ← hzb, div_self (sub_ne_zero.2 hw)]
          simp
        · refine key _ (fun w => (w - b)⁻¹)
            ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hzb))
            (inv_ne_zero (sub_ne_zero.2 hzb)) ?_
          filter_upwards with w
          simp [hza, show a ≠ b from fun h => hzb (hza.trans h), div_eq_mul_inv]
        · refine key _ (fun w => w - a) (analyticAt_id.sub analyticAt_const)
            (sub_ne_zero.2 hza) ?_
          filter_upwards with w
          simp [hzb, show b ≠ a from fun h => hza (hzb.trans h), div_eq_mul_inv, mul_comm]
        · refine key _ (fun w => (w - a) / (w - b))
            ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
              (sub_ne_zero.2 hzb)) (div_ne_zero (sub_ne_zero.2 hza) (sub_ne_zero.2 hzb)) ?_
          filter_upwards with w
          simp [hza, hzb]
      · have hza : z ≠ a := fun h => hz (h ▸ ha)
        have hzb : z ≠ b := fun h => hz (h ▸ hb)
        have hnz : ∀ᶠ w in 𝓝 z, w - a ≠ 0 ∧ w - b ≠ 0 := by
          filter_upwards [isOpen_ne.mem_nhds hza, isOpen_ne.mem_nhds hzb] with w h1 h2
          exact ⟨sub_ne_zero.2 h1, sub_ne_zero.2 h2⟩
        have hslit : ∀ᶠ w in 𝓝 z, (w - a) / (w - b) ∈ Complex.slitPlane :=
          ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
            (hne z hz).2).eventually_mem (Complex.isOpen_slitPlane.mem_nhds
              (div_mem_slitPlane ha hb hz))
        rw [if_neg hza, if_neg hzb, sub_zero]
        refine ⟨fun w => Complex.exp (χ' w * M w), Complex.exp_ne_zero _,
          ((hχs.contDiffAt.mul (hMs z hz)).cexp (𝕜 := ℝ)), ?_, ?_⟩
        · filter_upwards [hnz, hslit, e.1.open_target.mem_nhds hzt] with w h1 h2 h3
          have hMw := (hasDerivAt_log_div h2 h1.1 h1.2).differentiableAt
          have hd : DifferentiableAt ℝ (fun y => χ' y * M y) w :=
            (hχs.differentiable (by simp) w).mul (hMw.restrictScalars ℝ)
          have h4 := (wirtinger_comp (f := Complex.exp) (g := fun y => χ' y * M y) (z := w)
            ((Complex.differentiableAt_exp (𝕜 := ℂ)).restrictScalars ℝ) hd).2
          rw [(wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).2,
            (wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).1,
            Complex.deriv_exp, (wirtinger_mul (f := χ') (g := M) (hχs.differentiable (by simp) w)
              (hMw.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hMw).2] at h4
          rw [hσe w h3, show (fun y => Complex.exp (χ' y * M y)) =
            Complex.exp ∘ fun y => χ' y * M y from rfl, h4]
          simp [s]
          ring
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hzt),
            mem_nhdsWithin_of_mem_nhds hslit, mem_nhdsWithin_of_mem_nhds hnz] with w h1 h2 h3
          rw [Function.comp_apply, hfe w h1, zpow_zero, one_mul]
          by_cases h4 : w ∈ ball c r
          · have h5 : χ' w = 1 := (hχ1 w (ball_subset_ball (by linarith) h4)).self_of_nhds
            rw [h5, one_mul, Complex.exp_log (div_ne_zero h3.1 h3.2)]
            exact if_pos (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h4))
          · exact hF1 w h4
    · set K := e.1.symm '' closedBall c (4 * r)
      have hKc : IsClosed K := ((isCompact_closedBall c (4 * r)).image_of_continuousOn
        (e.1.continuousOn_symm.mono (h12 (by linarith)))).isClosed
      have hKs : K ⊆ e.1.source := by
        rintro _ ⟨w, hw, rfl⟩
        exact e.1.map_target (h12 (by linarith) hw)
      have hd0 : ∀ q ∈ ball c r, Finsupp.single (e.1.symm q) (1 : ℤ) p = 0 := fun q hq =>
        Finsupp.single_eq_of_ne fun h => hp (h ▸ e.1.map_target (ht q hq))
      rw [Finsupp.sub_apply, hd0 a ha, hd0 b hb, sub_zero]
      have hout : ∀ᶠ w in 𝓝 (chartAt ℂ p p), (chartAt ℂ p).symm w ∉ K :=
        ((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).eventually_mem
          (hKc.isOpen_compl.mem_nhds (by
            rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
            exact fun h => hp (hKs h)))
      refine ⟨fun _ => 1, one_ne_zero, contDiffAt_const, ?_, ?_⟩
      · filter_upwards [hout] with w hw
        rw [hσ0 (chartMem p) w hw, zero_mul,
          (wirtinger_of_differentiableAt (differentiableAt_const _)).2]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hout] with w hw
        simp only [Function.comp_apply, zpow_zero, one_mul, f]
        split_ifs with h
        · have h4 : e.1 ((chartAt ℂ p).symm w) ∉ closedBall c (4 * r) := fun h4 =>
            hw ⟨_, h4, e.1.left_inv h⟩
          rw [hF1 _ fun h' => h4 (closedBall_subset_closedBall (by linarith)
              (ball_subset_closedBall h')),
            show χ' (e.1 ((chartAt ℂ p).symm w)) = 0 from by
              simp only [χ']
              rw [χ.zero_of_le_dist (le_of_lt (not_le.1 fun h' => h4 h'))]
              simp, zero_mul, Complex.exp_zero]
        · rfl
  · set K := e.1.symm '' closedBall c (4 * r) with hKdef
    have hK : IsCompact K := (isCompact_closedBall c (4 * r)).image_of_continuousOn
      (e.1.continuousOn_symm.mono (h12 (by linarith)))
    rw [formPairing, integralForm_eq_setIntegral (isDensity_zeroOne_mul hσ hθ) e hK
      (by rintro _ ⟨w, hw, rfl⟩; exact e.1.map_target (h12 (by linarith) hw))
      fun e' z _ hz => by rw [hσ0 e' z hz, zero_mul],
      setIntegral_congr_fun e.1.open_target.measurableSet
        (fun z hz => by simp only [hσe z hz] : EqOn (fun z => σ e z * θ e z) (fun z => s z * θ e z)
          e.1.target),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (h12 (by linarith) (hst h))), zero_mul]]
    exact integral_wirtingerBar_mul_log hr ha hb χ rfl rfl hH

/-- **Dipoles.** Two nearby points `a`, `b` carry a weak solution of `a - b` whose pairing with
every holomorphic form is `π` times the difference of a primitive. -/
theorem exists_dipole (e : atlas ℂ X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall c (12 * r) ⊆ e.1.target) {a b : ℂ} (ha : a ∈ ball c r)
    (hb : b ∈ ball c r) :
    ∃ f σ, IsWeakSolution
        (Finsupp.single (e.1.symm a) 1 - Finsupp.single (e.1.symm b) 1 : X →₀ ℤ) f σ ∧
      ∀ θ ∈ holomorphicOneForms X, ∀ H : ℂ → ℂ,
        (∀ z ∈ ball c (5 * r), HasDerivAt H (θ e z) z) →
          formPairing σ θ = π * (H a - H b) := by
  obtain ⟨f, σ, h, hσ, -⟩ := exists_dipole_exp e hr hball ha hb
  exact ⟨f, σ, h, hσ⟩

end CurveField.Complex
