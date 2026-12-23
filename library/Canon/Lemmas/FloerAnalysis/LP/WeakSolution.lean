/-
Regularity of square-integrable weak solutions of linear Cauchy-Riemann equations.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.LP.EdgeReflection
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneEstimate
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.LP.WeakRegularity
import Canon.Lemmas.FloerAnalysis.TR.DbarEstimates

/-!
# Weak solutions of linear Cauchy-Riemann equations

A square-integrable weak solution of `∂y/∂s + i ∂y/∂t + B y = 0`, for maps into `ℂ^d`, is continuous
with partial derivatives in `L^p` for all finite `p`. This holds on squares and up to an edge on
which the solution is real in the weak sense, with one bound for all squares of the same size. For
the proof the solution is cut off twice: first it is in all `L^q`, and then so are its derivatives.
At an edge it is reflected.

## Main results

* `FloerAnalysis.LP.exists_eLpNorm_le_of_weak`, `FloerAnalysis.LP.exists_enorm_le_of_weak`:
  solutions on the plane with data in `L²` and in `L⁴`.
* `FloerAnalysis.LP.exists_regular_of_weak`: regularity inside.
* `FloerAnalysis.LP.exists_regular_of_weak_edge`: regularity at an edge.
-/

open Filter HeegaardFloer MeasureTheory Metric Set Topology
open Complex (I)
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.LP

variable {d : ℕ} {u g : ℝ × ℝ → Fin d → ℂ}

/-- A shifted identification of the planes preserves the area. -/
private theorem measurePreserving_add (c : ℝ × ℝ) : MeasurePreserving
    (fun z : ℂ => c + Complex.equivRealProdCLM z) volume volume :=
  (measurePreserving_add_left volume c).comp Complex.volume_preserving_equiv_real_prod

/-- A component of a weak solution, on the plane of complex numbers. -/
private theorem integral_smul_component (c : ℝ × ℝ) (hu : LocallyIntegrable u)
    (hg : LocallyIntegrable g)
    (hw : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, w x • g x =
      -∫ x, (fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x))) (j : Fin d)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, φ z • g (c + Complex.equivRealProdCLM z) j =
      -∫ z, ((fderiv ℝ φ z 1 : ℂ) + I * fderiv ℝ φ z I) * u (c + Complex.equivRealProdCLM z) j := by
  set e := Complex.equivRealProdCLM
  have he : MeasurableEmbedding fun z : ℂ => c + e z :=
    (e.toHomeomorph.trans (Homeomorph.addLeft c)).measurableEmbedding
  set w : ℝ × ℝ → ℝ := fun x => φ (e.symm (x - c)) with hw'
  have h1 : ContDiff ℝ ∞ w := hφ.comp (e.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have h2 : HasCompactSupport w :=
    hφc.comp_homeomorph ((Homeomorph.subRight c).trans e.symm.toHomeomorph)
  have h3 (z v : ℂ) : fderiv ℝ w (c + e z) (e v) = fderiv ℝ φ z v := by
    have h4 : HasFDerivAt w ((fderiv ℝ φ z).comp (e.symm : ℝ × ℝ →L[ℝ] ℂ)) (c + e z) := by
      have h5 : e.symm (c + e z - c) = z := by simp
      refine HasFDerivAt.comp (c + e z) (f := fun x => e.symm (x - c)) ?_
        (e.symm.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const c))
      rw [h5]
      exact (hφ.differentiable (by simp) z).hasFDerivAt
    rw [h4.fderiv]
    simp
  have h4 {F : ℝ × ℝ → Fin d → ℂ} (hF : Integrable F) : (∫ x, F x) j = ∫ z, F (c + e z) j := by
    have h5 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) j).integral_comp_comm hF
    exact h5.symm.trans ((measurePreserving_add c).integral_comp he fun x => F x j).symm
  have h5 (v : ℝ × ℝ) : Integrable fun x => fderiv ℝ w x v • u x :=
    hu.integrable_smul_left_of_hasCompactSupport
      ((h1.continuous_fderiv (by simp)).clm_apply continuous_const) (h2.fderiv_apply ℝ v)
  have h6 := congrArg (fun y : Fin d → ℂ => y j) (hw w h1 h2)
  simp only [Pi.neg_apply] at h6
  have h7 : Integrable fun x => fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x) :=
    (h5 _).add ((h5 _).smul I)
  rw [h4 (hg.integrable_smul_left_of_hasCompactSupport h1.continuous h2), h4 h7] at h6
  have e1 : e 1 = (1, 0) := by simp [e, Complex.equivRealProdCLM_apply]
  have e2 : e I = (0, 1) := by simp [e, Complex.equivRealProdCLM_apply]
  convert h6 using 4 with z z
  · simp [hw']
  · rw [← e1, ← e2, h3, h3]
    simp
    ring

/-- The support of a component. -/
private theorem support_component_subset {c : ℝ × ℝ} {R : ℝ} (hs : u.support ⊆ closedBall c R)
    (j : Fin d) : (fun z => u (c + Complex.equivRealProdCLM z) j).support ⊆ closedBall 0 (2 * R) :=
  fun z hz => by
    have h1 := hs (a := c + Complex.equivRealProdCLM z) fun h => hz (congrFun h j)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.equivRealProdCLM_apply] at h1
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [two_mul]
    exact add_le_add ((norm_fst_le (z.re, z.im)).trans h1) ((norm_snd_le (z.re, z.im)).trans h1)

/-- Bounds for the components give one for a map into `ℂ^d`. -/
private theorem eLpNorm_le_of_forall {q b : ℝ≥0∞} (hq : 1 ≤ q) (hu : AEStronglyMeasurable u volume)
    (h : ∀ j, eLpNorm (fun x => u x j) q volume ≤ b) : eLpNorm u q volume ≤ d * b := by
  have h1 (j : Fin d) : AEStronglyMeasurable (fun x => u x j) volume :=
    (continuous_apply j).comp_aestronglyMeasurable hu
  calc eLpNorm u q volume ≤ eLpNorm (∑ j, fun x => ‖u x j‖) q volume := by
        refine eLpNorm_mono_real fun x => (pi_norm_le_iff_of_nonneg ?_).2 fun j => ?_
        · rw [Finset.sum_apply]
          positivity
        · rw [Finset.sum_apply]
          exact Finset.single_le_sum (f := fun j => ‖u x j‖) (fun i _ => norm_nonneg _)
            (Finset.mem_univ j)
    _ ≤ ∑ j, eLpNorm (fun x => ‖u x j‖) q volume := eLpNorm_sum_le (fun j _ => (h1 j).norm) hq
    _ ≤ ∑ _j : Fin d, b := Finset.sum_le_sum fun j _ => (eLpNorm_norm _).trans_le (h j)
    _ = _ := by simp

/-- **Weak solutions with data in `L²`** and support in a square of a given size are in all `L^q`
with finite `q`. -/
theorem exists_eLpNorm_le_of_weak (d : ℕ) (R : ℝ) {q : ℝ≥0} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ (c : ℝ × ℝ) {u g : ℝ × ℝ → Fin d → ℂ}, MemLp u 2 → MemLp g 2 →
      u.support ⊆ closedBall c R →
      (∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, w x • g x =
        -∫ x, (fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x))) →
      MemLp u q ∧ eLpNorm u q volume ≤ C * eLpNorm g 2 volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_weak_dbar (2 * R) hq
  refine ⟨d * C, fun c {u g} hu hg hs hw => ?_⟩
  have hT := measurePreserving_add c
  have h1 (j : Fin d) := hC ((hu.eval j).comp_measurePreserving hT)
    ((hg.eval j).comp_measurePreserving hT) (support_component_subset hs j) fun φ hφ hφc =>
      integral_smul_component c (hu.locallyIntegrable one_le_two)
        (hg.locallyIntegrable one_le_two) hw j hφ hφc
  have h2 (j : Fin d) : eLpNorm (fun x => u x j) q volume ≤ C * eLpNorm g 2 volume := by
    rw [← eLpNorm_comp_measurePreserving (hu.eval j).1 hT]
    refine (h1 j).2.trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_comp_measurePreserving (hg.eval j).1 hT]
    exact eLpNorm_mono fun x => norm_le_pi_norm (g x) j
  have h3 : eLpNorm u q volume ≤ (d * C : ℝ≥0) * eLpNorm g 2 volume := by
    rw [ENNReal.coe_mul, mul_assoc]
    exact eLpNorm_le_of_forall (one_le_two.trans (by exact_mod_cast hq)) hu.1 h2
  exact ⟨⟨hu.1, h3.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.2)⟩, h3⟩

/-- **Weak solutions with data in `L⁴`** and support in a square of a given size are continuous and
bounded. -/
theorem exists_enorm_le_of_weak (d : ℕ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ (c : ℝ × ℝ) {u g : ℝ × ℝ → Fin d → ℂ}, MemLp u 2 → MemLp g 4 →
      u.support ⊆ closedBall c R →
      (∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, w x • g x =
        -∫ x, (fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x))) →
      ∃ v : ℝ × ℝ → Fin d → ℂ, Continuous v ∧ u =ᵐ[volume] v ∧
        ∀ x, ‖v x‖ₑ ≤ C * eLpNorm g 4 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_le_of_weak_dbar (2 * R)
  refine ⟨C, fun c {u g} hu hg hs hw => ?_⟩
  have hT := measurePreserving_add c
  choose v hv huv hvC using fun j => hC ((hu.eval j).comp_measurePreserving hT)
    ((hg.eval j).comp_measurePreserving hT) (support_component_subset hs j) fun φ hφ hφc =>
      integral_smul_component c (hu.locallyIntegrable one_le_two)
        (hg.locallyIntegrable (by norm_num)) hw j hφ hφc
  set e := Complex.equivRealProdCLM
  refine ⟨fun x j => v j (e.symm (x - c)), continuous_pi fun j => (hv j).comp
    (e.symm.continuous.comp (continuous_id.sub continuous_const)), ?_, fun x => ?_⟩
  · have h1 : MeasurePreserving (fun x => e.symm (x - c)) volume volume :=
      (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
        (measurePreserving_sub_right volume c)
    filter_upwards [ae_all_iff.2 fun j => h1.quasiMeasurePreserving.ae (huv j)] with x hx
    refine funext fun j => Eq.trans ?_ (hx j)
    rw [Function.comp_apply, e.apply_symm_apply, add_sub_cancel]
  · rw [← edist_zero_right, edist_pi_le_iff]
    intro j
    rw [Pi.zero_apply, edist_zero_right]
    refine (hvC j _).trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_comp_measurePreserving (hg.eval j).1 hT]
    exact eLpNorm_mono fun x => norm_le_pi_norm (g x) j

/-- Cut-off functions about a point, with one bound for their derivatives. -/
private theorem exists_cutoff {r' r : ℝ} (hr' : 0 < r') (hr : r' < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ × ℝ, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ ball c r ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ closedBall c r', χ x = 1) ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ K := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨r', (r' + r) / 2, hr', by linarith⟩
  have hb : ContDiff ℝ ∞ (b : ℝ × ℝ → ℝ) := b.contDiff
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖fderiv ℝ (b : ℝ × ℝ → ℝ) x‖ ≤ K :=
    (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun c => ⟨fun x => b (x - c),
    hb.comp (contDiff_id.sub contDiff_const), ?_, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_,
    fun x => ?_⟩⟩
  · refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (show (r' + r) / 2 < r by linarith))
    have h1 : x - c ∈ ball 0 b.rOut := b.support_eq ▸ hx
    rw [mem_ball_zero_iff, ← dist_eq_norm] at h1
    exact h1.le
  · refine b.one_of_mem_closedBall ?_
    rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
  · rw [fderiv_comp_sub]
    exact hK _

/-- Maps with support in a set, bounded by a multiple of another one. -/
private theorem memLp_of_le {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {K : ℝ} {q : ℝ≥0∞}
    (hg : AEStronglyMeasurable g (volume.restrict S)) (h0 : ∀ x ∉ S, g x = 0)
    (hle : ∀ᵐ x ∂volume.restrict S, ‖g x‖ ≤ K * ‖u x‖) (hu : MemLp u q (volume.restrict S)) :
    MemLp g q ∧ eLpNorm g q volume ≤ ENNReal.ofReal K * eLpNorm u q (volume.restrict S) := by
  have h1 : S.indicator g = g := indicator_eq_self.2 fun x hx => by_contra fun h => hx (h0 x h)
  have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hle q
  rw [← h1, eLpNorm_indicator_eq_eLpNorm_restrict hS, memLp_indicator_iff_restrict hS]
  exact ⟨⟨hg, h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩, h2⟩

/-- The integrand of the weak equation `∂ₛu + i ∂ₜu = g` for a test function. -/
private def weakDbar (u g : ℝ × ℝ → Fin d → ℂ) (w : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Fin d → ℂ :=
  w x • g x + fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x)

/-- The equation for a solution that is cut off. -/
private theorem weakDbar_smul {w χ : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hχ : ContDiff ℝ ∞ χ)
    (x : ℝ × ℝ) :
    weakDbar (fun x => χ x • u x) (weakDbar u g χ) w x = weakDbar u g (fun x => w x * χ x) x := by
  have h1 (v : ℝ × ℝ) : fderiv ℝ (fun x => w x * χ x) x v =
      w x * fderiv ℝ χ x v + χ x * fderiv ℝ w x v := by
    rw [fderiv_fun_mul (hw.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    rfl
  simp only [weakDbar, h1]
  module

/-- The data of a solution that is cut off vanish off the support. -/
private theorem weakDbar_eq_zero {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hx : x ∉ tsupport χ) :
    weakDbar u g χ x = 0 := by
  simp [weakDbar, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]

/-- The data of a solution that is cut off are bounded by the solution. -/
private theorem norm_weakDbar_le {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {K a : ℝ} (hχ : χ x ∈ Icc 0 1)
    (hK : ‖fderiv ℝ χ x‖ ≤ K) (hg : ‖g x‖ ≤ a * ‖u x‖) :
    ‖weakDbar u g χ x‖ ≤ (a + 2 * K) * ‖u x‖ := by
  have h1 (v : ℝ × ℝ) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ x v • u x‖ ≤ K * ‖u x‖ := by
    rw [norm_smul]
    have h2 := ((fderiv ℝ χ x).le_opNorm v).trans_eq (by rw [hv, mul_one])
    exact mul_le_mul_of_nonneg_right (h2.trans hK) (norm_nonneg _)
  have h2 : ‖χ x • g x‖ ≤ a * ‖u x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hχ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans hg
  refine (norm_add₃_le ..).trans ?_
  rw [norm_smul I, Complex.norm_I, one_mul]
  linarith [h1 (1, 0) (by simp), h1 (0, 1) (by simp)]

/-- A solution on a set that is cut off solves the equation on the plane. -/
private theorem integral_weakDbar_smul {S : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ ⊆ S) (hχu : LocallyIntegrable fun x => χ x • u x)
    (hχg : LocallyIntegrable (weakDbar u g χ))
    (h : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ tsupport χ →
      ∫ x in S, weakDbar u g w x = 0) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) : ∫ x, w x • weakDbar u g χ x =
      -∫ x, (fderiv ℝ w x (1, 0) • (χ x • u x) + I • (fderiv ℝ w x (0, 1) • (χ x • u x))) := by
  have h1 (v : ℝ × ℝ) : Integrable fun x => fderiv ℝ w x v • (χ x • u x) :=
    hχu.integrable_smul_left_of_hasCompactSupport
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const) (hwc.fderiv_apply ℝ v)
  have h2 : Integrable fun x => fderiv ℝ w x (1, 0) • (χ x • u x) +
      I • (fderiv ℝ w x (0, 1) • (χ x • u x)) := (h1 _).add ((h1 _).smul I)
  have h3 := hχg.integrable_smul_left_of_hasCompactSupport hw.continuous hwc
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add h3 h2]
  have h4 : tsupport (fun x => w x * χ x) ⊆ tsupport χ := tsupport_mul_subset_right
  rw [← h _ (hw.mul hχ) hwc.mul_right h4, setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx => weakDbar_eq_zero fun h5 => hx (hχS (h4 h5))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [← weakDbar_smul hw hχ]
  exact (add_assoc _ _ _).symm

/-- The data of a solution that is cut off are measurable. -/
private theorem aestronglyMeasurable_weakDbar {μ : Measure (ℝ × ℝ)} (hu : AEStronglyMeasurable u μ)
    (hg : AEStronglyMeasurable g μ) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    AEStronglyMeasurable (weakDbar u g χ) μ := by
  have h1 (v : ℝ × ℝ) : AEStronglyMeasurable (fun x => fderiv ℝ χ x v • u x) μ :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.smul hu
  exact ((hχ.continuous.aestronglyMeasurable.smul hg).add (h1 _)).add ((h1 _).const_smul I)

/-- Maps with support in a square of a given size: lower exponents are bounded by higher ones. -/
private theorem exists_eLpNorm_le (d : ℕ) (r : ℝ) {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    ∃ C : ℝ≥0, ∀ (c : ℝ × ℝ) {g : ℝ × ℝ → Fin d → ℂ}, AEStronglyMeasurable g volume →
      (∀ x ∉ closedBall c r, g x = 0) → eLpNorm g p volume ≤ C * eLpNorm g q volume := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with rfl | hq
    · simp
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq))
      ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hq hpq) hq).2 hpq)
  refine ⟨(volume (closedBall (0 : ℝ × ℝ) r) ^ (1 / p.toReal - 1 / q.toReal)).toNNReal,
    fun c {g} hg h0 => ?_⟩
  have h1 : g.support ⊆ closedBall c r := fun x hx => by_contra fun h => hx (h0 x h)
  rw [← eLpNorm_restrict_eq_of_support_subset h1,
    ← eLpNorm_restrict_eq_of_support_subset (p := q) h1,
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hexp measure_closedBall_lt_top.ne),
    mul_comm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hg.restrict).trans_eq ?_
  rw [Measure.restrict_apply_univ]
  exact congrArg (eLpNorm g q (volume.restrict (closedBall c r)) * · ^ _)
    (Measure.addHaar_closedBall_center volume c r)

/-- **Weak solutions are regular** in the interior of a square, with one bound for all squares of
the same size. -/
private theorem exists_regular {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) {r' r a : ℝ}
    (ha : 0 ≤ a) (hr' : 0 < r') (hr : r' < r) : ∃ C : ℝ≥0, ∀ (c : ℝ × ℝ) {u g : ℝ × ℝ → Fin d → ℂ},
      let S := closedBall c r
      MemLp u 2 (volume.restrict S) → AEStronglyMeasurable g (volume.restrict S) →
      (∀ᵐ x ∂volume.restrict S, ‖g x‖ ≤ a * ‖u x‖) →
      (∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ ball c r →
        ∫ x in S, weakDbar u g w x = 0) →
      ∃ v v₁ v₂ : ℝ × ℝ → Fin d → ℂ, Continuous v ∧ (∀ᵐ x, x ∈ closedBall c r' → u x = v x) ∧
        HasWeakPartial univ (1, 0) v v₁ ∧ HasWeakPartial univ (0, 1) v v₂ ∧
        (∀ x, ‖v x‖ₑ ≤ C * eLpNorm u 2 (volume.restrict S)) ∧
        MemLp (fun x => (v₁ x, v₂ x)) p ∧ eLpNorm (fun x => (v₁ x, v₂ x)) p volume ≤
          C * eLpNorm u 2 (volume.restrict S) := by
  obtain ⟨K₁, hK₁, hχ₁⟩ := exists_cutoff (r' := (r' + r) / 2) (r := r) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂, hχ₂⟩ := exists_cutoff hr' (show r' < (r' + r) / 2 by linarith)
  set q : ℝ≥0 := max p.toNNReal 4
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_le_of_weak d r (q := q) (le_max_of_le_right (by norm_num))
  obtain ⟨C₂, hC₂⟩ := exists_enorm_le_of_weak d r
  obtain ⟨C₃, hC₃, -⟩ := exists_weak_dbar_regularity hp hp' d
  have hq4 : (4 : ℝ≥0∞) ≤ q := by exact_mod_cast le_max_right p.toNNReal 4
  have hpq : p ≤ q := by
    rw [← ENNReal.coe_toNNReal hp']
    exact_mod_cast le_max_left p.toNNReal 4
  obtain ⟨C₄, hC₄⟩ := exists_eLpNorm_le d r (by norm_num) hq4
  obtain ⟨C₅, hC₅⟩ := exists_eLpNorm_le d r (one_le_two.trans hp |>.trans_lt' zero_lt_one).ne' hpq
  set A₁ := (a + 2 * K₁).toNNReal
  set A₂ := (a + 2 * K₂).toNNReal
  refine ⟨(C₂ * C₄ + 2 * (C₃ * C₅)) * (A₂ * (C₁ * A₁)), ?_⟩
  intro c u g S hu hg hle hw
  obtain ⟨χ₁, hs₁, ht₁, h01₁, h1₁, hd₁⟩ := hχ₁ c
  obtain ⟨χ₂, hs₂, ht₂, h01₂, h1₂, hd₂⟩ := hχ₂ c
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have ht₁' : tsupport χ₁ ⊆ S := ht₁.trans ball_subset_closedBall
  have ht₂₁ {x : ℝ × ℝ} (hx : x ∈ tsupport χ₂) : χ₁ x = 1 := h1₁ x (ball_subset_closedBall (ht₂ hx))
  have ht₂' : tsupport χ₂ ⊆ ball c r := ht₂.trans (ball_subset_ball (by linarith))
  have ht₂S : tsupport χ₂ ⊆ S := ht₂'.trans ball_subset_closedBall
  have h0 {χ : ℝ × ℝ → ℝ} (ht : tsupport χ ⊆ S) (x : ℝ × ℝ) (hx : x ∉ S) : weakDbar u g χ x = 0 :=
    weakDbar_eq_zero fun h => hx (ht h)
  have hχu {χ : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (ht : tsupport χ ⊆ S) (h01 : ∀ x, χ x ∈ Icc 0 1) :
      MemLp (fun x => χ x • u x) 2 ∧ (fun x => χ x • u x).support ⊆ S := by
    have h1 (x : ℝ × ℝ) (hx : x ∉ S) : χ x • u x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (ht h), zero_smul]
    refine ⟨(memLp_of_le (g := fun x => χ x • u x) (K := 1) hS
      (hs.continuous.aestronglyMeasurable.smul hu.1) h1 (.of_forall fun x => ?_) hu).1,
      fun x hx => by_contra fun h => hx (h1 x h)⟩
    rw [norm_smul, Real.norm_of_nonneg (h01 x).1]
    exact mul_le_mul_of_nonneg_right (h01 x).2 (norm_nonneg _)
  -- first the solution is in `L^q` on a smaller square
  obtain ⟨h1, h1'⟩ := memLp_of_le hS (aestronglyMeasurable_weakDbar hu.1 hg hs₁) (h0 ht₁')
    (hle.mono fun x hx => norm_weakDbar_le (h01₁ x) (hd₁ x) hx) hu
  obtain ⟨h2, h2'⟩ := hχu hs₁ ht₁' h01₁
  obtain ⟨h3, h3'⟩ := hC₁ c h2 h1 h2' fun w h4 h5 => integral_weakDbar_smul hs₁ ht₁'
    (h2.locallyIntegrable one_le_two) (h1.locallyIntegrable one_le_two)
      (fun w h6 h7 h8 => hw w h6 h7 (h8.trans ht₁)) h4 h5
  -- so the data are in `L^q`, too
  obtain ⟨h4, h4'⟩ := memLp_of_le hS (K := a + 2 * K₂)
    (aestronglyMeasurable_weakDbar hu.1 hg hs₂) (h0 ht₂S) (hle.mono fun x hx => by
      by_cases h : x ∈ tsupport χ₂
      · rw [ht₂₁ h, one_smul]
        exact norm_weakDbar_le (h01₂ x) (hd₂ x) hx
      · rw [weakDbar_eq_zero h, norm_zero]
        positivity) (h3.restrict S)
  have h5 : eLpNorm (weakDbar u g χ₂) q volume ≤
      (A₂ * (C₁ * A₁) : ℝ≥0) * eLpNorm u 2 (volume.restrict S) := by
    refine h4'.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (h3'.trans (mul_le_mul_right h1' _))) _
  have h6 := hC₄ c h4.1 (h0 ht₂S)
  have h7 := hC₅ c h4.1 (h0 ht₂S)
  have h8 : MemLp (weakDbar u g χ₂) 4 :=
    ⟨h4.1, h6.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h4.2)⟩
  have h9 : MemLp (weakDbar u g χ₂) p :=
    ⟨h4.1, h7.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h4.2)⟩
  obtain ⟨h10, h10'⟩ := hχu hs₂ ht₂S h01₂
  have h11 := fun w h5 h6 => integral_weakDbar_smul (w := w) hs₂ ht₂S
    (h10.locallyIntegrable one_le_two) (h4.locallyIntegrable (one_le_two.trans (hp.trans hpq)))
      (fun w h6 h7 h8 => hw w h6 h7 (h8.trans ht₂')) h5 h6
  obtain ⟨v, hv, huv, hvC⟩ := hC₂ c h10 h8 h10' h11
  have h12 : MemLp (fun x => χ₂ x • u x) p := by
    have h13 (x : ℝ × ℝ) (hx : x ∉ S) : χ₂ x • u x = 0 := by_contra fun h => hx (h10' h)
    have h14 := (memLp_of_le (g := fun x => χ₂ x • u x) (K := 1) hS h10.1.restrict h13
      (.of_forall fun x => by
        by_cases h : x ∈ tsupport χ₂
        · rw [ht₂₁ h, one_smul, norm_smul, Real.norm_of_nonneg (h01₂ x).1]
          exact mul_le_mul_of_nonneg_right (h01₂ x).2 (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, norm_zero]
          positivity) (h3.restrict S)).1
    exact ⟨h10.1, (hC₅ c h10.1 h13).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h14.2)⟩
  obtain ⟨v₁, v₂, hv₁, hv₂, hw₁, hw₂, hn₁, hn₂⟩ := hC₃ _ _ h12 h9 h11
  refine ⟨v, v₁, v₂, hv, huv.mono fun x hx hxr => ?_, hw₁.congr (by simpa using huv) .rfl,
    hw₂.congr (by simpa using huv) .rfl, fun x => (hvC x).trans ?_, ?_⟩
  · exact ((congrArg (· • u x) (h1₂ x hxr)).trans (one_smul ℝ _)).symm.trans hx
  · rw [ENNReal.coe_mul, mul_assoc]
    refine (mul_le_mul_right h6 _).trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact mul_le_mul' (by exact_mod_cast le_self_add) h5
  · have h13 : eLpNorm (fun x => (v₁ x, v₂ x)) p volume ≤
        (2 * (C₃ * C₅) : ℝ≥0) * eLpNorm (weakDbar u g χ₂) q volume := by
      refine (eLpNorm_mono_real (g := fun x => ‖v₁ x‖ + ‖v₂ x‖) fun x => max_le
        (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))).trans ?_
      refine (eLpNorm_add_le hv₁.1.norm hv₂.1.norm (one_le_two.trans hp)).trans ?_
      rw [eLpNorm_norm, eLpNorm_norm, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc,
        ENNReal.coe_ofNat, two_mul]
      exact add_le_add (hn₁.trans (mul_le_mul_right h7 _)) (hn₂.trans (mul_le_mul_right h7 _))
    refine ⟨⟨hv₁.1.prodMk hv₂.1, h13.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h4.2)⟩,
      h13.trans ((mul_le_mul_right h5 _).trans ?_)⟩
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 (mul_le_mul_left le_add_self _)) _

/-- The part of order zero of the equation is measurable. -/
private theorem aestronglyMeasurable_apply {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : ContinuousOn B S)
    (hu : AEStronglyMeasurable u (volume.restrict S)) :
    AEStronglyMeasurable (fun x => -B x (u x)) (volume.restrict S) :=
  (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((hB.aestronglyMeasurable hS).prodMk hu)).neg

/-- **Regularity inside**: a square-integrable weak solution of `∂y/∂s + i ∂y/∂t + B y = 0` on a
square is continuous, with partial derivatives in `L^p`. -/
theorem exists_regular_of_weak {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) {r a : ℝ}
    (hr : 0 < r) : ∃ C : ℝ≥0, ∀ (c : ℝ × ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (y : ℝ × ℝ → Fin d → ℂ), ContinuousOn B (closedBall c r) → (∀ x ∈ closedBall c r, ‖B x‖ ≤ a) →
      MemLp y 2 (volume.restrict (closedBall c r)) →
      (∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ ball c r →
        ∫ x in closedBall c r, (fderiv ℝ w x (1, 0) • y x +
          I • (fderiv ℝ w x (0, 1) • y x) - w x • B x (y x)) = 0) →
      ∃ v v₁ v₂ : ℝ × ℝ → Fin d → ℂ, ContinuousOn v (closedBall c (r / 2)) ∧
        y =ᵐ[volume.restrict (closedBall c (r / 2))] v ∧
        HasWeakPartial (closedBall c (r / 2)) (1, 0) v v₁ ∧
        HasWeakPartial (closedBall c (r / 2)) (0, 1) v v₂ ∧
        (∀ x ∈ closedBall c (r / 2), ‖v x‖ₑ ≤ C * eLpNorm y 2 (volume.restrict (closedBall c r))) ∧
        MemLp (fun x => (v₁ x, v₂ x)) p (volume.restrict (closedBall c (r / 2))) ∧
        eLpNorm (fun x => (v₁ x, v₂ x)) p (volume.restrict (closedBall c (r / 2))) ≤
          C * eLpNorm y 2 (volume.restrict (closedBall c r)) := by
  obtain ⟨C, hC⟩ := exists_regular hp hp' d (abs_nonneg a) (half_pos hr) (half_lt_self hr)
  refine ⟨C, fun c B y hB hBa hy h => ?_⟩
  have hS : MeasurableSet (closedBall c r) := isClosed_closedBall.measurableSet
  obtain ⟨v, v₁, v₂, hv, hyv, h1, h2, hvC, h3, h4⟩ := hC c hy
    (aestronglyMeasurable_apply hS hB hy.1) (ae_restrict_of_forall_mem hS fun x hx => by
      rw [norm_neg]
      exact (B x).le_of_opNorm_le ((hBa x hx).trans (le_abs_self a)) _) fun w hw hwc hws => by
        rw [← h w hw hwc hws]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [weakDbar]
        module
  exact ⟨v, v₁, v₂, hv.continuousOn, (ae_restrict_iff' isClosed_closedBall.measurableSet).2 hyv,
    h1.mono (subset_univ _), h2.mono (subset_univ _), fun x _ => hvC x, h3.restrict _,
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h4⟩

/-- A solution on a rectangle that is cut off and reflected at the edge. -/
private theorem exists_reflectEdge {r : ℝ} {T : ℝ} {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχt : tsupport χ ⊆ ball (0, T) r) (h01 : ∀ x, χ x ∈ Icc 0 1) {K a : ℝ}
    (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) {σ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hσn : ∀ x, ‖σ x‖ = ‖x‖)
    (hσI : ∀ x, σ (I • x) = -(I • σ x)) {Q : Set (ℝ × ℝ)}
    (hQ : ∀ x, x ∈ Q ↔ 0 ≤ x.1 ∧ x ∈ closedBall (0, T) r) (hu : MemLp u 2 (volume.restrict Q))
    (hg : AEStronglyMeasurable g (volume.restrict Q))
    (hgu : ∀ᵐ x ∂volume.restrict Q, ‖g x‖ ≤ a * ‖u x‖)
    (h : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ tsupport χ →
      σ (∫ x in Q, weakDbar u g w x) = ∫ x in Q, weakDbar u g w x ∧
        (tsupport w ⊆ {x | 0 < x.1} → ∫ x in Q, weakDbar u g w x = 0)) :
    let u' := reflectEdge σ fun x => χ x • u x
    let g' := reflectEdge (-σ) (weakDbar u g χ)
    MemLp u' 2 ∧ eLpNorm u' 2 volume ≤ 2 * eLpNorm u 2 (volume.restrict Q) ∧ MemLp g' 2 ∧
      ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, weakDbar u' g' w x = 0 := by
  intro u' g'
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.1} with hH'
  have hHc : IsClosed H := isClosed_le continuous_const continuous_fst
  have hH := hHc.measurableSet
  have hQH : Q = H ∩ closedBall (0, T) r := ext hQ
  have hQm : MeasurableSet Q := hQH ▸ hH.inter isClosed_closedBall.measurableSet
  have h1 {x : ℝ × ℝ} (hx : x ∈ H) (hxQ : x ∉ Q) : x ∉ tsupport χ := fun h1 =>
    hxQ ((hQ x).2 ⟨hx, ball_subset_closedBall (hχt h1)⟩)
  have h2 {F : ℝ × ℝ → Fin d → ℂ} {K : ℝ} (hF : AEStronglyMeasurable F (volume.restrict Q))
      (h0 : ∀ x ∉ tsupport χ, F x = 0) (hFu : ∀ᵐ x ∂volume.restrict Q, ‖F x‖ ≤ K * ‖u x‖) :
      MemLp F 2 (volume.restrict H) ∧ eLpNorm F 2 (volume.restrict H) ≤
        ENNReal.ofReal K * eLpNorm u 2 (volume.restrict Q) := by
    have h3 : H.indicator F =ᵐ[volume.restrict Q] F :=
      (ae_restrict_iff' hQm).2 (.of_forall fun x hx => indicator_of_mem (s := H) ((hQ x).1 hx).1 F)
    rw [← memLp_indicator_iff_restrict hH, ← eLpNorm_indicator_eq_eLpNorm_restrict hH]
    refine memLp_of_le hQm (hF.congr h3.symm) (fun x hx => ?_) ?_ hu
    · by_cases hx' : x ∈ H
      · rw [indicator_of_mem hx', h0 x (h1 hx' hx)]
      · exact indicator_of_notMem hx' F
    · filter_upwards [h3, hFu] with x hx hx'
      rwa [hx]
  obtain ⟨h3, h3'⟩ := h2 (F := fun x => χ x • u x) (K := 1)
    (hχ.continuous.aestronglyMeasurable.smul hu.1)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]) (.of_forall fun x => by
      rw [norm_smul, Real.norm_of_nonneg (h01 x).1]
      exact mul_le_mul_of_nonneg_right (h01 x).2 (norm_nonneg _))
  obtain ⟨h4, -⟩ := h2 (aestronglyMeasurable_weakDbar hu.1 hg hχ) (fun x => weakDbar_eq_zero)
    (hgu.mono fun x hx => norm_weakDbar_le (h01 x) (hK x) hx)
  rw [ENNReal.ofReal_one, one_mul] at h3'
  have hu' : MemLp u' 2 := memLp_reflectEdge σ h3
  have hg' : MemLp g' 2 := memLp_reflectEdge (-σ) h4
  refine ⟨hu', (eLpNorm_reflectEdge_le one_le_two σ hσn h3.1).trans (mul_le_mul_right h3' _), hg',
    fun w hw hwc => ?_⟩
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
  have h5 {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
      edgeDefect J (fun x => χ x • u x) (weakDbar u g χ) w =
        ∫ x in Q, weakDbar u g (fun x => w x * χ x) x := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hH (hQH ▸ inter_subset_left)
      fun x hx => weakDbar_eq_zero fun h6 => h1 hx.1 hx.2 (tsupport_mul_subset_right h6)]
    exact integral_congr_ae (.of_forall fun x => weakDbar_smul hw hχ x)
  have h6 := integral_reflectEdge_weak_dbar J σ (fun x => by simp [J, hσI])
    ((locallyIntegrableOn_iff_locallyIntegrable_restrict hHc).2 (h3.locallyIntegrable one_le_two))
    ((locallyIntegrableOn_iff_locallyIntegrable_restrict hHc).2 (h4.locallyIntegrable one_le_two))
    (fun w hw hwc hws => by
      rw [h5 hw]
      exact (h _ (hw.mul hχ) hwc.mul_right tsupport_mul_subset_right).2
        (tsupport_mul_subset_left.trans hws))
    (fun w hw hwc => by
      rw [h5 hw]
      exact (h _ (hw.mul hχ) hwc.mul_right tsupport_mul_subset_right).1) hw hwc
  have h7 (v : ℝ × ℝ) : Integrable fun x => fderiv ℝ w x v • u' x :=
    (hu'.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const) (hwc.fderiv_apply ℝ v)
  have h8 : Integrable fun x => fderiv ℝ w x (1, 0) • u' x + J (fderiv ℝ w x (0, 1) • u' x) :=
    (h7 _).add (J.integrable_comp (h7 _))
  have h9 := (hg'.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hw.continuous hwc
  rw [eq_neg_iff_add_eq_zero, ← integral_add h9 h8] at h6
  rw [← h6]
  exact integral_congr_ae (.of_forall fun x => add_assoc _ _ _)

/-- **Regularity at an edge**: a square-integrable weak solution of `∂y/∂s + i ∂y/∂t + B y = 0`
which is real on an edge, in the weak sense, is continuous up to the edge, with partial derivatives
in `L^p`. -/
theorem exists_regular_of_weak_edge {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) {r a : ℝ}
    (hr : 0 < r) : ∃ C : ℝ≥0, ∀ (T : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (y : ℝ × ℝ → Fin d → ℂ), let Q (r : ℝ) : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (T - r) (T + r)
      ContinuousOn B (Q r) → (∀ x ∈ Q r, ‖B x‖ ≤ a) → MemLp y 2 (volume.restrict (Q r)) →
      (∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
        tsupport w ⊆ Iio r ×ˢ Ioo (T - r) (T + r) →
        let e : Fin d → ℂ := ∫ x in Q r, (fderiv ℝ w x (1, 0) • y x +
          I • (fderiv ℝ w x (0, 1) • y x) - w x • B x (y x))
        e ∈ realVectors d ∧ (tsupport w ⊆ Ioi 0 ×ˢ univ → e = 0)) →
      ∃ v v₁ v₂ : ℝ × ℝ → Fin d → ℂ, ContinuousOn v (Q (r / 2)) ∧
        y =ᵐ[volume.restrict (Q (r / 2))] v ∧ HasWeakPartial (Q (r / 2)) (1, 0) v v₁ ∧
        HasWeakPartial (Q (r / 2)) (0, 1) v v₂ ∧
        (∀ t ∈ Icc (T - r / 2) (T + r / 2), v (0, t) ∈ realVectors d) ∧
        (∀ x ∈ Q (r / 2), ‖v x‖ₑ ≤ C * eLpNorm y 2 (volume.restrict (Q r))) ∧
        MemLp (fun x => (v₁ x, v₂ x)) p (volume.restrict (Q (r / 2))) ∧
        eLpNorm (fun x => (v₁ x, v₂ x)) p (volume.restrict (Q (r / 2))) ≤
          C * eLpNorm y 2 (volume.restrict (Q r)) := by
  obtain ⟨K, hK, hχ⟩ := exists_cutoff (r' := 3 / 4 * r) (r := r) (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := exists_regular hp hp' d (r' := r / 2) (r := 2 / 3 * r) (abs_nonneg a)
    (half_pos hr) (by linarith)
  obtain ⟨σ, hσn, hσI, hσr⟩ := exists_conj_pi d
  refine ⟨2 * C, ?_⟩
  intro T B y Q hB hBa hy h
  obtain ⟨χ, hs, ht, h01, h1, hd⟩ := hχ (0, T)
  have hball (s : ℝ) (x : ℝ × ℝ) : x ∈ closedBall (0, T) s ↔ |x.1| ≤ s ∧ |x.2 - T| ≤ s := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero]
  have hQ (s : ℝ) (x : ℝ × ℝ) : x ∈ Q s ↔ 0 ≤ x.1 ∧ x ∈ closedBall (0, T) s := by
    rw [hball, abs_le, abs_le]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4, h5⟩
      exact ⟨h2, ⟨by linarith, h3⟩, by linarith, by linarith⟩
    · rintro ⟨h2, ⟨h3, h4⟩, h5, h6⟩
      exact ⟨⟨h2, h4⟩, by linarith, by linarith⟩
  have hQm (s : ℝ) : MeasurableSet (Q s) := measurableSet_Icc.prod measurableSet_Icc
  have hBy (x : ℝ × ℝ) (hx : x ∈ Q r) : ‖-B x (y x)‖ ≤ |a| * ‖y x‖ := by
    rw [norm_neg]
    exact (B x).le_of_opNorm_le ((hBa x hx).trans (le_abs_self a)) _
  obtain ⟨hu', hn', hg', hw'⟩ := exists_reflectEdge hs ht h01 hd hσn hσI (hQ r) hy
    (aestronglyMeasurable_apply (hQm r) hB hy.1) (ae_restrict_of_forall_mem (hQm r) hBy)
    fun w hw hwc hwt => by
      have h2 : ∫ x in Q r, weakDbar y (fun x => -B x (y x)) w x = ∫ x in Q r,
          (fderiv ℝ w x (1, 0) • y x + I • (fderiv ℝ w x (0, 1) • y x) - w x • B x (y x)) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [weakDbar]
        module
      rw [h2]
      obtain ⟨h3, h4⟩ := h w hw hwc fun x hx => by
        have h5 := ht (hwt hx)
        rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt,
          abs_lt] at h5
        exact ⟨h5.1.2, by linarith [h5.2.1], by linarith [h5.2.2]⟩
      exact ⟨(hσr _).2 h3, fun h5 => h4 fun x hx => ⟨h5 hx, trivial⟩⟩
  set u' := reflectEdge σ fun x => χ x • y x
  set g' := reflectEdge (-σ) (weakDbar y (fun x => -B x (y x)) χ)
  have h2 {x : ℝ × ℝ} (hx : x ∈ ball (0, T) (3 / 4 * r)) : χ x • y x = y x ∧
      weakDbar y (fun x => -B x (y x)) χ x = -B x (y x) := by
    have h3 : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz using h1 z (ball_subset_closedBall hz)
    simp [weakDbar, h3.self_of_nhds, h3.fderiv_eq]
  have hS {x : ℝ × ℝ} (hx : x ∈ closedBall (0, T) (2 / 3 * r)) : ‖g' x‖ ≤ |a| * ‖u' x‖ := by
    have h3 {z : ℝ × ℝ} (hz : 0 ≤ z.1) (hz' : z ∈ closedBall (0, T) (2 / 3 * r)) :
        ‖weakDbar y (fun x => -B x (y x)) χ z‖ ≤ |a| * ‖χ z • y z‖ := by
      obtain ⟨h4, h5⟩ := h2 (closedBall_subset_ball (by linarith) hz')
      rw [h4, h5]
      exact hBy z ((hQ r z).2 ⟨hz, closedBall_subset_closedBall (by linarith) hz'⟩)
    by_cases h4 : 0 ≤ x.1
    · simpa only [g', u', reflectEdge, if_pos h4] using h3 h4 hx
    · have h5 := h3 (z := (-x.1, x.2)) (by linarith [not_le.1 h4])
        ((hball _ _).2 (by simpa using (hball _ _).1 hx))
      simpa only [g', u', reflectEdge, if_neg h4, neg_apply, norm_neg, hσn] using h5
  obtain ⟨v, v₁, v₂, hv, huv, hw₁, hw₂, hvC, hL, hLC⟩ := hC (0, T) (hu'.restrict _) hg'.1.restrict
    (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet fun x => hS) fun w hw hwc hwt => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => weakDbar_eq_zero fun h3 =>
        hx (ball_subset_closedBall (hwt h3))]
      exact hw' w hw hwc
  have hN : C * eLpNorm u' 2 (volume.restrict (closedBall (0, T) (2 / 3 * r))) ≤
      (2 * C : ℝ≥0) * eLpNorm y 2 (volume.restrict (Q r)) := by
    rw [ENNReal.coe_mul, mul_comm (_ : ℝ≥0∞) (C : ℝ≥0∞), mul_assoc]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn') _
  refine ⟨v, v₁, v₂, hv.continuousOn, (ae_restrict_iff' (hQm _)).2 (huv.mono fun x hx hxQ => ?_),
    hw₁.mono (subset_univ _), hw₂.mono (subset_univ _), fun t ht => ?_,
    fun x _ => (hvC x).trans hN, hL.restrict _,
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hLC.trans hN)⟩
  · obtain ⟨h3, h4⟩ := (hQ _ x).1 hxQ
    rw [← hx h4]
    simp only [u', reflectEdge, if_pos h3]
    exact (h2 (closedBall_subset_ball (by linarith) h4)).1.symm
  · -- the reflected map is symmetric
    set U : Set (ℝ × ℝ) := Ioo 0 (r / 2) ×ˢ Ioo (T - r / 2) (T + r / 2)
    have hR : Continuous fun x : ℝ × ℝ => (-x.1, x.2) := continuous_fst.neg.prodMk continuous_snd
    have h3 : EqOn (fun x => v (-x.1, x.2)) (fun x => σ (v x)) U := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff'
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet).2 ?_) (isOpen_Ioo.prod isOpen_Ioo)
        (hv.comp hR).continuousOn (σ.continuous.comp hv).continuousOn
      filter_upwards [huv, measurePreserving_negFst.quasiMeasurePreserving.ae huv] with x h4 h5 hx
      have h6 := ((hQ _ x).1 ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩).2
      rw [← h4 h6, ← h5 ((hball _ _).2 (by simpa using (hball _ _).1 h6))]
      have h7 : 0 < x.1 := hx.1.1
      simp [u', reflectEdge, h7.le, h7.not_ge]
    have h4 : ((0 : ℝ), t) ∈ closure U := by
      rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
      exact ⟨⟨le_rfl, by linarith⟩, ht⟩
    have h5 := h3.closure (hv.comp hR) (σ.continuous.comp hv) h4
    simp only [neg_zero] at h5
    exact (hσr _).1 h5.symm

end FloerAnalysis.LP
