import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.PlaneSupport
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Finiteness.Basic

/-!
# From continuous weak derivatives to classical ones, and complex frames

Tools for the interior bootstrap of quasilinear Cauchy-Riemann systems: continuous weak partial
derivatives are classical, weak partial derivatives of pairs are pairs, and a finite dimensional
real space with a complex structure is `ℂ^d`.
-/

open MeasureTheory Set Metric Filter ContinuousLinearMap
open Complex (I)
open scoped Topology ENNReal NNReal Convolution ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

attribute [local instance] isAddHaarMeasure_plane

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A finite dimensional real space with a complex structure is `ℂ^d`. -/
theorem exists_complexFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) :
    ∃ (d : ℕ) (e : E ≃L[ℝ] (Fin d → ℂ)), ∀ v, e (J v) = I • e v := by
  set φ : ℂ →ₐ[ℝ] Module.End ℝ E :=
    Complex.lift ⟨J.toLinearMap, LinearMap.ext fun v => hJ v⟩ with hφ
  let _ : Module ℂ E := Module.compHom E φ.toRingHom
  have hsmul : ∀ (c : ℂ) (v : E), c • v = φ c v := fun c v => rfl
  have : IsScalarTower ℝ ℂ E := ⟨fun r c v => by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have : Module.Finite ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let L : E ≃ₗ[ℝ] (Fin (Module.finrank ℂ E) → ℂ) :=
    (Module.finBasis ℂ E).equivFun.restrictScalars ℝ
  refine ⟨_, L.toContinuousLinearEquiv, fun v => ?_⟩
  show (Module.finBasis ℂ E).equivFun (J v) = I • (Module.finBasis ℂ E).equivFun v
  rw [← map_smul, hsmul, hφ, Complex.lift_apply, Complex.liftAux_apply_I]
  rfl

/-- Weak partial derivatives of a pair are the pairs of the weak partial derivatives. -/
theorem HasWeakPartial.prodMk {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    {f' g' : ℝ × ℝ → W} (h : HasWeakPartial U v f g) (h' : HasWeakPartial U v f' g') :
    HasWeakPartial U v (fun x => (f x, f' x)) (fun x => (g x, g' x)) := by
  intro w hw hc hs
  obtain ⟨h₁, h₂, he⟩ := h w hw hc hs
  obtain ⟨h₁', h₂', he'⟩ := h' w hw hc hs
  simp only [Prod.smul_mk]
  refine ⟨h₁.prodMk h₁', h₂.prodMk h₂', ?_⟩
  rw [integral_pair h₁ h₁', integral_pair h₂ h₂', he, he', Prod.neg_mk]

/-- A continuous map on an open set with continuous weak partial derivatives is `C¹`, and these
are its derivatives. -/
theorem contDiffOn_one_of_hasWeakPartial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f a b : ℝ × ℝ → V}
    (hf : ContinuousOn f U) (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hwa : HasWeakPartial U (1, 0) f a) (hwb : HasWeakPartial U (0, 1) f b) :
    ContDiffOn ℝ 1 f U ∧ ∀ z ∈ U, fderiv ℝ f z = planeMap (a z) (b z) := by
  have key : ∀ z ∈ U, HasFDerivAt f (planeMap (a z) (b z)) z := by
    intro z₀ hz₀
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
    set r := R / 3 with hr_def
    have hr : 0 < r := by positivity
    set K := closedBall z₀ (2 * r)
    have hKU : K ⊆ U := fun x hx => hRU (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKm : MeasurableSet K := measurableSet_closedBall
    have hint : ∀ {h : ℝ × ℝ → V}, ContinuousOn h U → LocallyIntegrable (K.indicator h) := fun hh =>
      ((integrable_indicator_iff hKm).2 ((hh.mono hKU).integrableOn_compact hK)).locallyIntegrable
    set k : ℕ → ℝ × ℝ → ℝ := fun n => (shrinkingBump n).normed volume with hk
    set T : (ℝ × ℝ → V) → ℕ → ℝ × ℝ → V :=
      fun h n => k n ⋆[lsmul ℝ ℝ, volume] K.indicator h with hT
    have hball : ∀ z ∈ ball z₀ r, ∀ y, dist y z < r → y ∈ K := fun z hz y hy => by
      have := dist_triangle y z z₀
      rw [mem_ball] at hz
      exact mem_closedBall.2 (by linarith)
    have hrout : ∀ᶠ n in atTop, (shrinkingBump n).rOut < r :=
      tendsto_shrinkingBump_rOut.eventually (gt_mem_nhds hr)
    have hunif : ∀ {h : ℝ × ℝ → V}, ContinuousOn h U →
        TendstoUniformlyOn (T h) h atTop (ball z₀ r) := by
      intro h hh
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1
        (hK.uniformContinuousOn_of_continuous (hh.mono hKU)) (ε / 2) (half_pos hε)
      filter_upwards [tendsto_shrinkingBump_rOut.eventually (gt_mem_nhds (lt_min hη hr))]
        with n hn z hz
      have hzK : z ∈ K := hball z hz z (by simpa using hr)
      rw [← indicator_of_mem hzK h, dist_comm]
      refine lt_of_le_of_lt ((shrinkingBump n).dist_normed_convolution_le
        (hint hh).aestronglyMeasurable fun y hy => ?_) (half_lt_self hε)
      have hy' : dist y z < min η r := lt_trans (mem_ball.1 hy) hn
      have hyK : y ∈ K := hball z hz y (hy'.trans_le (min_le_right _ _))
      rw [indicator_of_mem hyK, indicator_of_mem hzK]
      exact (hηu y hyK z hzK (hy'.trans_le (min_le_left _ _))).le
    have hsm : ∀ n, ContDiff ℝ 1 (T f n) := fun n =>
      (shrinkingBump n).hasCompactSupport_normed.contDiff_convolution_left _
        (shrinkingBump n).contDiff_normed (hint hf)
    have hfd : ∀ᶠ n in atTop, EqOn (fderiv ℝ (T f n))
        (fun z => planeMap (T a n z) (T b n z)) (ball z₀ r) := by
      filter_upwards [hrout] with n hn z hz
      have hx : closedBall z (shrinkingBump n).rOut ⊆ interior K := by
        rw [interior_closedBall _ (by positivity : (2 : ℝ) * r ≠ 0)]
        intro y hy
        have h1 := mem_closedBall.1 hy
        have h2 := dist_triangle y z z₀
        rw [mem_ball] at hz ⊢
        linarith
      conv_lhs => rw [← planeMap_apply_basis (fderiv ℝ (T f n) z)]
      simp only [hT, hk]
      rw [LP.fderiv_mollified_eq_of_hasWeakPartial hKm (hwa.mono hKU) (hint hf) _ hx,
        LP.fderiv_mollified_eq_of_hasWeakPartial hKm (hwb.mono hKU) (hint hf) _ hx]
    have hG : TendstoUniformlyOn (fun n => fderiv ℝ (T f n)) (fun z => planeMap (a z) (b z))
        atTop (ball z₀ r) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hfd, Metric.tendstoUniformlyOn_iff.1 (hunif ha) (ε / 2) (half_pos hε),
        Metric.tendstoUniformlyOn_iff.1 (hunif hb) (ε / 2) (half_pos hε)] with n hn hna hnb z hz
      rw [hn hz, dist_eq_norm]
      have e : planeMap (a z) (b z) - planeMap (T a n z) (T b n z) =
          planeMap (a z - T a n z) (b z - T b n z) := by ext <;> simp [planeMap]
      rw [e]
      have h1 := hna z hz
      have h2 := hnb z hz
      rw [dist_eq_norm] at h1 h2
      linarith [norm_planeMap_le (a z - T a n z) (b z - T b n z)]
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hG
      (fun n x _ => ((hsm n).differentiable one_ne_zero x).hasFDerivAt)
      (fun x hx => (hunif hf).tendsto_at hx) (mem_ball_self hr)
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2
    ⟨fun z hz => (key z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩,
    fun z hz => (key z hz).fderiv⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ fun z hz => (key z hz).fderiv
  exact (((smulRightL ℝ (ℝ × ℝ) V) (fst ℝ ℝ ℝ)).continuous.comp_continuousOn ha).add
    (((smulRightL ℝ (ℝ × ℝ) V) (snd ℝ ℝ ℝ)).continuous.comp_continuousOn hb)

end FloerAnalysis.GLUA
