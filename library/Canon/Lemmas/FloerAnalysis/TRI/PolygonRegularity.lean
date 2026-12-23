/-
A holomorphic map of the disc with totally real boundary conditions at a boundary point and at a
corner.
-/
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts

/-!
# Polygons at their edges and at their corners

A map of the closed disc that is continuous, is holomorphic inside for a family of structures
depending on the point and sends an arc of the circle into a totally real set is smooth up to that
arc: the point is brought to the origin of the strip by a turn.  At a corner, where the family is a
path of the strip coordinate, it converges exponentially with all derivatives in that coordinate.
Both statements ask nothing away from the point, so they serve for polygons with any number of
corners.

## Main results

* `FloerAnalysis.contMDiffWithinAt_circle`: smoothness at a point of the circle.
* `FloerAnalysis.convergesExponentially_corner`: convergence at a corner.
-/

open Complex Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open TorusChart (changeCoords IsStraightening)
open HeegaardFloer.PathCoefficients (coefficients)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {f : ℂ → X}

/-- A map that is continuous on the closed disc is continuous in a turned chart on the closed
strip. -/
theorem continuousOn_cornerForm {r : ℂ} (hr : ‖r‖ = 1)
    (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    ContinuousOn (cornerForm r f) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  hf.comp (fun _ hp => (contDiffAt_discChart_coord hp.1).continuousAt.continuousWithinAt)
    fun _ hp => mem_closedBall_zero_iff.2 (norm_discChart_le hr (by rw [re_coord]; exact hp.1))

/-- Near a corner the coordinates are far out in the end, uniformly in `s`. -/
theorem exists_mapsTo_cornerForm {r : ℂ} (hr : ‖r‖ = 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hf : ContinuousOn f (Metric.closedBall 0 1)) {U : Set X} (hU : U ∈ 𝓝 (f (r * (τ * I)))) :
    ∃ R, MapsTo (fun p => cornerForm r f (p.1, τ * p.2)) (halfStrip R) U := by
  have hmem : r * (τ * I) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    rcases hτ with rfl | rfl <;> simp [hr]
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hf _ hmem hU)
  have hpre : (fun z => r * z) ⁻¹' W ∈ 𝓝 ((τ : ℂ) * I) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hW
  have hmain : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → stripMap (p.1 + p.2 * I) ∈ (fun z => r * z) ⁻¹' W →
      cornerForm r f p ∈ U := fun p hp h => hsub ⟨h,
    mem_closedBall_zero_iff.2 (norm_discChart_le hr (by rw [re_coord]; exact hp))⟩
  rcases hτ with rfl | rfl
  · obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_top (by simpa using hpre)
    exact ⟨R, fun p hp => hmain _ hp.1 (hR _ (by rw [re_coord]; exact hp.1)
      (by rw [im_coord, one_mul]; exact hp.2))⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_bot (by simpa using hpre)
    exact ⟨R, fun p hp => hmain _ hp.1 (hR _ (by rw [re_coord]; exact hp.1)
      (by rw [im_coord, neg_one_mul, neg_neg]; exact hp.2))⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Smoothness at a point of the circle.**  Near the point `z₀` the family is smooth up to the
circle and `f` sends the circle into `T`; at `f z₀` the set `T` is straightened for the constant
path at `J z₀`. -/
theorem contMDiffWithinAt_circle {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {N : Set ℂ} (hN : N ∈ 𝓝 z₀)
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.ball 0 1))
    (hJ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∈ N ∨ ‖z‖ < 1 →
      ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v)
    (hJd : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((Metric.closedBall 0 1 ∩ N) ×ˢ univ))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    {T : Set X} (hedge : ∀ z ∈ N, ‖z‖ = 1 → f z ∈ T) {P : E →L[ℝ] W}
    {G : OpenPartialHomeomorph E E} (hstr : IsStraightening (fun _ => J z₀) (f z₀) T P G) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.closedBall 0 1) z₀ := by
  set r : ℂ := -z₀ with hrdef
  have hr : ‖r‖ = 1 := by rw [hrdef, norm_neg, hz₀]
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  set D : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => discChart r (p.1 + p.2 * I)) ⁻¹' N with hDdef
  have hp₀ : discChart r (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) = z₀ := by
    simp [discChart, hrdef, stripMap_zero_eq]
  have hD : D ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (contDiffAt_discChart_coord (r := r) (p := (0, 0)) ⟨le_rfl, zero_le_one⟩).continuousAt
      |>.preimage_mem_nhds (hp₀.symm ▸ hN)
  have hball : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ univ →
      discChart r (p.1 + p.2 * I) ∈ Metric.closedBall (0 : ℂ) 1 := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_discChart_le hr (by rw [re_coord]; exact hp.1))
  have hval : cornerForm r f (0, 0) = f z₀ := congrArg f hp₀
  have hcm : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (cornerForm r f)
      (Icc (0 : ℝ) 1 ×ˢ univ) (0, 0) :=
    MapChart.contMDiffWithinAt_edge hstr (K := fun p => J (discChart r (p.1 + p.2 * I)))
      (c := 0) (ε := 1) (Or.inl ⟨rfl, rfl⟩) (s₀ := 0) ⟨le_rfl, zero_le_one⟩
      (congrArg J hp₀).symm hD
      (fun p hp => hJ _ (hball p hp.1) (Or.inl hp.2))
      ((contDiffOn_coefficients_family hJd (f z₀)).comp (f := fun a : (ℝ × ℝ) × E =>
          (discChart r (a.1.1 + a.1.2 * I), a.2))
        (fun a ha => ((contDiffAt_discChart_coord ha.1.1.1).comp a contDiffAt_fst).contDiffWithinAt
          |>.prodMk contDiffWithinAt_snd)
        fun a ha => ⟨⟨hball a.1 ha.1.1, ha.1.2⟩, ha.2⟩)
      ((continuousOn_cornerForm hr hf).mono inter_subset_left)
      (fun p _ hp => contMDiffAt_cornerForm hr hsm hp)
      (fun t ht => hedge _ ht (by
        rw [discChart, norm_mul, hr, one_mul]
        exact norm_stripMap_of_re_eq_zero (by simp)))
      (fun p _ hp => mfderiv_cornerForm_equation hr
        (fun z hz => hJ z (Metric.ball_subset_closedBall hz) (Or.inr (mem_ball_zero_iff.1 hz)))
        hsm heq hp)
      (hval.symm ▸ MapChart.mem_coordsSource_self hstr.mem hstr.apply_zero)
  -- back to the disc
  set inv : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (stripInv (r⁻¹ * z)) with hinv
  have hm1 : r⁻¹ * z₀ = -1 := by
    rw [hrdef, inv_neg, neg_mul, inv_mul_cancel₀ (fun h => by simp [h] at hz₀)]
  have hI : (-1 : ℂ) ≠ -I ∧ (-1 : ℂ) ≠ I :=
    ⟨fun h => by simpa using congrArg Complex.re h, fun h => by simpa using congrArg Complex.re h⟩
  have hinv₀ : inv z₀ = (0, 0) := by
    simp only [hinv, hm1, ← stripMap_zero_eq, stripInv_stripMap (w := 0) (by simp), map_zero]
    rfl
  have hslit : halfPlanePoint (-1) ∈ slitPlane := by
    rw [← stripMap_zero_eq,
      halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero (w := 0) (by simp) (by simp))]
    simp [mem_slitPlane_iff]
  have hinvd : ContDiffAt ℝ ∞ inv z₀ := by
    refine Complex.equivRealProdCLM.contDiff.contDiffAt.comp z₀ (f := fun z => stripInv (r⁻¹ * z)) ?_
    exact (StripDisc.contDiffAt_stripInv (z := r⁻¹ * z₀) (hm1 ▸ hI.1) (hm1 ▸ hslit)).comp z₀
      (f := fun z : ℂ => r⁻¹ * z) (contDiffAt_const.mul contDiffAt_id)
  have hmaps : MapsTo inv (Metric.closedBall 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz =>
    ⟨by
      simpa [hinv] using StripDisc.re_stripInv_mem (z := r⁻¹ * z) (mem_closedBall_zero_iff.2 (by
        rw [norm_mul, norm_inv, hr, inv_one, one_mul]; exact mem_closedBall_zero_iff.1 hz)),
      trivial⟩
  have hev : ∀ᶠ z in 𝓝 z₀, f z = cornerForm r f (inv z) := by
    have hne : ∀ᶠ z in 𝓝 z₀, r⁻¹ * z ≠ -I ∧ r⁻¹ * z ≠ I :=
      ((continuous_const.mul continuous_id).continuousAt.eventually_ne (by
          simpa [hm1] using hI.1)).and
        ((continuous_const.mul continuous_id).continuousAt.eventually_ne (by
          simpa [hm1] using hI.2))
    filter_upwards [hne] with z hz
    simp only [cornerForm, discChart, hinv, equivRealProdCLM_apply, re_add_im,
      StripDisc.stripMap_stripInv hz.2 hz.1, mul_inv_cancel_left₀ hr0]
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cornerForm r f ∘ inv)
      (Metric.closedBall 0 1) z₀ :=
    (hinv₀.symm ▸ hcm).comp z₀ hinvd.contDiffWithinAt.contMDiffWithinAt hmaps
  exact hcomp.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

/-- **Convergence at a corner.**  In the chart turned by `r` the corner `r τ i` is the end
`τ t → +∞`; there the family is the path `L` and the two edges lie in `T₀` and `T₁`, straightened
at the corner with a form that tames `L` and vanishes on both. -/
theorem convergesExponentially_corner {r : ℂ} (hr : ‖r‖ = 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.ball 0 1))
    (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I =
      J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    {L : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hL : IsAlmostComplexPath 𝓘(ℝ, E) L) {R₀ : ℝ}
    (hJL : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → R₀ < τ * p.2 →
      J (discChart r (p.1 + p.2 * I)) = L p.1)
    {T₀ T₁ : Set X} (hedge₀ : ∀ t, R₀ ≤ τ * t → cornerForm r f (0, t) ∈ T₀)
    (hedge₁ : ∀ t, R₀ ≤ τ * t → cornerForm r f (1, t) ∈ T₁)
    {P₀ P₁ : E →L[ℝ] W} {G : OpenPartialHomeomorph E E}
    (hs₀ : IsStraightening L (f (r * (τ * I))) T₀ P₀ G)
    (hs₁ : IsStraightening L (f (r * (τ * I))) T₁ P₁ G)
    (hd : Disjoint P₀.ker P₁.ker) {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ v w, Ω v w = -Ω w v)
    (hΩ₀ : ∀ v w, P₀ v = 0 → P₀ w = 0 → Ω v w = 0)
    (hΩ₁ : ∀ v w, P₁ v = 0 → P₁ w = 0 → Ω v w = 0) {k : ℝ} (hk : 0 < k)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v,
      k * ‖v‖ ^ 2 ≤ Ω v (changeCoords (coefficients L (f (r * (τ * I)))) G (s, z) v)) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => cornerForm r f (p.1, τ * p.2))
      (f (r * (τ * I))) := by
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hback : ∀ t : ℝ, τ * (τ * t) = t := fun t => by rw [← mul_assoc, hττ, one_mul]
  refine MapChart.convergesExponentially_end hL hs₀ hs₁ hd hΩ hΩ₀ hΩ₁ hk htame hττ (R₀ := R₀)
    ((continuousOn_cornerForm hr hf).comp (Continuous.continuousOn (by fun_prop))
      fun _ hp => ⟨hp.1, trivial⟩)
    (fun _ hp => contMDiffAt_cornerForm hr hsm hp.1)
    (fun t ht => hedge₀ _ (by rwa [hback])) (fun t ht => hedge₁ _ (by rwa [hback]))
    (fun p hp => ?_) fun U hU => exists_mapsTo_cornerForm hr hτ hf hU
  have h := mfderiv_cornerForm_equation hr hJ hsm heq (p := (p.1, τ * p.2)) hp.1
  rwa [hJL (p.1, τ * p.2) hp.1 (by rw [hback]; exact hp.2)] at h

end FloerAnalysis
