/-
A small change of coordinates makes a continuously differentiable chart smooth on a compact set.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Smoothing a core

A map from a vector space into a manifold that is continuously differentiable with bijective
differentials becomes smooth near a compact set when it is composed with a change of coordinates
near the identity, together with its derivative, and equal to it outside a given neighbourhood;
where the map was smooth it stays so.

Route: over finitely many small balls read the map in a chart, blend it with a nearby smooth map
and pull the result back by the inverse of the reading.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_core_smoothing`: the change of coordinates.
-/

open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff Manifold Convolution

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A continuously differentiable function with compact support has a smooth function uniformly
near it with its derivative. -/
theorem exists_contDiff_near {F : E → E'} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ s : E → E', ContDiff ℝ ∞ s ∧
      ∀ y, ‖s y - F y‖ ≤ δ ∧ ‖fderiv ℝ s y - fderiv ℝ F y‖ ≤ δ := by
  borelize E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  obtain ⟨r₀, hr₀, h₀⟩ :=
    Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hF.continuous) δ hδ
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.uniformContinuous_iff.1
    ((hc.fderiv ℝ).uniformContinuous_of_continuous (hF.continuous_fderiv (by simp))) δ hδ
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  let b : ContDiffBump (0 : E) := ⟨min r₀ r₁ / 2, min r₀ r₁, half_pos hr, half_lt_self hr⟩
  refine ⟨b.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F,
    b.hasCompactSupport_normed.contDiff_convolution_left (n := ⊤) _ b.contDiff_normed
      hF.continuous.locallyIntegrable, fun y => ⟨?_, ?_⟩⟩
  · rw [← dist_eq_norm]
    exact b.dist_normed_convolution_le hF.continuous.aestronglyMeasurable fun z hz =>
      (h₀ ((mem_ball.1 hz).trans_le (min_le_left _ _))).le
  · rw [(hc.hasFDerivAt_convolution_right (μ := μ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (b.continuous_normed (μ := μ)).locallyIntegrable hF y).fderiv, ← dist_eq_norm]
    refine le_of_eq_of_le ?_ (b.dist_normed_convolution_le (μ := μ) (x₀ := y)
      (hF.continuous_fderiv (by simp)).aestronglyMeasurable fun z hz =>
        (h₁ ((mem_ball.1 hz).trans_le (min_le_right _ _))).le)
    exact congrArg (dist · _) (integral_congr_ae (Eventually.of_forall fun t => by ext v; simp))

omit [FiniteDimensional ℝ E'] in
/-- A perturbation of the identity by less than one is bijective. -/
theorem bijective_of_norm_sub_id_lt {A : E →L[ℝ] E}
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ < 1) : Bijective A := by
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    by_contra hne
    have h := (A - ContinuousLinearMap.id ℝ E).le_opNorm v
    rw [sub_apply, ContinuousLinearMap.id_apply, hv, zero_sub, norm_neg] at h
    nlinarith [norm_pos_iff.2 hne]
  exact ⟨hinj, (A : E →ₗ[ℝ] E).injective_iff_surjective.1 hinj⟩

omit [FiniteDimensional ℝ E'] in
/-- A continuously differentiable perturbation of the identity with small derivative is
bijective. -/
theorem bijective_of_norm_fderiv_sub_id_le {g : E → E} (hg : ContDiff ℝ 1 g)
    (hd : ∀ y, ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) : Bijective g := by
  obtain ⟨K, -, hl, hr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := 1) one_ne_zero
    (g := fun y => g y - y) (hg.sub contDiff_id) (c := 1 / 2)
    (by rw [← NNReal.coe_lt_coe]; norm_num) fun y => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      refine le_of_eq_of_le (congrArg norm ?_) ((hd y).trans (by norm_num))
      exact ((hg.differentiable one_ne_zero y).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
  have e : (fun y => y + (g y - y)) = g := funext fun y => by abel
  rw [e] at hl hr
  exact ⟨hl.injective, hr.surjective⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {W : Type*}
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] {φ : E → W} {O : Set E}

omit [FiniteDimensional ℝ E'] in
/-- Near each point the map is read in a chart by a homeomorphism with continuously
differentiable inverse. -/
theorem exists_reading (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ O)
    (hbij : ∀ y ∈ O, Bijective (mfderiv 𝓘(ℝ, E) I φ y)) {x : E} (hx : x ∈ O) :
    ∃ e : OpenPartialHomeomorph E E', x ∈ e.source ∧ e.source ⊆ O ∧
      MapsTo φ e.source (extChartAt I (φ x)).source ∧
      (∀ y ∈ e.source, e y = extChartAt I (φ x) (φ y)) ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  set ψ := extChartAt I (φ x)
  set V := O ∩ φ ⁻¹' ψ.source
  have hV : IsOpen V := hφ.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source _)
  set f : E → E' := ψ ∘ φ
  have hfV : ContDiffOn ℝ 1 f V := by
    refine contMDiffOn_iff_contDiffOn.1 (fun y hy => ?_)
    exact ((contMDiffAt_extChartAt' (n := 1)
      (by simpa [ψ] using hy.2)).comp y (hφ.contMDiffAt (hO.mem_nhds hy.1))).contMDiffWithinAt
  have hb : ∀ y ∈ V, Bijective (fderiv ℝ f y) := fun y hy => by
    have hsrc : φ y ∈ (chartAt H (φ x)).source := by simpa [ψ] using hy.2
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (mdifferentiableAt_extChartAt hsrc)
      ((hφ.contMDiffAt (hO.mem_nhds hy.1)).mdifferentiableAt one_ne_zero)]
    exact ((isInvertible_mfderiv_extChartAt hy.2).bijective).comp (hbij y hy.1)
  let L : ∀ y ∈ V, E ≃L[ℝ] E' := fun y hy =>
    (LinearEquiv.ofBijective (fderiv ℝ f y : E →ₗ[ℝ] E') (hb y hy)).toContinuousLinearEquiv
  have hL : ∀ y (hy : y ∈ V), HasFDerivAt f (L y hy : E →L[ℝ] E') y := fun y hy => by
    refine ((hfV.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hxV : x ∈ V := ⟨hx, mem_extChartAt_source _⟩
  have hs := (hfV.contDiffAt (hV.mem_nhds hxV)).hasStrictFDerivAt' (hL x hxV) one_ne_zero
  let e := (hs.toOpenPartialHomeomorph f).restrOpen V hV
  have hef : (e : E → E') = f := rfl
  have hsub : e.source ⊆ V := inter_subset_right
  refine ⟨e, ⟨hs.mem_toOpenPartialHomeomorph_source, hxV⟩, hsub.trans inter_subset_left,
    fun y hy => (hsub hy).2, fun y _ => rfl, hef ▸ hfV.mono hsub, fun a ha => ?_⟩
  have hay := hsub (e.map_target ha)
  exact (e.contDiffAt_symm ha (hL _ hay) (hfV.contDiffAt (hV.mem_nhds hay))).contDiffWithinAt

/-- **One ball.**  A change of coordinates is changed a little, together with its derivative, so
that the map becomes smooth on a ball and stays so where it was smooth. -/
theorem exists_smoothing_step {x : E} {r : ℝ} (hr : 0 < r) {L : Set E}
    (hL : closedBall x (2 * r) ⊆ L) {e : OpenPartialHomeomorph E E'}
    (hes : MapsTo φ e.source (extChartAt I (φ x)).source)
    (hef : ∀ y ∈ e.source, e y = extChartAt I (φ x) (φ y)) (he1 : ContDiffOn ℝ 1 e e.source)
    (he1' : ContDiffOn ℝ 1 e.symm e.target) {g : E → E} (hg : ContDiff ℝ 1 g)
    (hgL : ∀ y ∉ L, g y = y) (hmaps : MapsTo g (closedBall x (4 * r)) e.source) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g' : E → E, ContDiff ℝ 1 g' ∧ (∀ y ∉ L, g' y = y) ∧
      (∀ y, ‖g' y - g y‖ ≤ ε ∧ ‖fderiv ℝ g' y - fderiv ℝ g y‖ ≤ ε) ∧
      (∀ y ∈ ball x r, ContMDiffAt 𝓘(ℝ, E) I ∞ (φ ∘ g') y) ∧
      ∀ y, ContMDiffAt 𝓘(ℝ, E) I ∞ (φ ∘ g) y → ContMDiffAt 𝓘(ℝ, E) I ∞ (φ ∘ g') y := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set ψ := extChartAt I (φ x)
  set B := closedBall x (2 * r)
  set Ω := g ⁻¹' e.source
  have hΩ : IsOpen Ω := e.open_source.preimage hg.continuous
  have hBΩ : B ⊆ Ω := fun y hy => hmaps (closedBall_subset_closedBall (by linarith) hy)
  set f : E → E' := e ∘ g
  have hf : ContDiffOn ℝ 1 f Ω := he1.comp hg.contDiffOn fun y hy => hy
  -- the compact graph of the unperturbed step
  set U : Set (E × E' × (E →L[ℝ] E')) :=
    {p | p.1 ∈ Ω ∧ f p.1 + p.2.1 ∈ e.target}
  have hU : IsOpen U := by
    have hc : ContinuousOn (fun p : E × E' × (E →L[ℝ] E') => f p.1 + p.2.1)
        {p | p.1 ∈ Ω} :=
      (hf.continuousOn.comp continuousOn_fst fun p hp => hp).add
        (continuous_fst.comp continuous_snd).continuousOn
    exact hc.isOpen_inter_preimage (hΩ.preimage continuous_fst) e.open_target
  let Φ₁ : E × E' × (E →L[ℝ] E') → E := fun p => e.symm (f p.1 + p.2.1) - g p.1
  let Φ₂ : E × E' × (E →L[ℝ] E') → (E →L[ℝ] E) := fun p =>
    (fderiv ℝ e.symm (f p.1 + p.2.1)).comp (fderiv ℝ f p.1 + p.2.2) - fderiv ℝ g p.1
  have hΦ₁ : ContinuousOn Φ₁ U :=
    (e.continuousOn_symm.comp ((hf.continuousOn.comp continuousOn_fst fun p hp => hp.1).add
      (continuous_fst.comp continuous_snd).continuousOn) fun p hp => hp.2).sub
      (hg.continuous.comp continuous_fst).continuousOn
  have hΦ₂ : ContinuousOn Φ₂ U := by
    refine (ContinuousOn.clm_comp ?_ ?_).sub
      ((hg.continuous_fderiv (by simp)).comp continuous_fst).continuousOn
    · exact (he1'.continuousOn_fderiv_of_isOpen e.open_target le_rfl).comp
        ((hf.continuousOn.comp continuousOn_fst fun p hp => hp.1).add
          (continuous_fst.comp continuous_snd).continuousOn) fun p hp => hp.2
    · exact ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp continuousOn_fst
        fun p hp => hp.1).add (continuous_snd.comp continuous_snd).continuousOn
  set G := U ∩ (fun p => (Φ₁ p, Φ₂ p)) ⁻¹' (ball 0 ε ×ˢ ball 0 ε)
  have hG : IsOpen G :=
    (hΦ₁.prodMk hΦ₂).isOpen_inter_preimage hU (isOpen_ball.prod isOpen_ball)
  have hinv : ∀ y ∈ Ω, e.symm (f y) = g y := fun y hy => e.left_inv hy
  have h0G : (fun y => ((y, 0, 0) : E × E' × (E →L[ℝ] E'))) '' B ⊆ G := by
    rintro - ⟨y, hy, rfl⟩
    have hyΩ := hBΩ hy
    have ht : f y ∈ e.target := e.map_source hyΩ
    have hd : HasFDerivAt g ((fderiv ℝ e.symm (f y)).comp (fderiv ℝ f y)) y :=
      (((he1'.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt.comp
        y ((hf.contDiffAt (hΩ.mem_nhds hyΩ)).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
        (eventually_of_mem (hΩ.mem_nhds hyΩ) fun z hz => (hinv z hz).symm)
    refine ⟨⟨hyΩ, by simpa using ht⟩, ?_, ?_⟩ <;>
      simp [Φ₁, Φ₂, hinv y hyΩ, hd.fderiv, hε]
  obtain ⟨δ, hδ, hδG⟩ := ((isCompact_closedBall x (2 * r)).image
    (continuous_id.prodMk continuous_const)).exists_cthickening_subset_open hG h0G
  -- the blend
  let χ : ContDiffBump x := ⟨r, 2 * r, hr, by linarith⟩
  let ρ : ContDiffBump x := ⟨3 * r, 4 * r, by linarith, by linarith⟩
  have hρΩ : tsupport ρ ⊆ Ω := by rw [ρ.tsupport_eq]; exact hmaps
  set F : E → E' := fun y => ρ y • f y
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ Ω
    · exact ρ.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : E'))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hρΩ h)] with z hz
      simp [F, hz]
  have hFc : HasCompactSupport F := ρ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (χ.contDiff.continuous_fderiv (n := 1) (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  obtain ⟨s, hs, hsF⟩ := exists_contDiff_near hF hFc (div_pos hδ (by positivity : (0 : ℝ) < C + 2))
  set w : E → E' := fun y => χ y • (s y - f y)
  have hw0 : ∀ y ∉ B, w y = 0 := fun y hy => by
    have h : χ y = 0 := image_eq_zero_of_notMem_tsupport (f := (χ : E → ℝ))
      (by rw [χ.tsupport_eq]; exact hy)
    simp [w, h]
  have hwd : ∀ y ∈ Ω, DifferentiableAt ℝ w y := fun y hy =>
    (χ.contDiffAt.differentiableAt (n := 1) one_ne_zero).smul ((hs.differentiable (by simp) y).sub
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero))
  have hsmall : ∀ y ∈ B, (y, w y, fderiv ℝ w y) ∈ G := by
    intro y hy
    have heq : F =ᶠ[𝓝 y] f := by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball x (3 * r) from
        mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)))] with z hz
      simp [F, ρ.one_of_mem_closedBall (ball_subset_closedBall hz)]
    obtain ⟨hv, hA⟩ := hsF y
    rw [heq.eq_of_nhds] at hv
    rw [heq.fderiv_eq] at hA
    have hfd := (hf.contDiffAt (hΩ.mem_nhds (hBΩ hy))).differentiableAt one_ne_zero
    have hd : fderiv ℝ w y = χ y • (fderiv ℝ s y - fderiv ℝ f y) +
        (fderiv ℝ χ y).smulRight (s y - f y) :=
      (((χ.contDiffAt (n := 1)).differentiableAt one_ne_zero).hasFDerivAt.smul
        ((hs.differentiable (by simp) y).hasFDerivAt.sub hfd.hasFDerivAt)).fderiv
    have hq : δ / (C + 2) ≤ δ := div_le_self hδ.le (by linarith)
    have hwb : ‖w y‖ ≤ δ := by
      simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hv.trans hq)
    have hAb : ‖fderiv ℝ w y‖ ≤ δ := by
      rw [hd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg,
        ContinuousLinearMap.norm_smulRight_apply]
      calc χ y * ‖fderiv ℝ s y - fderiv ℝ f y‖ + ‖fderiv ℝ χ y‖ * ‖s y - f y‖
          ≤ 1 * (δ / (C + 2)) + C * (δ / (C + 2)) := by
            gcongr
            all_goals first | exact hC0 | exact χ.le_one | exact hC y
        _ ≤ δ := by
            rw [← add_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith
    refine hδG (mem_cthickening_of_dist_le _ (y, 0, 0) _ _ ⟨y, hy, rfl⟩ ?_)
    simp only [Prod.dist_eq, dist_self, dist_zero_right, max_le_iff]
    exact ⟨hδ.le, hwb, hAb⟩
  have htarget : ∀ y ∈ Ω, f y + w y ∈ e.target := fun y hy => by
    by_cases hyB : y ∈ B
    · exact (hsmall y hyB).1.2
    · rw [hw0 y hyB, add_zero]; exact e.map_source hy
  set g' : E → E := fun y => if y ∈ B then e.symm (f y + w y) else g y
  have hg'Ω : ∀ y ∈ Ω, g' y = e.symm (f y + w y) := fun y hy => by
    by_cases hyB : y ∈ B
    · exact if_pos hyB
    · rw [show g' y = g y from if_neg hyB, hw0 y hyB, add_zero, hinv y hy]
  have hout : ∀ y ∉ B, g' =ᶠ[𝓝 y] g := fun y hy =>
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun z hz => if_neg hz
  refine ⟨g', contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_, fun y => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · by_cases hy : y ∈ Ω
    · refine ContDiffAt.congr_of_eventuallyEq ?_
        (eventually_of_mem (hΩ.mem_nhds hy) fun z hz => hg'Ω z hz)
      refine (he1'.contDiffAt (e.open_target.mem_nhds (htarget y hy))).comp y ?_
      have hfy := hf.contDiffAt (hΩ.mem_nhds hy)
      exact hfy.add (χ.contDiffAt.smul ((hs.contDiffAt.of_le (by simp)).sub hfy))
    · exact hg.contDiffAt.congr_of_eventuallyEq (hout y fun h => hy (hBΩ h))
  · rw [show g' y = g y from if_neg fun h => hy (hL h), hgL y hy]
  · by_cases hyB : y ∈ B
    · have hy := hBΩ hyB
      obtain ⟨-, h1, h2⟩ := hsmall y hyB
      have hd : HasFDerivAt g'
          ((fderiv ℝ e.symm (f y + w y)).comp (fderiv ℝ f y + fderiv ℝ w y)) y :=
        (((he1'.contDiffAt (e.open_target.mem_nhds (htarget y hy))).differentiableAt
          one_ne_zero).hasFDerivAt.comp y
          (((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt.add
            (hwd y hy).hasFDerivAt)).congr_of_eventuallyEq
          (eventually_of_mem (hΩ.mem_nhds hy) fun z hz => hg'Ω z hz)
      rw [mem_ball_zero_iff] at h1 h2
      rw [hd.fderiv, hg'Ω y hy]
      exact ⟨h1.le, h2.le⟩
    · rw [(hout y hyB).eq_of_nhds, (hout y hyB).fderiv_eq]
      simp [hε.le]
  all_goals
    have key : ∀ z ∈ Ω, φ (g' z) = ψ.symm (f z + w z) := fun z hz => by
      have hm : g' z ∈ e.source := by rw [hg'Ω z hz]; exact e.map_target (htarget z hz)
      have he : ψ (φ (g' z)) = f z + w z := by
        rw [← hef _ hm, hg'Ω z hz, e.right_inv (htarget z hz)]
      rw [← he, ψ.left_inv (hes hm)]
    have hsymm : ∀ z ∈ Ω, ContMDiffAt 𝓘(ℝ, E') I ∞ ψ.symm (f z + w z) := fun z hz =>
      (contMDiffOn_extChartAt_symm (φ x)).contMDiffAt (mem_of_superset
        (e.open_target.mem_nhds (htarget z hz)) fun a ha => by
          rw [← e.right_inv ha, hef _ (e.map_target ha)]
          exact ψ.map_source (hes (e.map_target ha)))
  · have hyB : y ∈ B := closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
    have heq : (fun z => f z + w z) =ᶠ[𝓝 y] s :=
      eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => by
        simp [w, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
    exact ((hsymm y (hBΩ hyB)).comp y
      ((hs.contDiffAt.congr_of_eventuallyEq heq).contMDiffAt)).congr_of_eventuallyEq
      (eventually_of_mem (hΩ.mem_nhds (hBΩ hyB)) key)
  · by_cases hyΩ : y ∈ Ω
    · have hfy : ContDiffAt ℝ ∞ f y := by
        refine contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_extChartAt' (n := ∞)
          (by rw [← extChartAt_source (I := I)]; exact hes hyΩ)).comp y hy).congr_of_eventuallyEq
            (eventually_of_mem (hΩ.mem_nhds hyΩ) fun z hz => hef _ hz))
      exact ((hsymm y hyΩ).comp y ((hfy.add (χ.contDiffAt.smul
        (hs.contDiffAt.sub hfy))).contMDiffAt)).congr_of_eventuallyEq
        (eventually_of_mem (hΩ.mem_nhds hyΩ) key)
    · exact hy.congr_of_eventuallyEq ((hout y fun h => hyΩ (hBΩ h)).mono fun z hz => congrArg φ hz)

/-- **Smoothing a core.**  Let `φ` be continuously differentiable with bijective differentials on
an open set `O` containing the compact set `L`, and `K` a compact set in the interior of `L`.  A
change of coordinates near the identity with its derivative, equal to it off `L`, makes `φ` a
smooth local diffeomorphism at the points of `K`, and keeps it one at the points of `S`. -/
theorem exists_core_smoothing (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ O)
    (hbij : ∀ y ∈ O, Bijective (mfderiv 𝓘(ℝ, E) I φ y)) {K L S : Set E} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K ⊆ interior L) (hLO : L ⊆ O) (hSO : S ⊆ O)
    (hS : ∀ y ∈ S, ContMDiffAt 𝓘(ℝ, E) I ∞ φ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ Bijective g ∧ (∀ y ∉ L, g y = y) ∧ MapsTo g O O ∧
      (∀ y, ‖g y - y‖ ≤ ε ∧ ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ E‖ ≤ ε) ∧
      ∀ y ∈ K ∪ S, ContMDiffAt 𝓘(ℝ, E) I ∞ (φ ∘ g) y ∧
        Bijective (mfderiv 𝓘(ℝ, E) I (φ ∘ g) y) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hloc : ∀ x : K, ∃ (r : ℝ) (η : ℝ) (e : OpenPartialHomeomorph E E'), 0 < r ∧ 0 < η ∧
      closedBall (x : E) (2 * r) ⊆ L ∧ cthickening η (closedBall (x : E) (4 * r)) ⊆ e.source ∧
      MapsTo φ e.source (extChartAt I (φ x)).source ∧
      (∀ y ∈ e.source, e y = extChartAt I (φ x) (φ y)) ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
    intro x
    obtain ⟨e, hxe, -, he⟩ := exists_reading hO hφ hbij (hLO (interior_subset (hKL x.2)))
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (e.open_source.mem_nhds hxe) (isOpen_interior.mem_nhds (hKL x.2)))
    have h4 : closedBall (x : E) (4 * (R / 4)) ⊆ e.source := fun y hy =>
      (hsub (closedBall_subset_closedBall (by linarith) hy)).1
    obtain ⟨η, hη, hηs⟩ :=
      (isCompact_closedBall (x : E) (4 * (R / 4))).exists_cthickening_subset_open e.open_source h4
    exact ⟨R / 4, η, e, by linarith, hη, fun y hy =>
      interior_subset (hsub (closedBall_subset_closedBall (by linarith) hy)).2, hηs, he⟩
  choose r η e hr hη hrL hηe hes hef he1 he1' using hloc
  obtain ⟨σ, hσ⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (r x))
    (fun x => isOpen_ball) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr _)⟩
  suffices key : ∀ (τ : Finset K) (θ : ℝ), 0 < θ → ∃ g : E → E, ContDiff ℝ 1 g ∧
      (∀ y ∉ L, g y = y) ∧
      (∀ y, ‖g y - y‖ ≤ θ ∧ ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ E‖ ≤ θ) ∧
      ∀ y ∈ (⋃ x ∈ τ, ball (x : E) (r x)) ∪ S, ContMDiffAt 𝓘(ℝ, E) I ∞ (φ ∘ g) y by
    obtain ⟨η₀, hη₀, hLη⟩ := hL.exists_cthickening_subset_open hO hLO
    obtain ⟨g, hg, hgL, hgε, hgs⟩ := key σ (min (min ε η₀) (1 / 2)) (by positivity)
    have hgO : MapsTo g O O := fun y hy => by
      by_cases hyL : y ∈ L
      · refine hLη (mem_cthickening_of_dist_le _ y _ _ hyL ?_)
        rw [dist_eq_norm]
        exact (hgε y).1.trans ((min_le_left _ _).trans (min_le_right _ _))
      · rwa [hgL y hyL]
    have hθε : min (min ε η₀) (1 / 2) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨g, hg, bijective_of_norm_fderiv_sub_id_le hg fun y =>
        (hgε y).2.trans (min_le_right _ _), hgL, hgO,
      fun y => ⟨(hgε y).1.trans hθε, (hgε y).2.trans hθε⟩,
      fun y hy => ⟨hgs y (hy.imp (fun h => hσ h) id), ?_⟩⟩
    have hyO : y ∈ O := hy.elim (fun h => hLO (interior_subset (hKL h))) fun h => hSO h
    rw [mfderiv_comp y ((hφ.contMDiffAt (hO.mem_nhds (hgO hyO))).mdifferentiableAt one_ne_zero)
      (hg.differentiable one_ne_zero y).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hbij _ (hgO hyO)).comp (bijective_of_norm_sub_id_lt (E := E) (A := fderiv ℝ g y)
      (((hgε y).2.trans (min_le_right _ _)).trans_lt one_half_lt_one))
  intro τ
  induction τ using Finset.induction with
  | empty =>
    intro θ hθ
    refine ⟨id, contDiff_id, fun _ _ => rfl, fun y => by simp [fderiv_id, hθ.le], fun y hy => ?_⟩
    exact hS y (by simpa using hy)
  | insert x τ hxτ ih =>
    intro θ hθ
    obtain ⟨g, hg, hgL, hgθ, hgs⟩ := ih (min (θ / 2) (η x)) (lt_min (half_pos hθ) (hη x))
    have hmaps : MapsTo g (closedBall (x : E) (4 * r x)) (e x).source := fun y hy =>
      hηe x (mem_cthickening_of_dist_le _ y _ _ hy (by
        rw [dist_eq_norm]; exact (hgθ y).1.trans (min_le_right _ _)))
    obtain ⟨g', hg', hg'L, hg'θ, hball, hkeep⟩ := exists_smoothing_step (hr x) (hrL x) (hes x)
      (hef x) (he1 x) (he1' x) hg hgL hmaps (half_pos hθ)
    refine ⟨g', hg', hg'L, fun y => ⟨?_, ?_⟩, fun y hy => ?_⟩
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (g y) _).trans
        (by linarith [(hg'θ y).1, (hgθ y).1, min_le_left (θ / 2) (η x)])
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ g y) _).trans
        (by linarith [(hg'θ y).2, (hgθ y).2, min_le_left (θ / 2) (η x)])
    · rw [Finset.set_biUnion_insert, union_assoc] at hy
      exact hy.elim (hball y) fun h => hkeep y (hgs y h)

end FieldTheoryResults.Orbifold.Rigidity
