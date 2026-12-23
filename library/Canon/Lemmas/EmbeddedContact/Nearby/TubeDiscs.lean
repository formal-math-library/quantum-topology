/-
Normal discs of a holomorphic curve at its ends, in tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndPlanes
import Canon.Lemmas.EmbeddedContact.Nearby.GraphRemainder
import Canon.Lemmas.EmbeddedContact.Nearby.TubeAxis

/-!
# Normal discs at an end

An end of a holomorphic curve converges to the cylinder over a closed orbit.  In the coordinates of
a tube about the orbit, the normal discs of the curve converge to discs in the planes normal to the
cylinder, with bounded derivatives.

## Main results

* `EmbeddedContact.exists_tubeDiscs`: the normal discs at an end.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes FloerAnalysis Filter
open Manifold (IsLocalAddition)
open Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- Functions with bounded derivatives stay near a limit. -/
private theorem eventually_forall_mem_ball {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Filter ι} {N : ι → ℂ → V} {q : V} {r C δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hN : ∀ᶠ i in F, ∀ w, ‖w‖ < r → DifferentiableAt ℝ (N i) w ∧ ‖fderiv ℝ (N i) w‖ ≤ C)
    (h0 : Tendsto (fun i => N i 0) F (𝓝 q)) :
    ∃ κ > 0, κ ≤ r ∧ ∀ᶠ i in F, ∀ w, ‖w‖ < κ → N i w ∈ ball q δ := by
  refine ⟨min r (δ / 2 / (|C| + 1)), lt_min hr (by positivity), min_le_left _ _, ?_⟩
  filter_upwards [hN, h0.eventually (ball_mem_nhds q (half_pos hδ))] with i h1 h2 w hw
  have hw1 : ‖w‖ < r := hw.trans_le (min_le_left _ _)
  have hw2 : ‖w‖ < δ / 2 / (|C| + 1) := hw.trans_le (min_le_right _ _)
  have h3 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (h1 w (mem_ball_zero_iff.1 hw)).1) (fun w hw => (h1 w (mem_ball_zero_iff.1 hw)).2)
      (mem_ball_self hr) (mem_ball_zero_iff.2 hw1)
  rw [sub_zero] at h3
  rw [lt_div_iff₀ (by positivity)] at hw2
  rw [dist_eq_norm] at h2
  rw [mem_ball, dist_eq_norm]
  have h4 : C * ‖w‖ ≤ |C| * ‖w‖ := by gcongr; exact le_abs_self C
  calc ‖N i w - q‖ ≤ ‖N i w - N i 0‖ + ‖N i 0 - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ := by nlinarith [norm_nonneg w]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
  {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space}
  {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {E : TangentBundle (𝓡 3) M → M} {x₀ : M}

/-- The derivatives along the normal discs. -/
private theorem IsNormalBox.exists_norm_fderiv_le {r : ℝ} {κ : ℂ → v.Domain} {Ω : Set ℂ}
    (hv : IsFramedCurve α J v σ l e Y T A) (h : IsNormalBox α J E v e Y r x₀ κ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ ζ ∈ Ω, ∀ w : ℂ, ‖w‖ < r →
      let N := normalDerivInChart α J E v e Y x₀ (κ ζ)
      DifferentiableAt ℝ N w ∧ ‖fderiv ℝ N w‖ ≤ C ∧
        ∀ a, (fderiv ℝ N w a).1 = ((N w).2 (0, a)).2 := by
  have hT2 : T2Space v.Domain := hv.isCurve.2.1
  have hB : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have h1 : HasUniformDerivBounds ⊤ (fun (ζ : Ω) (w : ℂ) =>
      normalDerivInChart α J E v e Y x₀ (κ ζ) w) (ball 0 r) := by
    simpa using (h.isBoundedMap.1.comp_index fun _ : Ω => ()).comp_affine h.isOpen.uniqueDiffOn
      hB.uniqueDiffOn (fun _ => ContinuousLinearMap.inr ℝ ℂ ℂ) (fun ζ => (ζ, 0)) (fun _ => le_rfl)
        fun ζ w hw => by simpa using hw
  obtain ⟨C, hC0, hC⟩ := h1.exists_norm_fderivWithin_le le_top hB.uniqueDiffOn
  refine ⟨C, hC0, fun ζ hζ w hw => ?_⟩
  intro N
  have hw' : w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hw
  have h2 : DifferentiableAt ℝ N w :=
    ((h1.1 ⟨ζ, hζ⟩).contDiffAt (hB.mem_nhds hw')).differentiableAt (by simp)
  refine ⟨h2, ?_, fun a => ?_⟩
  · rw [← fderivWithin_of_isOpen hB hw']
    exact hC ⟨ζ, hζ⟩ w hw'
  let U : Parametrisation M := planeMap ∅ fun w => (constantMove α J E v e w).map (κ ζ)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) U.map w :=
    ((h.contMDiffAt_constantMove hv.isCurve.2.2.2.2.1 hζ hw).comp (f := fun w => (κ ζ, w)) w
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h4 := (hasFDerivAt_curve (κ := id) (u := U) (hasMFDerivAt_id w) h3
    (h.mem_source hζ hw)).snd
  refine (DFunLike.congr_fun (h2.hasFDerivAt.fst.unique h4) a).trans ?_
  have h5 : normalDeriv α J E v e Y (κ ζ) w (0, a) = curveDeriv U w a := by
    change curveDeriv (constantMove α J E v e w) (κ ζ) (Y (κ ζ) * 0) + _ = _
    rw [mul_zero, map_zero, zero_add]
    rfl
  exact congrArg (fun x => (lineChange _ x₀ _ x).2) h5.symm

/-- **Normal discs in a tube.** -/
private theorem IsNormalBox.exists_tubeDiscs {r : ℝ} {κ : ℂ → v.Domain} {Ω : Set ℂ} (hr : 0 < r)
    (hbox : IsNormalBox α J E v e Y r x₀ κ Ω) (hα : IsContactForm o α)
    (hv : IsFramedCurve α J v σ l e Y T A) (h : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ) {s : ℝ}
    {L₀ : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    {F : Filter v.Domain} (hF : ∀ᶠ z in F, z ∈ κ '' Ω)
    (hx : Ψ (s, 0) ∈ (extChartAt (𝓡 3) x₀).source)
    (hN : Tendsto (fun z => normalDerivInChart α J E v e Y x₀ z 0) F
      (𝓝 (extChartAt (𝓡 3) x₀ (Ψ (s, 0)),
        (lineChange (Ψ (s, 0)) x₀ (Ψ (s, 0))).comp ((tubeDeriv 1 Ψ (s, 0)).comp L₀)))) :
    ∃ (C : ℝ) (Q : v.Domain → ℂ → ℝ × ℂ) (G : v.Domain → ℂ → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ), ∀ ε > 0,
      ∃ κ > 0, ∀ᶠ z in F, ∀ w, ‖w‖ < κ → (((constantMove α J E v e w).map z).2 = Ψ (Q z w) ∧
          ∀ a, normalDeriv α J E v e Y z w a = tubeDeriv 1 Ψ (Q z w) (G z w a)) ∧
        ‖Q z w - (s, 0)‖ ≤ ε ∧ ‖G z w - L₀‖ ≤ ε ∧
        HasFDerivAt (Q z) ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp
          ((G z w).comp (.inr ℝ ℂ ℂ))) w ∧
        DifferentiableAt ℝ (G z) w ∧ ‖fderiv ℝ (G z) w‖ ≤ C ∧ ∀ X,
          normalStructure α J X E v e Y z w =
            (G z w).inverse.comp ((tubeStructure X Ψ (Q z w)).comp (G z w)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hbox.exists_norm_fderiv_le hv
  obtain ⟨g, hg0, hgs, hg⟩ := exists_tubeCoordinates hα h hτ hx
  have hsd := h.contMDiffAt (h.norm_axis_lt s)
  set q₀ := (extChartAt (𝓡 3) x₀ (Ψ (s, 0)),
    (lineChange (Ψ (s, 0)) x₀ (Ψ (s, 0))).comp ((tubeDeriv 1 Ψ (s, 0)).comp L₀))
  let f (q : ℝ × ℂ) : Space := extChartAt (𝓡 3) x₀ (Ψ q)
  let 𝒢 (q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space)) : (ℝ × ℂ) × (ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ) :=
    (g q.1, (chartTubeDeriv x₀ Ψ (g q.1)).inverse.comp q.2)
  have hB : (chartTubeDeriv x₀ Ψ (s, 0)).IsInvertible :=
    (isInvertible_chartTubeDeriv_iff (hsd.mdifferentiableAt (by simp)) hx).2
      (isInvertible_tubeDeriv_axis hα h s)
  have h𝒢0 : 𝒢 q₀ = ((s, 0), L₀) := by
    refine Prod.ext hg0 (ContinuousLinearMap.ext fun a => ?_)
    change (chartTubeDeriv x₀ Ψ (g q₀.1)).inverse (q₀.2 a) = L₀ a
    rw [hg0]
    refine hB.injective ((hB.self_apply_inverse _).trans ?_)
    rw [chartTubeDeriv_eq (hsd.mdifferentiableAt (by simp)) hx]
    rfl
  have h𝒢 : ContDiffAt ℝ ∞ 𝒢 q₀ := by
    have hx' := hx
    rw [extChartAt_source] at hx'
    have h1 : ContDiffAt ℝ ∞ f (s, 0) :=
      ((contMDiffAt_extChartAt' hx').comp (s, (0 : ℂ)) hsd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (chartTubeDeriv x₀ Ψ) (s, 0) :=
      (ContinuousLinearMap.prodMapL ℝ ℝ ℝ (ℝ × ℂ) Space).contDiff.contDiffAt.comp (s, (0 : ℂ))
        (contDiffAt_const.prodMk (h1.fderiv_right (m := ∞) le_rfl))
    have h3 : ContDiffAt ℝ ∞ (fun q => (chartTubeDeriv x₀ Ψ q).inverse) (s, 0) :=
      hB.contDiffAt_map_inverse.comp (s, (0 : ℂ)) h2
    have h4 : ContDiffAt ℝ ∞ (fun q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space) => g q.1) q₀ :=
      hgs.comp q₀ contDiffAt_fst
    rw [← hg0] at h3
    exact h4.prodMk ((ContDiffAt.comp (g := fun q => (chartTubeDeriv x₀ Ψ q).inverse) q₀ h3
      h4).clm_comp contDiffAt_snd)
  have hdiff : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ 𝒢 q :=
    ((h𝒢.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq =>
      hq.differentiableAt (by simp)
  have hbound : ∀ᶠ q in 𝓝 q₀, ‖fderiv ℝ 𝒢 q‖ < ‖fderiv ℝ 𝒢 q₀‖ + 1 :=
    (h𝒢.fderiv_right (m := ∞) le_rfl).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)
  have hg' : ∀ᶠ q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space) in 𝓝 q₀, ‖(g q.1).2‖ < ρ ∧
      Ψ (g q.1) ∈ (extChartAt (𝓡 3) x₀).source ∧ (tubeDeriv 1 Ψ (g q.1)).IsInvertible ∧
        extChartAt (𝓡 3) x₀ (Ψ (g q.1)) = q.1 :=
    (continuous_fst.tendsto q₀).eventually hg
  set C₃ := ‖fderiv ℝ 𝒢 q₀‖ + 1
  let N (z : v.Domain) := normalDerivInChart α J E v e Y x₀ z
  refine ⟨C₃ * C₁, fun z w => (𝒢 (N z w)).1, fun z w => (𝒢 (N z w)).2, fun ε hε => ?_⟩
  have hε' : ∀ᶠ q in 𝓝 q₀, ‖𝒢 q - ((s, 0), L₀)‖ < ε := by
    rw [← h𝒢0]
    simpa [dist_eq_norm] using h𝒢.continuousAt.tendsto.eventually (ball_mem_nhds (𝒢 q₀) hε)
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (hdiff.and (hbound.and (hg'.and hε')))
  have hF' : ∀ᶠ z in F, ∀ w, ‖w‖ < r → DifferentiableAt ℝ (N z) w ∧ ‖fderiv ℝ (N z) w‖ ≤ C₁ := by
    filter_upwards [hF] with z hz w hw
    obtain ⟨ζ, hζ, rfl⟩ := hz
    exact ⟨(hC₁ ζ hζ w hw).1, (hC₁ ζ hζ w hw).2.1⟩
  obtain ⟨κ', hκ', hκ'r, hball⟩ := eventually_forall_mem_ball hr hδ hF' hN
  refine ⟨κ', hκ', ?_⟩
  filter_upwards [hF, hball] with z hz hzw w hw
  obtain ⟨ζ, hζ, rfl⟩ := hz
  obtain ⟨hN1, hN2, hN3⟩ := hC₁ ζ hζ w (hw.trans_le hκ'r)
  obtain ⟨h1, h2, ⟨h3, h4, h5, h6⟩, h7⟩ := hgood _ (hzw w hw)
  have h8 : HasFDerivAt (fun w => 𝒢 (N (κ ζ) w)) _ w := h1.hasFDerivAt.comp w hN1.hasFDerivAt
  have hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (g (N (κ ζ) w).1) :=
    (h.contMDiffAt h3).mdifferentiableAt (by simp)
  have hBi := (isInvertible_chartTubeDeriv_iff hΨ h4).2 h5
  have hBG (a : ℂ × ℂ) : chartTubeDeriv x₀ Ψ (g (N (κ ζ) w).1) ((𝒢 (N (κ ζ) w)).2 a) =
      (N (κ ζ) w).2 a := hBi.self_apply_inverse _
  have hw' := hw.trans_le hκ'r
  have hxΨ : ((constantMove α J E v e w).map (κ ζ)).2 = Ψ (g (N (κ ζ) w).1) :=
    (extChartAt (𝓡 3) x₀).injOn (hbox.mem_source hζ hw') h4 h6.symm
  refine ⟨⟨hxΨ, fun a => ?_⟩, (norm_fst_le (𝒢 (N (κ ζ) w) - ((s, 0), L₀))).trans h7.le,
    (norm_snd_le (𝒢 (N (κ ζ) w) - ((s, 0), L₀))).trans h7.le, ?_, h8.snd.differentiableAt, ?_,
    fun X => ?_⟩
  · have h9 := congrArg (fun x => lineChange x x₀ x (normalDeriv α J E v e Y (κ ζ) w a)) hxΨ
    have h10 : Function.LeftInverse (lineChange x₀ _ _)
        (lineChange (Ψ (g (N (κ ζ) w).1)) x₀ (Ψ (g (N (κ ζ) w).1))) :=
      DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source _) h4)
    exact h10.injective (h9.symm.trans ((hBG a).symm.trans
      (DFunLike.congr_fun (chartTubeDeriv_eq hΨ h4) _)))
  · refine h8.fst.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    have h9 : (fun w => f (𝒢 (N (κ ζ) w)).1) =ᶠ[𝓝 w] fun w => (N (κ ζ) w).1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hw] with w' hw'
      exact (hgood _ (hzw w' hw')).2.2.1.2.2.2
    have h10 := (hasFDerivAt_extChartAt_comp hΨ h4).differentiableAt.hasFDerivAt
    have h11 := DFunLike.congr_fun ((HasFDerivAt.comp (g := f) w h10 h8.fst).unique
      (hN1.hasFDerivAt.fst.congr_of_eventuallyEq h9)) a
    have h12 : chartTubeDeriv x₀ Ψ (g (N (κ ζ) w).1) (0, (fderiv ℝ 𝒢 (N (κ ζ) w)
        (fderiv ℝ (N (κ ζ)) w a)).1) =
        chartTubeDeriv x₀ Ψ (g (N (κ ζ) w).1) (0, ((𝒢 (N (κ ζ) w)).2 (0, a)).2) :=
      Prod.ext rfl (h11.trans ((hN3 a).trans (congrArg Prod.snd (hBG (0, a))).symm))
    exact (Prod.ext_iff.1 (hBi.injective h12)).2
  · rw [h8.snd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ..)).trans
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
    gcongr
  · have hN : (N (κ ζ) w).2.IsInvertible :=
      (hbox.isBoundedMap.mapsTo (x := (ζ, w)) ⟨hζ, mem_ball_zero_iff.2 (hw.trans_le hκ'r)⟩).2
    have hG : (𝒢 (N (κ ζ) w)).2.IsInvertible :=
      (ContinuousLinearMap.isInvertible_inverse_iff.2 hBi).comp hN
    have h9 := chartStructure_eq_tubeStructure hΨ h4 h5 X
    rw [h6] at h9
    refine ContinuousLinearMap.ext fun a => hN.injective ?_
    rw [hbox.normalStructure_eq hζ (hw.trans_le hκ'r)]
    refine (hN.self_apply_inverse _).trans ((DFunLike.congr_fun h9 _).trans ?_)
    rw [← hBG]
    exact congrArg (chartTubeDeriv x₀ Ψ (g (N (κ ζ) w).1)) (hG.self_apply_inverse _).symm

/-- **Normal discs at an end**, in a tube about the orbit. -/
theorem exists_tubeDiscs [CompactSpace M] [T2Space M] {ψ : (x : M) → TangentSpace (𝓡 3) x}
    {b : ℝ → ℂ} {k : v.Domain → ℤ} (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (h : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w))
    (hψ : IsEndFrame α J v σ ψ) (hframe : IsLineFrame α J ψ v (normalPart α J v) σ k e)
    (hbψ : ∀ t, modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0))) {p : v.Domain} (hp : p ∈ v.punctures)
    {m : ℕ} (hi : v.IsEnd α p (σ p) (range fun t => Ψ (t, 0)) m) {θ : ℝ}
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint p (σ p) (r, t))).2, Ψ (m * τ * t + θ, 0)) ∈ W) (t : ℝ) :
    let s := m * τ * t + θ
    let L := cylinderFrame ((m * τ : ℝ) * exp (2 * Real.pi * l p * t * I))
      (b s * exp (2 * Real.pi * k p * t * I))
    ∃ (C : ℝ) (Q : v.Domain → ℂ → ℝ × ℂ) (G : v.Domain → ℂ → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ), ∀ ε > 0,
      ∃ κ > 0, ∀ᶠ z in 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t),
        ∀ w, ‖w‖ < κ → (((constantMove α J E v e w).map z).2 = Ψ (Q z w) ∧
            ∀ a, normalDeriv α J E v e Y z w a = tubeDeriv 1 Ψ (Q z w) (G z w a)) ∧
          ‖Q z w - (s, 0)‖ ≤ ε ∧ ‖G z w - L‖ ≤ ε ∧
          HasFDerivAt (Q z) ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp
            ((G z w).comp (.inr ℝ ℂ ℂ))) w ∧
          DifferentiableAt ℝ (G z) w ∧ ‖fderiv ℝ (G z) w‖ ≤ C ∧ ∀ X,
            normalStructure α J X E v e Y z w =
              (G z w).inverse.comp ((tubeStructure X Ψ (Q z w)).comp (G z w)) := by
  intro s L
  have hc : 0 < m * τ := mul_pos (Nat.cast_pos.2 hi.1) hτ
  obtain ⟨C, m', hC, hCψ⟩ := hψ.exists_isEnd p hp
  have hCr : C = range fun t => Ψ (t, 0) := (hC.unique hi).2.1
  obtain ⟨hmap, hN⟩ := tendsto_normalDerivInChart hα hn hJ hE hv hψ hframe hp hc h.isReebTrajectory
    ((h.isReebOrbit hτ).2.2.1.nat_mul m) (fun t => hCψ _ (hCr ▸ mem_range_self t)) hW (t := t) rfl
  set F := 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)
  rcases F.eq_or_neBot with hF | hF
  · exact ⟨0, 0, 0, fun ε hε => ⟨1, one_pos, by rw [hF]; exact eventually_bot⟩⟩
  obtain ⟨r, x₀, S, ρ', hr, hρ', hbox⟩ := exists_isNormalBox_end hα hn hJ hE hv hp t
  have hF' : ∀ᶠ z in F, z ∈ endMap v p (σ p) '' {ζ | S < σ p * ζ.re ∧ |ζ.im - t| < ρ'} := by
    have h1 : ∀ᶠ z in 𝓝[≠] p, endMap v p (σ p) (endCoordinate v p (σ p) z) = z ∧
        S < σ p * (endCoordinate v p (σ p) z).re := by
      filter_upwards [self_mem_nhdsWithin, (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop S,
        nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
        with z h1 h2 h3
      exact ⟨endMap_endCoordinate (σ p) h3 h1, h2⟩
    have h2 : Tendsto (fun z => (endCoordinate v p (σ p) z).im) F (𝓝 t) :=
      tendsto_comap.mono_left inf_le_right
    filter_upwards [h1.filter_mono inf_le_left, h2.eventually (ball_mem_nhds t hρ')] with z h3 h4
    exact ⟨_, ⟨h3.2, h4⟩, h3.1⟩
  have hx : Ψ (s, 0) ∈ (extChartAt (𝓡 3) x₀).source := by
    obtain ⟨U, -, hUc, hUT, hU⟩ := hbox.exists_isOpen
    have h1 : IsClosed ((extChartAt (𝓡 3) x₀).symm '' closure U) :=
      (hUc.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hUT)).isClosed
    obtain ⟨y, hy, hyx⟩ := h1.mem_of_tendsto hmap (hF'.mono fun z hz => by
      obtain ⟨ζ, hζ, rfl⟩ := hz
      have h0 : ‖(0 : ℂ)‖ < r := norm_zero.trans_lt hr
      have h2 := hbox.mem_source hζ h0
      have h3 := subset_closure (hU (ζ, 0) ⟨hζ, mem_ball_zero_iff.2 h0⟩)
      simp only [normalDerivInChart] at h3
      rw [map_constantMove_zero hE] at h2 h3
      exact ⟨_, h3, (extChartAt (𝓡 3) x₀).left_inv h2⟩)
    exact hyx ▸ (extChartAt (𝓡 3) x₀).map_target (hUT hy)
  refine hbox.exists_tubeDiscs hr hα hv h hτ hF' hx ?_
  have h1 := hN x₀ hx
  rwa [coprod_complexLine_axis hα h hJ hΨJ (hbψ _)] at h1

end EmbeddedContact
