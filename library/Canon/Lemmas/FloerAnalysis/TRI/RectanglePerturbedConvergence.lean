/-
Converging perturbed families over rectangles give converging coefficients.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularityOpen

/-!
# Converging coefficients of perturbed families over rectangles

Perturbed families differ from the given one only in the body, which is away from the vertices,
and there they converge with all derivatives.  So in a chart family their coefficients agree
outside a compact part of the strip without the punctures, and on it they converge together with
their first derivatives in the translation and the value: near a point the difference of two of
them is a fixed linear map of the difference of the families read in one chart.

## Main results

* `FloerAnalysis.exists_chart_affine`: the difference of two coefficients is linear in the fields.
* `FloerAnalysis.FamilyOn.eventually_coeff_close`: coefficients of converging families converge.
* `FloerAnalysis.exists_rectanglePoint_near_vertex`: beyond a core the band is near the vertices.
* `FloerAnalysis.areCloseAlong_extendFamily`: converging members are `C¹` close in every chart.
* `FloerAnalysis.hasConvergingRectangleCoefficients_of_close`: from these two properties.
* `FloerAnalysis.hasConvergingRectangleCoefficients_perturbedSpace`: the converging coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients ContinuousLinearMap

noncomputable section

namespace FloerAnalysis

/-- The derivative of a variable linear map at a variable point is bounded by the two factors. -/
theorem norm_fderiv_clm_apply_comp_le {Z W G H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Λ : Z → G →L[ℝ] H} {θ : Z → W} {Δ : W → G} {z : Z}
    (hΛ : DifferentiableAt ℝ Λ z) (hθ : DifferentiableAt ℝ θ z)
    (hΔ : DifferentiableAt ℝ Δ (θ z)) :
    ‖fderiv ℝ (fun z => Λ z (Δ (θ z))) z‖ ≤
      ‖Λ z‖ * (‖fderiv ℝ Δ (θ z)‖ * ‖fderiv ℝ θ z‖) + ‖fderiv ℝ Λ z‖ * ‖Δ (θ z)‖ := by
  have h := hΛ.hasFDerivAt.clm_apply (hΔ.hasFDerivAt.comp z hθ.hasFDerivAt)
  rw [show (fun z => Λ z (Δ (θ z))) = fun z => Λ z ((Δ ∘ θ) z) from rfl, h.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))) ?_)
  exact (le_opNorm _ _).trans (by rw [opNorm_flip]; rfl)

/-- A derivative in part of the variables is part of the joint one. -/
theorem norm_fderiv_slice_sub_le {Y W H : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f f' : Y × W → H} {y : Y} {w : W} (hf : DifferentiableAt ℝ f (y, w))
    (hf' : DifferentiableAt ℝ f' (y, w)) :
    ‖fderiv ℝ (fun w => f (y, w)) w - fderiv ℝ (fun w => f' (y, w)) w‖ ≤
      ‖fderiv ℝ (fun z => f z - f' z) (y, w)‖ := by
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) y w
  have e : fderiv ℝ (fun w => f (y, w)) w = (fderiv ℝ f (y, w)).comp (inr ℝ Y W) :=
    (hf.hasFDerivAt.comp (f := fun w => (y, w)) w hi).fderiv
  have e' : fderiv ℝ (fun w => f' (y, w)) w = (fderiv ℝ f' (y, w)).comp (inr ℝ Y W) :=
    (hf'.hasFDerivAt.comp (f := fun w => (y, w)) w hi).fderiv
  rw [e, e', ← sub_comp, fderiv_fun_sub hf hf']
  exact (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ _ _))

/-- A fixed variable linear map at a fixed variable point carries `C¹` small functions to `C¹`
small ones, uniformly on a compact set. -/
theorem eventually_clm_apply_comp_small {ι Z W G H : Type*} {F : Filter ι}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E : Set Z} (hE : IsOpen E) {Λ : Z → G →L[ℝ] H} (hΛ : ContDiffOn ℝ ∞ Λ E) {θ : Z → W}
    (hθ : ContDiffOn ℝ ∞ θ E) {N : Set Z} (hN : IsCompact N) (hNE : N ⊆ E) {p : W → Prop}
    {Δ : ι → W → G}
    (hΔ : ∀ ε > 0, ∀ᶠ i in F, ∀ e ∈ θ '' N, ‖Δ i e‖ ≤ ε ∧
      (p e → DifferentiableAt ℝ (Δ i) e ∧ ‖fderiv ℝ (Δ i) e‖ ≤ ε))
    {f : ι → Z → H} (hf : ∀ i, ∀ w ∈ E, f i w = Λ w (Δ i (θ w))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ w ∈ N, p (θ w) → ‖f i w‖ ≤ ε ∧ ‖fderiv ℝ (f i) w‖ ≤ ε := by
  obtain ⟨C₀, hC₀⟩ := hN.exists_bound_of_continuousOn (hΛ.continuousOn.mono hNE)
  obtain ⟨C₁, hC₁⟩ := hN.exists_bound_of_continuousOn
    ((hΛ.continuousOn_fderiv_of_isOpen hE (by simp)).mono hNE)
  obtain ⟨C₂, hC₂⟩ := hN.exists_bound_of_continuousOn
    ((hθ.continuousOn_fderiv_of_isOpen hE (by simp)).mono hNE)
  set M := |C₀| * |C₂| + |C₁| + |C₀| + 1 with hM
  have hMpos : 0 < M := by positivity
  have hq : 0 ≤ ε / M := (div_pos hε hMpos).le
  have hMle : ∀ c, c ≤ M → c * (ε / M) ≤ ε := fun c hc =>
    (mul_le_mul_of_nonneg_right hc hq).trans_eq (mul_div_cancel₀ ε hMpos.ne')
  filter_upwards [hΔ _ (div_pos hε hMpos)] with i hi w hw hpw
  obtain ⟨hval, hd⟩ := hi (θ w) ⟨w, hw, rfl⟩
  obtain ⟨hdd, hder⟩ := hd hpw
  have heq : f i =ᶠ[𝓝 w] fun w => Λ w (Δ i (θ w)) :=
    eventually_of_mem (hE.mem_nhds (hNE hw)) fun w' hw' => hf i w' hw'
  have h₀ := (hC₀ w hw).trans (le_abs_self C₀)
  have h₁ := (hC₁ w hw).trans (le_abs_self C₁)
  have h₂ := (hC₂ w hw).trans (le_abs_self C₂)
  constructor
  · rw [heq.eq_of_nhds]
    exact ((le_opNorm _ _).trans (mul_le_mul h₀ hval (norm_nonneg _) (abs_nonneg _))).trans
      (hMle _ (by linarith [mul_nonneg (abs_nonneg C₀) (abs_nonneg C₂), abs_nonneg C₁]))
  · rw [heq.fderiv_eq]
    refine (norm_fderiv_clm_apply_comp_le
      ((hΛ.differentiableOn (by simp)).differentiableAt (hE.mem_nhds (hNE hw)))
      ((hθ.differentiableOn (by simp)).differentiableAt (hE.mem_nhds (hNE hw))) hdd).trans ?_
    refine le_trans ?_ (hMle (|C₀| * |C₂| + |C₁|) (by linarith [abs_nonneg C₀]))
    calc ‖Λ w‖ * (‖fderiv ℝ (Δ i) (θ w)‖ * ‖fderiv ℝ θ w‖) + ‖fderiv ℝ Λ w‖ * ‖Δ i (θ w)‖ ≤
          |C₀| * (ε / M * |C₂|) + |C₁| * (ε / M) := by gcongr
      _ = (|C₀| * |C₂| + |C₁|) * (ε / M) := by ring

/-- Fixed variable linear maps on both sides, or a fixed variable vector, carry `C¹` small
endomorphisms to `C¹` small maps, uniformly on a compact set. -/
theorem eventually_conj_comp_small {ι Z W G : Type*} {F : Filter ι}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {E : Set Z} (hE : IsOpen E) {P Q : Z → G →L[ℝ] G}
    (hP : ContDiffOn ℝ ∞ P E) (hQ : ContDiffOn ℝ ∞ Q E) {v : Z → G} (hv : ContDiffOn ℝ ∞ v E)
    {θ : Z → W} (hθ : ContDiffOn ℝ ∞ θ E) {N : Set Z} (hN : IsCompact N) (hNE : N ⊆ E)
    {p : W → Prop} {Δ : ι → W → G →L[ℝ] G}
    (hΔ : ∀ ε > 0, ∀ᶠ i in F, ∀ e ∈ θ '' N, ‖Δ i e‖ ≤ ε ∧
      (p e → DifferentiableAt ℝ (Δ i) e ∧ ‖fderiv ℝ (Δ i) e‖ ≤ ε))
    {f : ι → Z → G →L[ℝ] G} {g : ι → Z → G}
    (hfg : ∀ i, ∀ w ∈ E, f i w = (P w).comp ((Δ i (θ w)).comp (Q w)) ∧
      g i w = P w (Δ i (θ w) (v w))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ w ∈ N, p (θ w) →
      ‖f i w‖ ≤ ε ∧ ‖fderiv ℝ (f i) w‖ ≤ ε ∧ ‖fderiv ℝ (g i) w‖ ≤ ε := by
  have hA := eventually_clm_apply_comp_small hE
    (Λ := fun w => (compL ℝ G G G (P w)).comp ((compL ℝ G G G).flip (Q w)))
    (((compL ℝ G G G).contDiff.comp_contDiffOn hP).clm_comp
      ((compL ℝ G G G).flip.contDiff.comp_contDiffOn hQ)) hθ hN hNE hΔ
    (fun i w hw => (hfg i w hw).1) hε
  have hB := eventually_clm_apply_comp_small hE
    (Λ := fun w => (P w).comp (ContinuousLinearMap.apply ℝ G (v w)))
    (hP.clm_comp (ContDiff.comp_contDiffOn (g := ContinuousLinearMap.apply ℝ G)
      (ContinuousLinearMap.contDiff _) hv)) hθ hN hNE hΔ
    (fun i w hw => (hfg i w hw).2) hε
  filter_upwards [hA, hB] with i hi hi' w hw hp
  exact ⟨(hi w hw hp).1, (hi w hw hp).2, (hi' w hw hp).2⟩

/-- The coefficients of converging families converge uniformly on compact sets, together with
their first derivatives. -/
theorem FamilyOn.eventually_coeff_close {W E X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] {K : Set W}
    (hK : UniqueDiffOn ℝ K) {ι : Type*} {F : Filter ι} {J : ι → FamilyOn.Family E X K}
    {J' : FamilyOn.Family E X K} (h : Tendsto J F (𝓝 J')) {x₀ : X} {L : Set (W × E)}
    (hL : IsCompact L) (hLs : L ⊆ FamilyOn.domain E K x₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ e ∈ L, ‖FamilyOn.coeff (J i) x₀ e - FamilyOn.coeff J' x₀ e‖ ≤ ε ∧
      ‖fderivWithin ℝ (FamilyOn.coeff (J i) x₀) (FamilyOn.domain E K x₀) e -
        fderivWithin ℝ (FamilyOn.coeff J' x₀) (FamilyOn.domain E K x₀) e‖ ≤ ε := by
  have hc := fun k => FamilyOn.tendstoUniformlyOn_coeffDeriv_iff.1
    (FamilyOn.tendsto_nhds_iff.1 h x₀ k L hL hLs) ε hε
  filter_upwards [hc 0, hc 1] with i h₀ h₁ e he
  have hu := (hK.prod (isOpen_extChartAt_target x₀).uniqueDiffOn) e (hLs he)
  have h₀' := h₀ e he
  have h₁' := h₁ e he
  rw [dist_comm, dist_iteratedFDerivWithin_zero, dist_eq_norm] at h₀'
  rw [dist_comm, dist_iteratedFDerivWithin_one _ _ hu hu, dist_eq_norm] at h₁'
  exact ⟨h₀'.le, h₁'.le⟩

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Φ : (ℝ × ℝ) × E → X} {V : Set ((ℝ × ℝ) × E)}

/-- Near a point the differences of the two coefficients of fields are the difference of the
fields in one chart between two linear maps, and one linear map of its value at a vector. -/
theorem exists_chart_affine (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) {q₀ : (ℝ × ℝ) × E}
    (hq₀ : q₀ ∈ V) :
    ∃ (U : Set ((ℝ × ℝ) × E)) (x₀ : X) (γ : (ℝ × ℝ) × E → E)
      (P Q : (ℝ × ℝ) × E → E →L[ℝ] E)
      (v : (ℝ × ℝ) × E → E),
      IsOpen U ∧ q₀ ∈ U ∧ ContDiffOn ℝ ∞ γ U ∧
      MapsTo γ U (extChartAt 𝓘(ℝ, E) x₀).target ∧
      ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ Q U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀ A A' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        ∀ q ∈ U,
        GLUB.chartA Φ (fun _ => A) q - GLUB.chartA Φ (fun _ => A') q =
            (P q).comp ((coefficients (fun _ => A) x₀ (0, γ q) -
              coefficients (fun _ => A') x₀ (0, γ q)).comp (Q q)) ∧
          GLUB.chartB Φ (fun _ => A) q - GLUB.chartB Φ (fun _ => A') q =
            P q ((coefficients (fun _ => A) x₀ (0, γ q) -
              coefficients (fun _ => A') x₀ (0, γ q)) (v q)) := by
  obtain ⟨U, x₀, hU, hqU, hUV, hsrc, hg, hfib, hd, hi⟩ :=
    TR.exists_chartNeighbourhood hV hΦ hinv hq₀
  refine ⟨U, x₀, extChartAt 𝓘(ℝ, E) x₀ ∘ Φ, _, _, _, hU, hqU, hg,
    fun q hq => (extChartAt 𝓘(ℝ, E) x₀).map_source
      (by rw [extChartAt_source]; exact hsrc hq), hi, hfib,
    hd.clm_apply (contDiffOn_const (c := (((0 : ℝ), (1 : ℝ)), (0 : E)))),
    fun A A' q hq => ?_⟩
  have key := fun B : ∀ x : X,
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x =>
    GLUB.chart_coefficients_eq (J := fun _ => B)
      ((hΦ.contMDiffAt (hV.mem_nhds (hUV hq))).mdifferentiableAt (by simp))
      (hsrc hq) (hinv q (hUV hq))
  refine ⟨?_, ?_⟩
  · rw [(key A).2.1, (key A').2.1, sub_comp, comp_sub]
    rfl
  · rw [(key A).2.2, (key A').2.2, sub_apply, map_sub, map_add, map_add, add_sub_add_left_eq_sub]
    rfl

end Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J₀ : RectangleFields S d} {l u : ℝ}

/-- Points over the open disc of positive heights are interior to the rectangles. -/
theorem rectangleDomain_mem_nhds {e : ℝ × ℂ} (hh : 0 < e.1) (hw : ‖e.2‖ < 1) :
    rectangleDomain ∈ 𝓝 e := by
  refine mem_of_superset ((isOpen_Ioi.prod isOpen_ball).mem_nhds
    (show e ∈ Ioi (0 : ℝ) ×ˢ ball (0 : ℂ) 1 from ⟨hh, mem_ball_zero_iff.2 hw⟩)) ?_
  rintro ⟨h, w⟩ ⟨hh', hw'⟩
  refine ⟨hh', ball_subset_closedBall hw', fun hv => ?_⟩
  rw [rectangleCorners_eq] at hv
  obtain ⟨k, hk⟩ := hv
  have := (rectangleCorner_left h k).1
  rw [hk, ← dist_zero_right] at this
  exact (mem_ball.1 hw').ne this

/-- Along `F` the families `J` come `C¹` close to `K` in the chart at `x₀`: uniformly on compact
sets, with the derivative inside the rectangles. -/
def AreCloseAlong {ι : Type*} (F : Filter ι) (J : ι → RectangleFields S d)
    (K : RectangleFields S d) (x₀ : SymmetricProductSpace S d) : Prop :=
  ∀ L : Set ((ℝ × ℂ) × (Fin d → ℂ)), IsCompact L →
    L ⊆ rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target → ∀ ε > 0,
    ∀ᶠ i in F, ∀ e ∈ L,
      ‖coefficients (fun _ => J i e.1) x₀ (0, e.2) - coefficients (fun _ => K e.1) x₀ (0, e.2)‖ ≤
          ε ∧
      (0 < e.1.1 → ‖e.1.2‖ < 1 →
        DifferentiableAt ℝ (fun e => coefficients (fun _ => J i e.1) x₀ (0, e.2) -
          coefficients (fun _ => K e.1) x₀ (0, e.2)) e ∧
        ‖fderiv ℝ (fun e => coefficients (fun _ => J i e.1) x₀ (0, e.2) -
          coefficients (fun _ => K e.1) x₀ (0, e.2)) e‖ ≤ ε)

/-- **Converging members are `C¹` close in every chart**, as fields on all rectangles. -/
theorem areCloseAlong_extendFamily (hl : 0 < l) (hlu : l ≤ u) {ι : Type*} {F : Filter ι}
    {J : ι → PerturbedSpace V g J₀ l u} {K : PerturbedSpace V g J₀ l u}
    (ht : Tendsto J F (𝓝 K)) (x₀ : SymmetricProductSpace S d) :
    AreCloseAlong F (fun i => extendFamily J₀ (J i).1) (extendFamily J₀ K.1) x₀ := by
  intro L hL hLs ε hε
  obtain ⟨hB, hconv, hint⟩ := rectangleBody_spec hl hlu
  have hu := uniqueDiffOn_convex hconv hint
  have hL'c : IsCompact (L ∩ rectangleBody l u ×ˢ (univ : Set (Fin d → ℂ))) :=
    hL.inter_right (hB.isClosed.prod isClosed_univ)
  filter_upwards [FamilyOn.eventually_coeff_close hu ((continuous_subtype_val.tendsto K).comp ht)
    hL'c (fun e he => ⟨he.2.1, (hLs he.1).2⟩) hε] with i hi e he
  have hout : ∀ q, q ∉ rectangleCore l u →
      extendFamily J₀ (J i).1 q = extendFamily J₀ K.1 q := fun q hq => by
    rw [extendFamily_eq_of_notMem _ hq, extendFamily_eq_of_notMem _ hq]
  have hin : ∀ (M : PerturbedSpace V g J₀ l u) (q : ℝ × ℂ), q ∈ rectangleBody l u →
      extendFamily J₀ M.1 q = M.1 q := fun M q hq => by
    classical exact if_pos hq
  refine ⟨?_, fun hh hw => ?_⟩
  · by_cases hb : e.1 ∈ rectangleBody l u
    · rw [hin _ _ hb, hin _ _ hb]
      exact (hi e ⟨he, hb, mem_univ _⟩).1
    · have hc : e.1 ∉ rectangleCore l u := fun hc =>
        hb ⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, (hLs he).1.2.1,
          hc.2.1.le.trans (by norm_num), by linarith [hc.2.2]⟩
      rw [hout _ hc, sub_self, norm_zero]
      exact hε.le
  · have hnd := rectangleDomain_mem_nhds hh hw
    have hnhds : 𝓝[rectangleDomain] e.1 = 𝓝 e.1 := nhdsWithin_eq_nhds.2 hnd
    rcases body_or_outside (a := l) (b := u) hl (q := e.1) with hev | hev <;> rw [hnhds] at hev
    · have hDn := prod_mem_nhds hev ((isOpen_extChartAt_target x₀).mem_nhds (hLs he).2)
      have heq : (fun e : (ℝ × ℂ) × (Fin d → ℂ) =>
          coefficients (fun _ => extendFamily J₀ (J i).1 e.1) x₀ (0, e.2) -
            coefficients (fun _ => extendFamily J₀ K.1 e.1) x₀ (0, e.2)) =ᶠ[𝓝 e]
          fun e => FamilyOn.coeff (J i).1 x₀ e - FamilyOn.coeff K.1 x₀ e :=
        ((continuous_fst.tendsto e).eventually hev).mono fun e' he' => by
          simp only [FamilyOn.coeff, hin _ _ he']
      have hd := fun M : PerturbedSpace V g J₀ l u =>
        (((M.2.1.1 x₀).differentiableOn (by simp)) e (mem_of_mem_nhds hDn)
          ).hasFDerivWithinAt.hasFDerivAt hDn
      refine ⟨((hd (J i)).fun_sub (hd K)).differentiableAt.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.fderiv_eq, ((hd (J i)).fun_sub (hd K)).fderiv]
      exact (hi e ⟨he, mem_of_mem_nhds hev, mem_univ _⟩).2
    · have heq : (fun e : (ℝ × ℂ) × (Fin d → ℂ) =>
          coefficients (fun _ => extendFamily J₀ (J i).1 e.1) x₀ (0, e.2) -
            coefficients (fun _ => extendFamily J₀ K.1 e.1) x₀ (0, e.2)) =ᶠ[𝓝 e] fun _ => 0 :=
        ((continuous_fst.tendsto e).eventually hev).mono fun e' he' => by
          simp [hout _ he']
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq heq, ?_⟩
      rw [heq.fderiv_eq, fderiv_const_apply]
      exact ContinuousLinearMap.opNorm_zero.trans_le hε.le

/-- Beyond a core of the strip without the punctures the band reads points near the vertices. -/
theorem exists_rectanglePoint_near_vertex {h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ R', ∀ q ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ),
      q ∉ Punctured.core ({0, h} : Finset ℝ) R' →
        ∀ δ, |δ| < bandRadius h →
          ∃ k, ‖(rectanglePoint h δ q).2 - rectangleCorner (h + δ) k‖ < ε := by
  obtain ⟨T, hT⟩ := exists_rectanglePoint_near_corners hh hε
  refine ⟨T, fun q hq hqc δ hδ => ?_⟩
  have hq' : q ∈ rectangleStrip h := rectangleStrip_eq h ▸ hq
  obtain ⟨h₀, h₃, h₁, h₂⟩ := hT δ hδ q hq'
  by_cases ht : T < q.2
  · exact ⟨3, h₃ ht⟩
  by_cases ht' : q.2 < -T
  · exact ⟨0, h₀ ht'⟩
  obtain ⟨c', hc', hlt⟩ : ∃ c' ∈ ({0, h} : Finset ℝ),
      cornerSize c' (Complex.equivRealProdCLM.symm q) < Real.exp (-(2 * Real.pi * T)) := by
    by_contra hne
    push Not at hne
    exact hqc ⟨⟨hq'.1.1, by linarith, by linarith⟩, hne⟩
  have hdeep : (cornerCoordAt c' q).2 < -T := by
    rw [Punctured.cornerSize_eq_exp hc' hq, ← cornerCoordAt_eq, Real.exp_lt_exp] at hlt
    nlinarith [Real.pi_pos]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
  rcases hc' with rfl | rfl
  · rw [cornerCoordAt_zero] at hdeep
    exact ⟨1, (h₁ hdeep).1⟩
  · exact ⟨2, (h₂ hdeep).1⟩

/-- Near the vertices nothing is perturbed. -/
theorem notMem_rectangleCore_of_near {t : ℝ} {k : Fin 4} {w : ℂ} (hw : (t, w) ∈ rectangleDomain)
    (hd : ‖w - rectangleCorner t k‖ < 1 / 20) : (t, w) ∉ rectangleCore l u := fun hc =>
  notMem_bodyDisc_of_near (rectangleCorner_left t k).1 (rectangleCorner_left t k).2 hd
    ⟨hw.2.1, hc.2.1.le.trans (by norm_num), by linarith [hc.2.2]⟩

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R h : ℝ}
  {Ta Tb Tc Td : Set (SymmetricProductSpace S d)} {x y z v : SymmetricProductSpace S d}

/-- On a compact part of the strip, the translations and the values both coefficients read
through the band are `C¹` close along families that are `C¹` close in every chart. -/
theorem eventually_chart_family_close
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V₀ W₀ ρ R) {ι : Type*} {F : Filter ι}
    {J : ι → RectangleFields S d} {K : RectangleFields S d}
    (hJK : ∀ x₀, AreCloseAlong F J K x₀)
    {L : Set ((ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)))} (hL : IsCompact L)
    (hLs : ∀ w ∈ L, w.1 ∈ rectangleStrip h ∧ |w.2.1.2| < bandRadius h ∧ (w.1, w.2.2) ∈ V₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ w ∈ L, w.1 ∈ openStrip →
      ‖GLUB.chartA Φ (fun _ => J i (rectanglePoint h w.2.1.2 w.1))
            (w.1, w.2.2) -
          GLUB.chartA Φ (fun _ => K (rectanglePoint h w.2.1.2 w.1))
            (w.1, w.2.2)‖ ≤ ε ∧
      ‖fderiv ℝ (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
          GLUB.chartA Φ (fun _ => J i (rectanglePoint h w.2.1.2 w.1))
              (w.1, w.2.2) -
            GLUB.chartA Φ (fun _ => K (rectanglePoint h w.2.1.2 w.1))
              (w.1, w.2.2)) w‖ ≤ ε ∧
      ‖fderiv ℝ (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
          GLUB.chartB Φ (fun _ => J i (rectanglePoint h w.2.1.2 w.1))
              (w.1, w.2.2) -
            GLUB.chartB Φ (fun _ => K (rectanglePoint h w.2.1.2 w.1))
              (w.1, w.2.2)) w‖ ≤ ε := by
  have hh := H.height_pos
  refine hL.induction_on (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s s' hs h => h.mono fun n hn w hw => hn w (hs hw))
    (fun s s' h h' => (h.and h').mono fun n hn w hw => hw.elim (hn.1 w) (hn.2 w))
    fun w₀ hw₀ => ?_
  obtain ⟨U, x₀, γ, P, Q, v, hU, hqU, hγ, hγT, hP, hQ, hv, hf⟩ :=
    exists_chart_affine H.isOpen_source H.contMDiffOn H.isInvertible (hLs w₀ hw₀).2.2
  set π' : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) →
      (ℝ × ℝ) × (Fin d → ℂ) := fun w => (w.1, w.2.2)
  have hπc : ContDiff ℝ ∞ π' := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
      bandPoint h w.2.1.2 w.1 :=
    (contDiff_bandPoint h).comp
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk contDiff_fst)
  have hlin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  -- an open set on which the data are smooth
  set E : Set ((ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ))) :=
    π' ⁻¹' U ∩ {w | Complex.exp (Real.pi * Complex.I *
      (((bandPoint h w.2.1.2 w.1).1 : ℂ) + (bandPoint h w.2.1.2 w.1).2 * Complex.I)) +
        Complex.I ≠ 0}
  have hEo : IsOpen E := (hU.preimage hπc.continuous).inter (isOpen_ne_fun
    ((Complex.continuous_exp.comp (continuous_const.mul (hlin.comp hb).continuous)).add
      continuous_const) continuous_const)
  have hw₀E : w₀ ∈ E := ⟨hqU, exp_pi_I_mul_add_I_ne_zero
    (by simpa [bandPoint] using (hLs w₀ hw₀).1.1.1.1)
    (by simpa [bandPoint] using (hLs w₀ hw₀).1.1.1.2)⟩
  set θ : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) →
      (ℝ × ℂ) × (Fin d → ℂ) := fun w => (rectanglePoint h w.2.1.2 w.1, γ (π' w))
  have hθ : ContDiffOn ℝ ∞ θ E :=
    (((contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).contDiffOn).prodMk
      fun w hw => ((StripDisc.contDiffAt_stripMap hw.2).comp w
        (hlin.comp hb).contDiffAt).contDiffWithinAt).prodMk
      (hγ.comp hπc.contDiffOn fun w hw => hw.1)
  obtain ⟨κ, hκ, hκE⟩ := nhds_basis_closedBall.mem_iff.1 (hEo.mem_nhds hw₀E)
  have hNE : closedBall w₀ κ ∩ L ⊆ E := fun w hw => hκE hw.1
  have hN := (isCompact_closedBall w₀ κ).inter hL
  have hclose := fun ε (hε : 0 < ε) => hJK x₀ _
    (hN.image_of_continuousOn (hθ.continuousOn.mono hNE))
    (image_subset_iff.2 fun w hw =>
      ⟨rectanglePoint_mem hh (hLs w hw.2).2.1 (hLs w hw.2).1, hγT (hNE hw).1⟩) ε hε
  refine ⟨closedBall w₀ κ ∩ L,
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds w₀ hκ)) self_mem_nhdsWithin, ?_⟩
  have hAB := eventually_conj_comp_small hEo (hP.comp hπc.contDiffOn fun w hw => hw.1)
    (hQ.comp hπc.contDiffOn fun w hw => hw.1) (hv.comp hπc.contDiffOn fun w hw => hw.1) hθ hN hNE
    (p := fun e => 0 < e.1.1 ∧ ‖e.1.2‖ < 1)
    (fun ε hε => (hclose ε hε).mono fun i hi e he => ⟨(hi e he).1, fun hp => (hi e he).2 hp.1 hp.2⟩)
    (f := fun i w =>
      GLUB.chartA Φ (fun _ => J i (rectanglePoint h w.2.1.2 w.1)) (π' w) -
        GLUB.chartA Φ (fun _ => K (rectanglePoint h w.2.1.2 w.1)) (π' w))
    (g := fun i w =>
      GLUB.chartB Φ (fun _ => J i (rectanglePoint h w.2.1.2 w.1)) (π' w) -
        GLUB.chartB Φ (fun _ => K (rectanglePoint h w.2.1.2 w.1)) (π' w))
    (fun i w hw => hf _ _ (π' w) hw.1) hε
  filter_upwards [hAB] with i hi w hw hwo
  have hp : 0 < (θ w).1.1 ∧ ‖(θ w).1.2‖ < 1 :=
    ⟨show 0 < h + w.2.1.2 by
        linarith [neg_abs_le w.2.1.2, bandRadius_le h, (hLs w hw.2).2.1],
      norm_stripMap_lt (by simpa [bandPoint] using hwo.1.1)
        (by simpa [bandPoint] using hwo.1.2)⟩
  exact hi w hw hp

/-- Over the open strip the coefficients of a smooth family read through the band are
differentiable in the point, the translation and the value together. -/
theorem differentiableAt_chart_family
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {σ : Fin 4 → ℝ → ℝ} {M : RectangleFields S d} (hM : IsMovedRectangleFamily V g P σ M)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V₀ W₀ ρ R)
    {w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ))}
    (hw : w.1 ∈ openStrip) (hδ : |w.2.1.2| < bandRadius h) (hη : ‖w.2.2‖ < ρ) :
    DifferentiableAt ℝ (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
      GLUB.chartA Φ (fun _ => M (rectanglePoint h w.2.1.2 w.1)) (w.1, w.2.2)) w ∧
    DifferentiableAt ℝ (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
      GLUB.chartB Φ (fun _ => M (rectanglePoint h w.2.1.2 w.1)) (w.1, w.2.2) +
        (w.2.1.2 * deriv (rectangleBandWeight h) w.1.2) •
          GLUB.chartB Φ (fun _ _ => 0) (w.1, w.2.2)) w := by
  have hh := H.height_pos
  set S' : Set ((ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ))) :=
    openStrip ×ˢ ((univ ×ˢ Ioo (-bandRadius h) (bandRadius h)) ×ˢ ball 0 ρ)
  have hnhds : S' ∈ 𝓝 w :=
    ((isOpen_Ioo.prod isOpen_univ).prod ((isOpen_univ.prod isOpen_Ioo).prod isOpen_ball)).mem_nhds
      ⟨hw, ⟨mem_univ _, abs_lt.1 hδ⟩, mem_ball_zero_iff.2 hη⟩
  have hπc : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
      (w.1, w.2.2) := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hS'V : MapsTo (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
      (w.1, w.2.2)) S' V₀ := fun w hw =>
    H.subset_source ⟨openStrip_subset_rectangleStrip h hw.1, hw.2.2⟩
  have hpt : ContDiffOn ℝ ∞
      (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
        rectanglePoint h w.2.1.2 w.1) S' :=
    ((contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).contDiffOn).prodMk
      (contDiffOn_trianglePoint.comp ((contDiff_bandPoint h).comp
        ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk contDiff_fst)).contDiffOn
        fun b hb => ⟨⟨hb.1.1.1.le, hb.1.1.2.le⟩, trivial⟩)
  have hco : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : ((ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ))) × (Fin d → ℂ) =>
        coefficients (fun _ => M (rectanglePoint h b.1.2.1.2 b.1.1)) x₀ (0, b.2))
      (S' ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := fun x₀ =>
    (contDiffOn_coefficients_family hM.smooth x₀).comp
      (f := fun b : ((ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ))) × (Fin d → ℂ) =>
        (rectanglePoint h b.1.2.1.2 b.1.1, b.2))
      ((hpt.comp contDiff_fst.contDiffOn fun b hb => hb.1).prodMk contDiff_snd.contDiffOn)
      fun b hb => ⟨rectanglePoint_mem hh (abs_lt.2 hb.1.2.1.2)
        (openStrip_subset_rectangleStrip h hb.1.1), hb.2⟩
  have hsmooth := contDiffOn_chartA_chartB_family H.isOpen_source H.contMDiffOn H.isInvertible
    hπc.contDiffOn hS'V (fun w => M (rectanglePoint h w.2.1.2 w.1)) hco
  have hextra : ContDiffOn ℝ ∞
      (fun w : (ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ)) =>
        (w.2.1.2 * deriv (rectangleBandWeight h) w.1.2) •
          GLUB.chartB Φ (fun _ _ => 0) (w.1, w.2.2)) S' :=
    (((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).mul
      ((contDiff_infty_iff_deriv.1 (contDiff_bandWeight (h := h))).2.comp
        (contDiff_snd.comp contDiff_fst))).contDiffOn).smul
      (contDiffOn_chartA_chartB_family H.isOpen_source H.contMDiffOn H.isInvertible
        hπc.contDiffOn hS'V (fun _ _ => 0) fun x₀ =>
          (contDiffOn_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr fun b _ =>
            ContinuousLinearMap.ext fun w => by
              change (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
                (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) _) 0 = 0
              exact map_zero _).2
  exact ⟨(hsmooth.1.differentiableOn (by simp)).differentiableAt hnhds,
    ((hsmooth.2.differentiableOn (by simp)).differentiableAt hnhds).fun_add
      ((hextra.differentiableOn (by simp)).differentiableAt hnhds)⟩

variable {a b c e : Fin d → Circle → S}

/-- **Converging families give converging coefficients,** when all the families are one near the
vertices and converging ones are `C¹` close in every chart. -/
theorem hasConvergingRectangleCoefficients_of_close {𝒥 : Type*} [TopologicalSpace 𝒥]
    {fam : 𝒥 → RectangleFields S d}
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {σ : Fin 4 → ℝ → ℝ} (hfam : ∀ J, IsMovedRectangleFamily V g P σ (fam J))
    (hagree : ∀ A B : ℝ, 0 < A → ∃ ε > 0, ∀ J K, ∀ t ∈ Icc A B, ∀ (k : Fin 4) (w : ℂ),
      (t, w) ∈ rectangleDomain → ‖w - rectangleCorner t k‖ < ε → fam J (t, w) = fam K (t, w))
    (hclose : ∀ x₀ {J : ℕ → 𝒥} {K : 𝒥}, Tendsto J atTop (𝓝 K) →
      AreCloseAlong atTop (fun n => fam (J n)) (fam K) x₀) :
    HasConvergingRectangleCoefficients a b c e fam := by
  intro x y z v h h5 Φ Ψ V₀ W₀ ρ R H J K hJ
  have hh := H.height_pos
  have hS := rectangleStrip_eq h
  obtain ⟨ε₀, hε₀, hfix⟩ := hagree (h / 2) (2 * h) (half_pos hh)
  obtain ⟨R', hR'⟩ := exists_rectanglePoint_near_vertex hh hε₀
  refine ⟨R', fun n q hq hqc w hw => ?_, fun δ₀ hδ₀ r hr ε hε => ?_⟩
  · have hδ : |w.1.2| < bandRadius h := abs_lt.2 hw.1.2
    obtain ⟨k, hk⟩ := hR' q hq hqc w.1.2 hδ
    have hsame : fam (J n) (rectanglePoint h w.1.2 q) = fam K (rectanglePoint h w.1.2 q) :=
      hfix (J n) K _ ⟨by linarith [(abs_lt.1 hδ).1, bandRadius_le h],
        by linarith [(abs_lt.1 hδ).2, bandRadius_le h]⟩ k _
        (rectanglePoint_mem hh hδ (hS ▸ hq)) hk
    constructor <;> simp only [rectangleLead, rectangleZero, hsame]
  obtain ⟨η, hη, hηδ⟩ : ∃ η > 0, ∀ δ, |δ - δ₀| ≤ η → |δ| < bandRadius h :=
    ⟨(bandRadius h - |δ₀|) / 2, by linarith, fun δ hδ => by
      linarith [abs_sub_abs_le_abs_sub δ δ₀]⟩
  -- the variables are the point, the translation with the idle parameter, and the value
  set L : Set ((ℝ × ℝ) × ((EuclideanSpace ℝ (Fin 0) × ℝ) × (Fin d → ℂ))) :=
    Punctured.core ({0, h} : Finset ℝ) R' ×ˢ
      (closedBall ((0 : EuclideanSpace ℝ (Fin 0)), δ₀) η ×ˢ closedBall 0 r)
  have hLs : ∀ w ∈ L, w.1 ∈ rectangleStrip h ∧ |w.2.1.2| < bandRadius h ∧
      (w.1, w.2.2) ∈ V₀ := fun w hw => by
    have hs : w.1 ∈ rectangleStrip h := hS ▸ Punctured.core_subset hw.1
    refine ⟨hs, hηδ _ ?_, H.subset_source ⟨hs, closedBall_subset_ball hr hw.2.2⟩⟩
    have h1 := norm_snd_le (w.2.1 - ((0 : EuclideanSpace ℝ (Fin 0)), δ₀))
    rw [← dist_eq_norm, Prod.snd_sub, Real.norm_eq_abs] at h1
    exact h1.trans (mem_closedBall.1 hw.2.1)
  have main := eventually_chart_family_close H (fun x₀ => hclose x₀ hJ)
    ((Punctured.isCompact_core _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) : IsCompact L) hLs hε
  have hnear : ∀ᶠ e in 𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), δ₀),
      e ∈ closedBall ((0 : EuclideanSpace ℝ (Fin 0)), δ₀) η := closedBall_mem_nhds _ hη
  filter_upwards [main.prod_inl (𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), δ₀)), hnear.prod_inr atTop]
    with nw hn hball q hq η' hη'
  have hwL : (q, (nw.2, η')) ∈ L := ⟨hq.1, hball, hη'⟩
  obtain ⟨hval, hdA, hdB⟩ := hn (q, (nw.2, η')) hwL hq.2
  have hd := fun M : 𝒥 => differentiableAt_chart_family (hfam M) H (w := (q, (nw.2, η'))) hq.2
    (hLs _ hwL).2.1 ((mem_closedBall_zero_iff.1 hη').trans_lt hr)
  refine ⟨hval, (norm_fderiv_slice_sub_le (hd (J nw.1)).1 (hd K).1).trans hdA, ?_⟩
  refine (norm_fderiv_slice_sub_le (hd (J nw.1)).2 (hd K).2).trans ?_
  simpa only [add_sub_add_right_eq_sub] using hdB

/-- **Converging perturbed families give converging coefficients.** -/
theorem hasConvergingRectangleCoefficients_perturbedSpace (hl : 0 < l) (hlu : l ≤ u)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {σ : ℝ → ℝ}
    (hJ₀ : IsRectangleFamily V g P σ J₀) :
    HasConvergingRectangleCoefficients a b c e
      fun J : PerturbedSpace V g J₀ l u => extendFamily J₀ J.1 :=
  hasConvergingRectangleCoefficients_of_close
    (fun J => (isRectangleFamily_extendFamily hJ₀ hl J).moved)
    (fun _ _ _ => ⟨1 / 20, by norm_num, fun J K t _ k w hw hd => by
      rw [extendFamily_eq_of_notMem _ (notMem_rectangleCore_of_near hw hd),
        extendFamily_eq_of_notMem _ (notMem_rectangleCore_of_near hw hd)]⟩)
    fun x₀ {_ _} ht => areCloseAlong_extendFamily hl hlu ht x₀

end FloerAnalysis
