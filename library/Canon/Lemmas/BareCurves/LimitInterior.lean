/-
Limits of holomorphic bare maps are holomorphic at interior points.
-/
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.BareCurves.ExactApproach
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.InteriorLimit
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# Limits of holomorphic bare maps

Bare maps that are holomorphic for converging structures and tend to a bare map have a holomorphic
limit, at the interior points off the finite set of the limit.  The maps are close after holomorphic
embeddings of parts of the domain of the limit.  The composites with these embeddings satisfy the
equation in charts, and there interior regularity applies.

## Main results

* `BareCurves.equation_edgePoint_comp`: the composite of a holomorphic curve with a holomorphic
  embedding satisfies the equation in charts.
* `BareCurves.isHolomorphicAt_of_tendsto`: limits of holomorphic bare maps are holomorphic inside.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter FloerAnalysis Manifold Metric Set SkeinCount
open Topology
open TopologicalSpace (Opens)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Calculus

variable {E : Type*} [NormedAddCommGroup E]

/-- The equation of a holomorphic curve in other coordinates of its domain. -/
theorem equation_comp [NormedSpace ℝ E] {h : ℝ × ℝ → E} {A : E →L[ℝ] E} (hA : ∀ a, A (A a) = -a)
    {F : ℂ → ℂ} {z : ℝ × ℝ} (hF : AnalyticAt ℂ F (edgeNumber z))
    (hh : ContDiffAt ℝ ∞ h ((F (edgeNumber z)).im, -(F (edgeNumber z)).re))
    (heq : fderiv ℝ h ((F (edgeNumber z)).im, -(F (edgeNumber z)).re) (1, 0) +
      A (fderiv ℝ h ((F (edgeNumber z)).im, -(F (edgeNumber z)).re) (0, 1)) = 0) :
    ContDiffAt ℝ ∞ (fun z => h ((F (edgeNumber z)).im, -(F (edgeNumber z)).re)) z ∧
      fderiv ℝ (fun z => h ((F (edgeNumber z)).im, -(F (edgeNumber z)).re)) z (1, 0) +
        A (fderiv ℝ (fun z => h ((F (edgeNumber z)).im, -(F (edgeNumber z)).re)) z (0, 1)) = 0 := by
  let l : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod (-Complex.reCLM)
  set f := deriv F (edgeNumber z)
  set h' := fderiv ℝ h (l (F (edgeNumber z)))
  have h1 : HasFDerivAt (fun z => h (l (F (edgeNumber z))))
      (h'.comp (l.comp ((f • (1 : ℂ →L[ℝ] ℂ)).comp edgeNumber))) z :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp z (l.hasFDerivAt.comp z
      (hF.differentiableAt.hasDerivAt.complexToReal_fderiv.comp z edgeNumber.hasFDerivAt))
  refine ⟨hh.comp z (l.contDiff.contDiffAt.comp z ((hF.contDiffAt.restrict_scalars ℝ).comp z
    edgeNumber.contDiff.contDiffAt)), ?_⟩
  have h2 (a b : ℝ) : h' (a, b) = a • h' (1, 0) + b • h' (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h3 : l (f • edgeNumber (1, 0)) = (f.re, f.im) := by
    simp [l, edgeNumber]
  have h4 : l (f • edgeNumber (0, 1)) = (-f.im, f.re) := by
    simp [l, edgeNumber]
  have h5 : h' (1, 0) = -A (h' (0, 1)) := eq_neg_of_add_eq_zero_left heq
  have h6 := DFunLike.congr_fun h1.fderiv
  refine (congrArg₂ (fun a b => a + A b) ((h6 _).trans ((congrArg h' h3).trans (h2 _ _)))
    ((h6 _).trans ((congrArg h' h4).trans (h2 _ _)))).trans ?_
  simp only [map_add, map_smul, h5, map_neg, hA]
  module

/-- Coefficients near to `A (z, u n z)` tend to `A (z, g z)` if `u n` tends to `g`. -/
theorem tendstoLocallyUniformlyOn_coeff {F : Type*} [NormedAddCommGroup F] {U : Set (ℝ × ℝ)}
    {O : Set ((ℝ × ℝ) × E)} (hO : IsOpen O) {A : (ℝ × ℝ) × E → F} (hA : ContinuousOn A O)
    {u : ℕ → ℝ × ℝ → E} {g : ℝ × ℝ → E} (hg : ContinuousOn g U) (hmem : ∀ z ∈ U, (z, g z) ∈ O)
    (hlim : TendstoLocallyUniformlyOn u g atTop U) {T : ℕ → ℝ × ℝ → F} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hT : ∀ n, ∀ z ∈ U, ‖T n z - A (z, u n z)‖ ≤ b n) :
    TendstoLocallyUniformlyOn T (fun z => A (z, g z)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hlim ⊢
  intro z hz
  have h1 : Tendsto (fun y : ℕ × (ℝ × ℝ) => g y.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (g z)) :=
    (hg z hz).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun y : ℕ × (ℝ × ℝ) => y.2) (atTop ×ˢ 𝓝[U] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h3 : Tendsto A (𝓝 (z, g z)) (𝓝 (A (z, g z))) := hA.continuousAt (hO.mem_nhds (hmem z hz))
  refine ((h3.comp (h2.prodMk_nhds h1)).prodMk_nhds ((h3.comp (h2.prodMk_nhds
    (h1.congr_uniformity (hlim z hz)))).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ?_ (hb.comp tendsto_fst)))).mono_right (nhds_le_uniformity _)
  filter_upwards [tendsto_snd.eventually (eventually_mem_nhdsWithin (a := z) (s := U))] with y hy
  exact (dist_comm _ _).trans_le ((dist_eq_norm _ _).trans_le (hT _ _ hy))

end Calculus

section Charts

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {ψ : S → T} {O : Opens S} {p : S}

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The point with a given complex coordinate. -/
theorem edgePoint_im_neg_re (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (ζ : ℂ) :
    edgePoint c (ζ.im, -ζ.re) = insideParam c ζ := by
  simp [edgePoint, insideParam]

/-- A holomorphic embedding of a part of a surface, in charts: it is holomorphic in the complex
coordinate and sends interior points to interior points. -/
theorem exists_insideParam_comp (hψ : IsHolomorphic fun p : O => ψ p) (hi : InjOn ψ O) (hp : p ∈ O)
    {ζ : ℂ} (hζ : ζ ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p))
    (hζO : insideParam (chartAt (EuclideanHalfSpace 2) p) ζ ∈ O)
    {c : OpenPartialHomeomorph T (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) T)
    (hζc : ψ (insideParam (chartAt (EuclideanHalfSpace 2) p) ζ) ∈ c.source) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F ζ ∧ F ζ ∈ insideTarget c ∧
      ∀ᶠ w in 𝓝 ζ, ψ (insideParam (chartAt (EuclideanHalfSpace 2) p) w) = insideParam c (F w) := by
  set c₀ := chartAt (EuclideanHalfSpace 2) p
  have hne : Nonempty O := ⟨⟨p, hp⟩⟩
  set e := c₀.subtypeRestr hne
  have hea : e ∈ atlas (EuclideanHalfSpace 2) O := chart_mem_atlas _ (⟨p, hp⟩ : O)
  have h1 (w : ℂ) (hw : ofComplex w ∈ e.target) : ((insideParam e w : O) : S) = insideParam c₀ w :=
    c₀.subtypeRestr_symm_apply hne hw
  have h2 : ofComplex ζ ∈ e.target := by
    have h := c₀.map_subtype_source hne (x := ⟨insideParam c₀ ζ, hζO⟩) (c₀.map_target hζ.2)
    rwa [show c₀ (insideParam c₀ ζ) = ofComplex ζ from c₀.right_inv hζ.2] at h
  set F : ℂ → ℂ := toComplex ∘ (c ∘ (fun p : O => ψ p) ∘ e.symm) ∘ ofComplex
  set V : Set ℂ := {z | 0 < z.im ∧
    ofComplex z ∈ e.target ∩ e.symm ⁻¹' ((fun p : O => ψ p) ⁻¹' c.source)}
  have hV : V ∈ 𝓝 ζ := ((isOpen_lt continuous_const Complex.continuous_im).inter
    ((e.symm.isOpen_inter_preimage (c.open_source.preimage hψ.1)).preimage
      continuous_ofComplex)).mem_nhds ⟨hζ.1, h2, by
        show ψ (insideParam e ζ : O) ∈ c.source
        rwa [h1 ζ h2]⟩
  have hF : AnalyticAt ℂ F ζ := (hψ.2 e hea c hc).analyticAt hV
  have h3 (w : ℂ) (hw : w ∈ V) : ψ (insideParam c₀ w) = insideParam c (F w) := by
    rw [← h1 w hw.2.1]
    exact (insideParam_toComplex hw.2.2).symm
  refine ⟨F, hF, ⟨?_, ?_⟩, mem_of_superset hV h3⟩
  · rcases hF.eventually_constant_or_nhds_le_map_nhds with h | h
    · obtain ⟨w, ⟨hw, hwV⟩, hwζ⟩ := (((h.and hV).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := ζ) (s := {ζ}ᶜ))).exists
      refine absurd ?_ hwζ
      have h4 : insideParam c₀ w = insideParam c₀ ζ :=
        hi (h1 w hwV.2.1 ▸ (insideParam e w : O).2) hζO <| by
          rw [h3 w hwV, hw, h3 ζ (mem_of_mem_nhds hV)]
      rw [mem_singleton_iff, ← toComplex_insideParam hζ, ← h4, toComplex_insideParam
        ⟨hwV.1, c₀.subtypeRestr_target_subset hne hwV.2.1⟩]
    · have h4 : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 (F ζ) :=
        h (mem_map.2 (univ_mem' fun w => (c (ψ (insideParam e w : O))).2))
      have h5 := mem_interior_iff_mem_nhds.2 h4
      rwa [Complex.interior_setOfPred_le_im] at h5
  · rw [show ofComplex (F ζ) = c (ψ (insideParam e ζ : O)) from ofComplex_toComplex _, h1 ζ h2]
    exact c.map_source hζc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [BorderedRiemannSurface T]

/-- The composite of a holomorphic curve with a holomorphic embedding of a part of a surface
satisfies the equation in charts. -/
theorem equation_edgePoint_comp (hψ : IsHolomorphic fun p : O => ψ p) (hi : InjOn ψ O) (hp : p ∈ O)
    {e : OpenPartialHomeomorph X E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {w : T → X}
    (hw : Continuous w)
    {J : T → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ p x, (J p x).comp (J p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c = chartAt (EuclideanHalfSpace 2) p)
    {z : ℝ × ℝ} (hz : z ∈ edgeDomain c) (hz0 : 0 < z.1) (hzO : edgePoint c z ∈ O)
    (hwz : IsHolomorphicAt w J (ψ (edgePoint c z))) (hze : w (ψ (edgePoint c z)) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun z => e (w (ψ (edgePoint c z)))) z ∧
      fderiv ℝ (fun z => e (w (ψ (edgePoint c z)))) z (1, 0) +
        chartCoeff e (fun z => J (ψ (edgePoint c z))) (z, e (w (ψ (edgePoint c z))))
          (fderiv ℝ (fun z => e (w (ψ (edgePoint c z)))) z (0, 1)) = 0 := by
  subst hc
  set c := chartAt (EuclideanHalfSpace 2) p
  set c' := chartAt (EuclideanHalfSpace 2) (ψ (edgePoint c z))
  have h0 (z : ℝ × ℝ) : insideParam c (edgeNumber z) = edgePoint c z := by
    rw [edgeNumber_apply]
    rfl
  obtain ⟨F, hF, hFc, hev⟩ := exists_insideParam_comp hψ hi hp (ζ := edgeNumber z)
    (edgeNumber_apply z ▸ ⟨hz0, hz.2⟩) (h0 z ▸ hzO) (chart_mem_atlas _ (ψ (edgePoint c z)))
    (h0 z ▸ mem_chart_source _ _)
  have h1 : ψ (edgePoint c z) = edgePoint c' ((F (edgeNumber z)).im, -(F (edgeNumber z)).re) := by
    rw [edgePoint_im_neg_re, ← hev.self_of_nhds, h0]
  have h2 : (fun z => e (w (ψ (edgePoint c z)))) =ᶠ[𝓝 z]
      fun z => e (w (edgePoint c' ((F (edgeNumber z)).im, -(F (edgeNumber z)).re))) := by
    filter_upwards [(edgeNumber.continuous.tendsto z).eventually hev] with y hy
    rw [edgePoint_im_neg_re, ← hy, h0]
  have h3 := (isHolomorphicAt_edgePoint_iff (z := ((F (edgeNumber z)).im, -(F (edgeNumber z)).re))
    (chart_mem_atlas _ _) he hw hJ ⟨hFc.1.le, by simpa using hFc.2⟩ hFc.1 (h1 ▸ hze)).1 (h1 ▸ hwz)
  have h4 := equation_comp (chartCoeff_sq he (e.map_source (h1 ▸ hze)) fun v =>
    DFunLike.congr_fun (hJ _ _) v) hF h3.1 h3.2
  have h5 (q q' : T) (hq : q = q') (y : ℝ × ℝ) : chartCoeff e (fun _ => J q) (z, e (w q)) =
      chartCoeff e (fun _ => J q') (y, e (w q')) := by
    subst hq
    rfl
  rw [h2.fderiv_eq]
  refine ⟨h4.1.congr_of_eventuallyEq h2, Eq.trans ?_ h4.2⟩
  exact congrArg (fun A : E →L[ℝ] E => _ + A _) (h5 _ _ h1 _)

end Charts

variable {α : Type*} {l : Filter α}

/-- Off `P` bare maps that tend to `v` are, after holomorphic embeddings, near to `v`. -/
theorem eventually_isHolomorphic_and_dist_lt {X : Type} [TopologicalSpace X] {L : Set X}
    {v : BareMap L} {P : Finset v.carrier} {u : α → BareMap L} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) {K : Set v.carrier} (hK : IsClosed K) (hKP : ∀ p ∈ K, p ∉ P) {N : Set X}
    (hN : IsOpen N) {E : Type*} [PseudoMetricSpace E] {f : X → E} (hf : ContinuousOn f N)
    (hv : MapsTo v.toFun K N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, (∃ O : Opens v.carrier, K ⊆ O ∧ InjOn (ψ k) O ∧ IsHolomorphic fun p : O => ψ k p) ∧
      ∀ p ∈ K, (u k).toFun (ψ k p) ∈ N ∧ dist (f (v.toFun p)) (f ((u k).toFun (ψ k p))) < ε := by
  set R : Set (v.carrier × X) := Prod.map v.toFun id ⁻¹' (N ×ˢ N ∩
    (fun q => dist (f q.1) (f q.2)) ⁻¹' Iio ε)
  have h1 : IsOpen R := ((continuous_dist.comp_continuousOn (hf.prodMap hf)).isOpen_inter_preimage
    (hN.prod hN) isOpen_Iio).preimage (v.continuous_toFun.prodMap continuous_id)
  have h2 : {q : Σ w : BareMap L, v.carrier → w.carrier |
      BareMap.IsExactOff Kᶜ (Prod.fst ⁻¹' Kᶜ ∪ R) q.2} ∈ v.exactApproach P := by
    refine mem_iInf_of_mem Kᶜ (mem_iInf_of_mem ⟨hK.isOpen_compl, fun p hp hpK => hKP p hpK hp⟩
      (mem_iInf_of_mem _ (mem_iInf_of_mem ⟨(hK.isOpen_compl.preimage continuous_fst).union h1,
        fun p => ?_⟩ (mem_principal_self _))))
    by_cases hp : p ∈ K
    · exact Or.inr ⟨⟨hv hp, hv hp⟩, by simpa using hε⟩
    · exact Or.inl hp
  filter_upwards [h.eventually h2] with k hk
  obtain ⟨⟨O, hO, hψ, hh⟩, h3, -⟩ := hk
  rw [compl_compl] at hO
  refine ⟨⟨O, hO, fun p hp q hq hpq => ?_, hh⟩, fun p hp => ?_⟩
  · exact congrArg Subtype.val (hψ.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq)
  · have h4 := (h3 p (not_not_intro hp)).resolve_left (not_not_intro hp)
    exact ⟨h4.1.2, h4.2⟩

/-- **Limits are holomorphic inside.** Bare maps that are holomorphic for structures which tend to
`J₀`, and tend to `v` off `P`, have a limit `v` that is holomorphic at interior points off `P`. -/
theorem isHolomorphicAt_of_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {L : Set X} [l.NeBot] {u : α → BareMap L}
    {J' : ∀ k, (u k).carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ' : ∀ k p x, (J' k p x).comp (J' k p x) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hu : ∀ k, (u k).IsHolomorphic (J' k)) {v : BareMap L} {P : Finset v.carrier}
    {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P))
    {J₀ : v.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ₀ : ∀ p x, (J₀ p x).comp (J₀ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hJ₀' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : v.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J₀ q.1 q.2))
    (hc : ∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O, let x := (u k).toFun (ψ k p)
      IsWithin σ J δ x (J' k (ψ k p) x) (J₀ p x))
    {p : v.carrier} (hp : p ∈ (𝓡∂ 2).interior v.carrier) (hpP : p ∉ P) :
    IsHolomorphicAt v.toFun J₀ p := by
  set c := chartAt (EuclideanHalfSpace 2) p with hcp
  have hca : c ∈ atlas (EuclideanHalfSpace 2) v.carrier := chart_mem_atlas _ p
  set e := chartAt E (v.toFun p)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas _
  have hpe : v.toFun p ∈ e.source := mem_chart_source _ _
  obtain ⟨C, hC⟩ := exists_norm_chartCoeff_sub_le hJ ht he hpe
  obtain ⟨N, hN, hNo, hpN⟩ := mem_nhds_iff.1 (inter_mem hC (e.open_source.mem_nhds hpe))
  -- a disc round the point
  obtain ⟨z₀, hz₀c, hz₀⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) p)
  have hz₀0 : 0 < z₀.1 := (edgePoint_mem_interior_iff hca hz₀c).1 (hz₀ ▸ hp)
  set D : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ ofComplex ⟨-z.2, z.1⟩ ∈ c.target}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_fst).inter
    (c.open_target.preimage continuous_edge)
  have hDc : ContinuousOn (edgePoint c) D := fun z hz =>
    (continuousAt_edgePoint ⟨hz.1.le, hz.2⟩).continuousWithinAt
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 ((hDc.isOpen_inter_preimage hD
    (P.finite_toSet.isClosed.isOpen_compl.inter (hNo.preimage v.continuous_toFun))).mem_nhds
      ⟨⟨hz₀0, hz₀c.2⟩, by rw [mem_preimage, hz₀]; exact ⟨hpP, hpN⟩⟩)
  set K := edgePoint c '' closedBall z₀ r
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (hDc.mono (hrD.trans inter_subset_left))).isClosed
  have hKP : ∀ p ∈ K, p ∉ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrD hz).2.1
  have hKN : MapsTo v.toFun K N := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrD hz).2.2
  have hb : ∀ z ∈ ball z₀ r, z ∈ D ∧ edgePoint c z ∈ K := fun z hz =>
    ⟨(hrD (ball_subset_closedBall hz)).1, z, ball_subset_closedBall hz, rfl⟩
  -- a sequence of near curves
  have h1 (n : ℕ) := ((eventually_isHolomorphic_and_dist_lt h hK hKP hNo (f := e)
    (e.continuousOn.mono fun x hx => (hN hx).2) hKN (ε := 1 / (n + 1 : ℝ)) (by positivity)).and
      (hc Kᶜ hK.isOpen_compl (fun p hp hpK => hKP p hpK hp) (1 / (n + 1)) (by positivity))).exists
  choose k hk hkc using h1
  choose O hKO hi hh using fun n => (hk n).1
  have h2 (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ ball z₀ r) := equation_edgePoint_comp (hh n) (hi n)
    (hKO n ⟨z₀, mem_closedBall_self hr.le, hz₀⟩) he (u (k n)).continuous_toFun (hJ' (k n)) hcp
    ⟨(hb z hz).1.1.le, (hb z hz).1.2⟩ (hb z hz).1.1 (hKO n (hb z hz).2)
    ⟨(hu (k n)).1 _, (hu (k n)).2 _⟩ (hN ((hk n).2 _ (hb z hz).2).1).2
  have h3 : ∀ z ∈ ball z₀ r, (z, e (v.toFun (edgePoint c z))) ∈ D ×ˢ e.target := fun z hz =>
    ⟨(hb z hz).1, e.map_source (hN (hKN (hb z hz).2)).2⟩
  have h4 : TendstoLocallyUniformlyOn (fun n z => e ((u (k n)).toFun (ψ (k n) (edgePoint c z))))
      (fun z => e (v.toFun (edgePoint c z))) atTop (ball z₀ r) := by
    refine (tendstoUniformlyOn_iff.2 fun ε hε => ?_).tendstoLocallyUniformlyOn
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn z
      hz
    exact ((hk n).2 _ (hb z hz).2).2.trans hn
  -- regularity of the limit
  have h5 : ContDiffOn ℝ ∞ (chartCoeff e fun z => J₀ (edgePoint c z)) (D ×ˢ e.target) :=
    (contDiffOn_chartCoeff hca he hJ₀').mono fun y hy => ⟨⟨hy.1.1.le, hy.1.2⟩, hy.2⟩
  have h6 : ContinuousOn (fun z => e (v.toFun (edgePoint c z))) (ball z₀ r) :=
    e.continuousOn.comp (v.continuous_toFun.comp_continuousOn (hDc.mono fun z hz => (hb z hz).1))
      fun z hz => (hN (hKN (hb z hz).2)).2
  have h7 : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have h8 := FurtherProofs.BorderedCells.contDiffOn_of_tendsto isOpen_ball
    (hD.prod e.open_target) h5
    (fun y hy => chartCoeff_sq he hy.2 fun v => DFunLike.congr_fun (hJ₀ _ _) v)
    (fun n z hz => ((h2 n z hz).1.of_le (by simp)).contDiffWithinAt) (fun n z hz => (h2 n z hz).2)
    h3 h4 (tendstoLocallyUniformlyOn_coeff (hD.prod e.open_target) h5.continuousOn h6 h3 h4 h7
      fun n z hz => (hN ((hk n).2 _ (hb z hz).2).1).1 _ (by positivity) _ _ _
        (hkc n _ (not_not_intro (hb z hz).2)))
  rw [← hz₀]
  exact (isHolomorphicAt_edgePoint_iff hca he v.continuous_toFun hJ₀ hz₀c hz₀0 (hz₀ ▸ hpe)).2
    ⟨h8.1.contDiffAt (ball_mem_nhds _ hr), h8.2 _ (mem_ball_self hr)⟩

end BareCurves
