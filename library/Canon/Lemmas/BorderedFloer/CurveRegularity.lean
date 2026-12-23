/-
Smoothness of the curves of a bordered diagram up to the boundary.
-/
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening

/-!
# Regularity of curves at the boundary

A curve of a bordered diagram is only asked to be continuous up to the boundary.  At a boundary
point that is no puncture the height extends holomorphically by reflection, so in a coordinate
`x + t + i s` the surface projection solves `∂u/∂s - J_{a(s,t)} ∂u/∂t = 0` with `a` smooth and
goes to one smooth α-curve or β-circle on the edge.  In coordinates straightening that curve the
regularity theory at an edge applies: both projections are smooth up to the boundary.

## Main results

* `BorderedFloer.CurveRegularity.exists_lineCoords`: coordinates straightening a curve.
* `BorderedFloer.CurveRegularity.contMDiffWithinAt_halfPlane`: regularity in a half plane.
* `BorderedFloer.CurveRegularity.contMDiffAt_surfaceProjection`,
  `BorderedFloer.CurveRegularity.contMDiffAt_stripProjection`: regularity of a curve.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer EuclideanHalfSpace DiscBranchedCover

noncomputable section

namespace BorderedFloer.CurveRegularity

open FloerAnalysis FloerAnalysis.TorusChart HeegaardFloer.PathCoefficients

/-- Coordinates near a point of an embedded curve with non-zero velocity, in which a set that
agrees with the curve near the point is the real axis. -/
theorem exists_lineCoords {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {c : Circle → S} (hc : Topology.IsEmbedding c) {s : Circle}
    (hs : ∀ᶠ t in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c t) (hv : velocity c s ≠ 0) {T : Set S}
    (hT : ∀ᶠ a in 𝓝 (c s), a ∈ T ↔ a ∈ range c) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ G.source ∧ G 0 = chartAt ℂ (c s) (c s) ∧
      G.target ⊆ (chartAt ℂ (c s)).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      ∀ z ∈ G.source, (chartAt ℂ (c s)).symm (G z) ∈ T ↔ z.im = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex S
  set φ := chartAt ℂ (c s) with hφ
  set γ := fun θ : ℝ => φ (c (s * Circle.exp θ)) with hγ
  have hrot : Continuous fun θ : ℝ => s * Circle.exp θ := by fun_prop
  have h0 : s * Circle.exp 0 = s := by simp
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1
    (((hrot.tendsto' 0 s h0).eventually hs).and
      (((hc.continuous.comp hrot).tendsto' 0 (c s) (by simp)).eventually
        (eventually_mem_set.2 (φ.open_source.mem_nhds (mem_chart_source ℂ _)))))
  have hγd : ContDiffOn ℝ ∞ γ W := fun θ hθ => by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (c s))
      (hW θ hθ).2).comp θ ((hW θ hθ).1.comp θ
        ((contMDiff_const.mul contMDiff_circleExp) θ))
  set δ : ℝ → ℂ := fun b => γ 0 + b • (Complex.I * deriv γ 0) with hδd
  have hδ' : deriv δ 0 = Complex.I * deriv γ 0 := by
    refine HasDerivAt.deriv ?_
    simpa [hδd] using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I * deriv γ 0)).const_add (γ 0)
  obtain ⟨G, hG0, hG, hline, hGs, hGs'⟩ :=
    exists_curvesStraightening (δ := δ) hWo hW0 hγd
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (by simp [hδd])
      (by
        have hv' : deriv γ 0 ≠ 0 := hv
        rw [hδ', ← mul_assoc, mul_comm _ Complex.I, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
        simpa using hv')
  have hG' : G 0 = φ (c s) := by simpa [hγ] using hG
  have : T2Space S := RiemannSurface.toT2Space
  have h1 := eventually_mem_range_iff hc.continuous hc.injective s hG0 hG' (u := 1) (by simp)
    (hline.mono fun a ha => by simpa [hγ] using ha.1)
  have hGt : G 0 ∈ φ.target := hG' ▸ φ.map_source (mem_chart_source ℂ _)
  have hTev : ∀ᶠ z in 𝓝 (0 : ℂ), φ.symm (G z) ∈ T ↔ φ.symm (G z) ∈ range c := by
    refine Tendsto.eventually ?_ hT
    have h2 : Tendsto (φ.symm ∘ G) (𝓝 0) (𝓝 (φ.symm (G 0))) :=
      (φ.symm.continuousAt hGt).tendsto.comp (G.continuousAt hG0).tendsto
    rwa [hG', φ.left_inv (mem_chart_source ℂ _)] at h2
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 (h1.and (hTev.and
    ((G.continuousAt hG0).eventually (eventually_mem_set.2 (φ.open_target.mem_nhds hGt)))))
  refine ⟨G.restrOpen O hOo, ⟨hG0, hO0⟩, hG', fun b hb => ?_, hGs.mono fun z hz => hz.1,
    hGs'.mono fun z hz => hz.1, fun z hz => ?_⟩
  · have := (hO _ ((G.restrOpen O hOo).map_target hb).2).2.2
    rwa [show G ((G.restrOpen O hOo).symm b) = b from (G.restrOpen O hOo).right_inv hb] at this
  · refine ((hO z hz.2).2.1.trans (hO z hz.2).1).trans
      ⟨fun ⟨a, ha⟩ => by simp [ha], fun h => ⟨z.re, ?_⟩⟩
    apply Complex.ext <;> simp [h]

section HalfPlane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The coefficients of the negative of a member of a path. -/
theorem coefficients_neg_apply
    (J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a)
    (x₀ : S) (s b : ℝ) (y : ℂ) :
    coefficients (fun _ a => -J s a) x₀ (b, y) = -coefficients J x₀ (s, y) := by
  ext v
  simp only [coefficients]
  exact ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀)
    ((extChartAt 𝓘(ℝ, ℂ) x₀).symm y)) _

/-- A straightened curve is totally real, uniformly, for the negatives of the members of a
positive path. -/
theorem exists_isStraightening (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (w : ℂ), w ≠ 0 →
      let w' : ℂ := J t a w
      0 < (conj w * w').im)
    {x₀ : S} {T : Set S} {G : OpenPartialHomeomorph ℂ ℂ} (h0 : (0 : ℂ) ∈ G.source)
    (hG0 : G 0 = chartAt ℂ x₀ x₀) (hGt : G.target ⊆ (chartAt ℂ x₀).target)
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)
    (hT : ∀ z ∈ G.source, (chartAt ℂ x₀).symm (G z) ∈ T ↔ z.im = 0) :
    ∃ G' : OpenPartialHomeomorph ℂ ℂ,
      IsStraightening (fun s a => -J s a) x₀ T Complex.imCLM G' := by
  have hφ : ⇑(extChartAt 𝓘(ℝ, ℂ) x₀) = ⇑(chartAt ℂ x₀) := by simp
  have hGt' : G.target ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).target := by simpa using hGt
  set D := fderiv ℝ G 0 with hD
  set w : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
      ((ContinuousLinearMap.mul ℝ ℂ).comp
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp D))).flip.comp D |>.flip with hw
  have hwv : ∀ a b : ℂ, w a b = (conj (D a) * D b).im := fun a b => rfl
  have hline : ∀ a b : ℂ, Complex.imCLM a = 0 → Complex.imCLM b = 0 → w a b = 0 := by
    intro a b ha hb
    have ha' : a = a.re • (1 : ℂ) := Complex.ext (by simp) (by simpa using ha)
    have hb' : b = b.re • (1 : ℂ) := Complex.ext (by simp) (by simpa using hb)
    have hDa : D a = a.re • D 1 := (congrArg D ha').trans (map_smul D _ _)
    have hDb : D b = b.re • D 1 := (congrArg D hb').trans (map_smul D _ _)
    rw [hwv, hDa, hDb]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a : ℂ, a ≠ 0 →
      0 < w a (changeCoords (coefficients J x₀) G (s, 0) a) := by
    intro s hs a ha
    rw [hwv]
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [hD, fderiv_apply_fderiv_symm hG hG' h0]
    have hne : fderiv ℝ G 0 a ≠ 0 := fun h => ha (by
      rw [← fderiv_symm_apply_fderiv hG hG' h0 a, h, map_zero])
    have hco : coefficients J x₀ (s, G 0) = J s x₀ := by
      rw [hG0, ← hφ]
      exact coefficients_self J s x₀
    rw [hco]
    exact hpos s hs x₀ _ hne
  obtain ⟨κ, -, c, hc⟩ := eventually_taming_and_injective hJ h0 hGt' hG hG' w hline hp
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 hc
  refine ⟨G.restrOpen O hOo, ⟨⟨h0, hO0⟩, by rw [hφ]; exact hG0, fun b hb => hGt' hb.1,
    hG.mono fun z hz => hz.1, hG'.mono fun z hz => hz.1, fun z hz => ?_, c,
    fun s hs z hz a => ?_⟩⟩
  · simpa using hT z hz.1
  · refine ((hO z hz.2 s hs a).2).trans (le_of_eq ?_)
    congr 2
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [show coefficients (fun s a => -J s a) x₀ (s, (G.restrOpen O hOo) z) =
      -coefficients J x₀ (s, G z) from coefficients_neg_apply J x₀ s s (G z)]
    simp

/-- **Regularity in a half plane.**  A continuous map of a half disc into a surface that is smooth
inside, solves the equation of a positive path at a parameter smooth up to the edge and goes on
the edge to a straightened curve is smooth up to the edge at the centre. -/
theorem contMDiffWithinAt_halfPlane (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) {U : ℂ → S} {W : ℂ → ℂ}
    {x r : ℝ} (hr : 0 < r) {T : Set S} {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : IsStraightening (fun s a => -J s a) (U x) T Complex.imCLM G)
    (hUc : ContinuousOn U (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hUs : ∀ z ∈ Metric.ball (x : ℂ) r, 0 < z.im → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z)
    (hW : ContDiffOn ℝ ∞ W (Metric.ball (x : ℂ) r))
    (hWI : ∀ z ∈ Metric.ball (x : ℂ) r, 0 ≤ z.im → (W z).re ∈ Icc (0 : ℝ) 1)
    (hedge : ∀ z ∈ Metric.ball (x : ℂ) r, z.im = 0 → U z ∈ T)
    (heq : ∀ z ∈ Metric.ball (x : ℂ) r, 0 < z.im → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
      J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U {z | 0 ≤ z.im} (x : ℂ) := by
  set L : ℝ × ℝ →L[ℝ] ℂ := ((1 : ℝ →L[ℝ] ℝ).smulRight Complex.I).coprod Complex.ofRealCLM with hL
  set φ : ℝ × ℝ → ℂ := fun p => x + L p with hφ
  have hLp : ∀ p : ℝ × ℝ, L p = p.1 * Complex.I + p.2 := fun p => by
    simp [hL, Complex.real_smul]
  have hφi : ∀ p, (φ p).im = p.1 := fun p => by simp [hφ, hLp]
  have hφ0 : φ (0, 0) = x := by simp [hφ, hLp]
  have hφd : ∀ p, HasFDerivAt φ L p := fun p => L.hasFDerivAt.const_add _
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.add L.contDiff
  set D : Set (ℝ × ℝ) := φ ⁻¹' Metric.ball (x : ℂ) r with hD
  have hDo : IsOpen D := Metric.isOpen_ball.preimage hφs.continuous
  have hD0 : ((0 : ℝ), (0 : ℝ)) ∈ D := by simp [hD, hφ0, hr]
  set K : ℝ × ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a :=
    fun p a => -J (W (φ p)).re a with hK
  have hI : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, (W (φ p)).re ∈ Icc (0 : ℝ) 1 := fun p hp =>
    hWI _ hp.2 (by rw [hφi]; exact hp.1.1.1)
  have hmd : ∀ p ∈ D, p.1 ∈ Ioo (0 : ℝ) 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (U ∘ φ) p :=
    fun p hp hpI => (hUs _ hp (by rw [hφi]; exact hpI.1)).comp p hφs.contMDiff.contMDiffAt
  have hmain := MapChart.contMDiffWithinAt_edge (f := U ∘ φ) (x₀ := U x) (c := 0) (ε := 1)
    (t₀ := 0) hG (K := K) (Or.inl ⟨rfl, rfl⟩) (s₀ := (W x).re)
    (hWI _ (Metric.mem_ball_self hr) (by simp))
    (by funext a; simp only [hK, hφ0]) (hDo.mem_nhds hD0)
    (fun p hp a v => by
      show -J _ a (-J _ a v) = -v
      rw [map_neg, neg_neg]
      exact hJ.1 _ (hI p hp) a v)
    (by
      have hWφ : ContDiffOn ℝ ∞ (fun p => (W (φ p)).re) D :=
        Complex.reCLM.contDiff.comp_contDiffOn (hW.comp hφs.contDiffOn fun p hp => hp)
      refine ((contDiffOn_coefficients hJ.2 (U x)).comp
        (((hWφ.mono inter_subset_right).comp contDiffOn_fst fun a ha => ha.1).prodMk
          contDiffOn_snd) fun a ha => ⟨hI _ ha.1, ha.2⟩).neg.congr fun a ha => ?_
      exact coefficients_neg_apply J (U x) (W (φ a.1)).re 0 a.2)
    (hUc.comp hφs.continuous.continuousOn fun p hp =>
      ⟨hp.2, show 0 ≤ (φ p).im by rw [hφi]; exact hp.1.1.1⟩)
    hmd (fun t ht => hedge _ ht (hφi _))
    (fun p hp hpI => by
      have hp' : 0 < (φ p).im := by rw [hφi]; exact hpI.1
      have hd : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (U ∘ φ) p v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (φ p) (L v) := fun v => by
        rw [mfderiv_comp p ((hUs _ hp hp').mdifferentiableAt (by simp))
          (hφd p).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hφd p).fderiv]
        rfl
      have h1 : L (1, 0) = Complex.I := by simp [hLp]
      have h2 : L (0, 1) = 1 := by simp [hLp]
      have h3 := (hd (1, 0)).trans ((congrArg _ h1).trans (heq _ hp hp'))
      have h4 := (hd (0, 1)).trans (congrArg _ h2)
      let f : ℂ →L[ℝ] ℂ := K p ((U ∘ φ) p)
      refine (congrArg₂ (fun a b : ℂ => a + f b) h3 h4).trans ?_
      exact add_neg_cancel _)
    (by
      show U (φ (0, 0)) ∈ _
      rw [hφ0]
      exact MapChart.mem_coordsSource_self hG.mem hG.apply_zero)
  set ψ : ℂ → ℝ × ℝ := fun z => (z.im, z.re - x) with hψ
  have hψφ : ∀ z, φ (ψ z) = z := fun z => by
    apply Complex.ext <;> simp [hφ, hψ, hLp]
  have hψs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ :=
    (Complex.imCLM.contDiff.prodMk (Complex.reCLM.contDiff.sub contDiff_const)).contMDiff
  have h1 : {z : ℂ | z.im < 1} ∈ 𝓝 (x : ℂ) :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simp)
  rw [← contMDiffWithinAt_inter h1]
  have hψx : ψ (x : ℂ) = (0, 0) := by simp [hψ]
  rw [← hψx] at hmain
  refine ((hmain.comp _ hψs.contMDiffAt.contMDiffWithinAt
    fun z hz => ⟨⟨hz.1, hz.2.le⟩, trivial⟩).congr (fun z _ => ?_) ?_) <;>
    simp [hψφ]

end HalfPlane

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- Coordinates straightening the lower set at one of its points other than the puncture. -/
theorem exists_alphaCoords {p : H.Surface} (hp : p ∈ H.alphaSet) (hne : p ≠ H.puncture) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ G.source ∧ G 0 = chartAt ℂ p p ∧
      G.target ⊆ (chartAt ℂ p).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      ∀ z ∈ G.source, (chartAt ℂ p).symm (G z) ∈ H.alphaSet ↔ z.im = 0 := by
  obtain ⟨i, s, rfl⟩ := DomainFiniteness.exists_alphaCurve H hp hne
  obtain ⟨hemb, hsm⟩ := DomainFiniteness.alphaCurve_spec H i
  refine exists_lineCoords hemb ?_ (hsm s hne).2 ?_
  · filter_upwards [hemb.continuous.continuousAt.eventually_ne hne] with t ht using (hsm t ht).1
  · filter_upwards [DomainFiniteness.eventually_mem_range_alphaCurve H hne (mem_range_self s)]
      with a ha
    refine ⟨ha, fun h => ?_⟩
    rcases i with i | i
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩))
    · exact Or.inr (mem_iUnion.2 ⟨i, h⟩)

/-- Coordinates straightening the upper set at one of its points. -/
theorem exists_betaCoords {p : H.Surface} (hp : p ∈ H.betaSet) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ G.source ∧ G 0 = chartAt ℂ p p ∧
      G.target ⊆ (chartAt ℂ p).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      ∀ z ∈ G.source, (chartAt ℂ p).symm (G z) ∈ H.betaSet ↔ z.im = 0 := by
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
  have hc := (H.circle_spec.1 j).1
  refine exists_lineCoords hc.isEmbedding (Eventually.of_forall fun t => hc.contMDiff t)
    (DomainFiniteness.velocity_ne_zero hc s) ?_
  filter_upwards [DomainFiniteness.eventually_mem_range_beta H (p := H.beta j s)
    (mem_range_self s)] with a ha
  exact ⟨ha, fun h => mem_iUnion.2 ⟨j, h⟩⟩

/-- The coordinate of a chart is smooth at the points of its domain. -/
theorem contMDiffAt_coord {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (coord e) q := by
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ((𝓡∂ 2) ∘ e) q :=
    ((𝓡∂ 2).contMDiff (n := ∞)).contMDiffAt.comp q
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hq)
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      fun a : EuclideanSpace ℝ (Fin 2) => (a 1 : ℂ) + (a 0 : ℂ) * Complex.I :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))).contDiff.add
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))).contDiff.mul
        contDiff_const)).contMDiff
  refine (h2.contMDiffAt.comp q h1).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  apply Complex.ext <;> simp [coord, toComplex]

/-- A map that is smooth up to the real axis in a coordinate is smooth. -/
theorem contMDiffAt_of_param {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : X → S}
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source)
    (h : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ param e) {z | 0 ≤ z.im} (coord e q)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f q := by
  refine ((h.comp q (contMDiffAt_coord he hq).contMDiffWithinAt
    (s := univ) fun r _ => coord_im_nonneg e r).contMDiffAt univ_mem).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hq] with r hr
  simp [param_coord e hr]

/-- A map to the strip is smooth up to the boundary, away from the punctures at the ends. -/
theorem contMDiffAt_stripMap (hv : StripCover.IsStripMap v Pm Pp) {q : X} (hq : q ∉ Pm ∪ Pp) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v q := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  refine contMDiffAt_of_param he hqe ?_
  by_cases hb : q ∈ (𝓡∂ 2).boundary X
  · obtain ⟨r, hr, W, -, -, hW, hWv, -⟩ := hv.exists_boundary_extension he hqe hb hq
    have hWs : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ W {z | 0 ≤ z.im} (coord e q) :=
      (((hW.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffAt
        (n := ∞)).restrict_scalars ℝ).contMDiffAt.contMDiffWithinAt
    refine hWs.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr), self_mem_nhdsWithin]
        with z hz hi
      exact (hWv z hz hi).2.2.symm
    · exact (hWv _ (Metric.mem_ball_self hr) (coord_im_nonneg e q)).2.2.symm
  · have hs : coord e q ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
      ⟨lt_of_le_of_ne (coord_im_nonneg e q) fun h0 => hb ((coord_im_eq_zero_iff he hqe).1 h0.symm),
        (coord_mem_half e hqe).2⟩
    have ho : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
    exact ((((hv.holomorphic e he).analyticAt (ho.mem_nhds hs)).contDiffAt
      (n := ∞)).restrict_scalars ℝ).contMDiffAt.contMDiffWithinAt

/-- A map to the surface that solves the equation along a map to the strip and takes the two
boundary conditions is smooth up to the boundary, away from the punctures. -/
theorem contMDiffAt_surfaceMap
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hv : StripCover.IsStripMap v Pm Pp) (hE : (Pm ∪ Pp ∪ E).Finite) (hu : Continuous u)
    (hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      let s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target}
      let U := u ∘ e.symm ∘ ofComplex
      let W := v ∘ e.symm ∘ ofComplex
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)))
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : ∀ q, u q = H.puncture → q ∈ E) {q : X} (hq : q ∉ Pm ∪ Pp ∪ E) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u q := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex H.Surface
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  refine contMDiffAt_of_param he hqe ?_
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  by_cases hb : q ∈ (𝓡∂ 2).boundary X
  swap
  · have hs : coord e q ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
      ⟨lt_of_le_of_ne (coord_im_nonneg e q) fun h0 => hb ((coord_im_eq_zero_iff he hqe).1 h0.symm),
        (coord_mem_half e hqe).2⟩
    exact ((hhol e he).1.contMDiffAt (ho.mem_nhds hs)).contMDiffWithinAt
  obtain ⟨r₁, hr₁, W, -, -, hW, hWv, -⟩ :=
    hv.exists_boundary_extension he hqe hb fun h' => hq (Or.inl h')
  have hN : {p : X | p ∉ Pm ∪ Pp ∪ E ∧ |(v p).re - (v q).re| < 1} ∈ 𝓝 q := by
    refine inter_mem (hE.isClosed.isOpen_compl.mem_nhds hq) ?_
    have hcv : ContinuousAt v q := hv.continuousOn.continuousAt
      ((hE.subset subset_union_left).isClosed.isOpen_compl.mem_nhds
        fun h' => hq (Or.inl h'))
    exact ((Complex.continuous_re.continuousAt.comp hcv).sub continuousAt_const).abs.eventually_lt
      continuousAt_const (by simp)
  obtain ⟨r₂, hr₂, hd⟩ := exists_half_disc e hqe hN
  have him : (coord e q).im = 0 := (coord_im_eq_zero_iff he hqe).2 hb
  have hx : ((coord e q).re : ℂ) = coord e q := Complex.ext rfl (by simp [him])
  rw [← hx]
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub₁ : ∀ z ∈ Metric.ball (((coord e q).re : ℂ)) r, z ∈ Metric.ball (coord e q) r₁ :=
    fun z hz => by rw [hx] at hz; exact Metric.ball_subset_ball (min_le_left _ _) hz
  have hsub₂ : ∀ z ∈ Metric.ball (((coord e q).re : ℂ)) r, z ∈ Metric.ball (coord e q) r₂ :=
    fun z hz => by rw [hx] at hz; exact Metric.ball_subset_ball (min_le_right _ _) hz
  have hU0 : (u ∘ param e) ((coord e q).re : ℂ) = u q := by
    rw [hx, Function.comp_apply, param_coord e hqe]
  have hedge : ∀ z ∈ Metric.ball (((coord e q).re : ℂ)) r, z.im = 0 →
      ((v q).re = 1 ∧ u (param e z) ∈ H.alphaSet) ∨
        ((v q).re = 0 ∧ u (param e z) ∈ H.betaSet) := by
    intro z hz hi
    obtain ⟨hzh, hzN, hzb⟩ := hd z (hsub₂ z hz) hi.ge
    have hbz : param e z ∈ (𝓡∂ 2).boundary X :=
      (coord_im_eq_zero_iff he (param_mem_source e hzh)).1 (by rw [coord_param e hzh]; exact hi)
    rcases hbd q ⟨hb, hq⟩ with hq1 | hq1 <;>
      rcases hbd _ ⟨hbz, hzN⟩ with hz1 | hz1
    · exact Or.inl ⟨hq1.1, hz1.2⟩
    · rw [hq1.1, hz1.1] at hzb; norm_num at hzb
    · rw [hq1.1, hz1.1] at hzb; norm_num at hzb
    · exact Or.inr ⟨hq1.1, hz1.2⟩
  have key : ∀ T : Set H.Surface,
      (∀ z ∈ Metric.ball (((coord e q).re : ℂ)) r, z.im = 0 → u (param e z) ∈ T) →
      (∃ G : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ G.source ∧
        G 0 = chartAt ℂ (u q) (u q) ∧ G.target ⊆ (chartAt ℂ (u q)).target ∧
        ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        ∀ z ∈ G.source, (chartAt ℂ (u q)).symm (G z) ∈ T ↔ z.im = 0) →
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ param e) {z | 0 ≤ z.im}
        ((coord e q).re : ℂ) := by
    rintro T hT ⟨G, h0, hG0, hGt, hGs, hGs', hGT⟩
    obtain ⟨G', hG'⟩ := exists_isStraightening hJ.1
      (fun t ht a w => (hJ.2 t ht).1 a w) h0 hG0 hGt hGs hGs' hGT
    rw [← hU0] at hG'
    refine contMDiffWithinAt_halfPlane hJ.1 (W := W) hr hG' ?_ ?_ ?_ ?_ hT ?_
    · exact fun z hz => (hu.continuousAt.comp ((continuousOn_param e).continuousAt
        ((isOpen_preimage_target e).mem_nhds (hd z (hsub₂ z hz.1) hz.2).1.2))).continuousWithinAt
    · exact fun z hz hi => (hhol e he).1.contMDiffAt
        (ho.mem_nhds ⟨hi, (hd z (hsub₂ z hz) hi.le).1.2⟩)
    · exact fun z hz =>
        (((hW.analyticAt (Metric.isOpen_ball.mem_nhds (hsub₁ z hz))).contDiffAt
          (n := ∞)).restrict_scalars ℝ).contDiffWithinAt
    · intro z hz hi
      rw [(hWv z (hsub₁ z hz) hi).2.2]
      exact hv.strip _ (hWv z (hsub₁ z hz) hi).2.1
    · intro z hz hi
      have := (hhol e he).2.2 z ⟨hi, (hd z (hsub₂ z hz) hi.le).1.2⟩
      rw [(hWv z (hsub₁ z hz) hi.le).2.2]
      exact this
  rcases hbd q ⟨hb, hq⟩ with hq1 | hq1
  · refine key _ (fun z hz hi => ?_) (exists_alphaCoords hq1.2 fun h' =>
      hq (Or.inr (hp q h')))
    rcases hedge z hz hi with hz1 | hz1
    · exact hz1.2
    · exact absurd (hz1.1.symm.trans hq1.1) zero_ne_one
  · refine key _ (fun z hz hi => ?_) (exists_betaCoords hq1.2)
    rcases hedge z hz hi with hz1 | hz1
    · exact absurd (hz1.1.symm.trans hq1.1) one_ne_zero
    · exact hz1.2

/-- **The projection to the strip is smooth up to the boundary**, away from the punctures at the
ends. -/
theorem contMDiffAt_stripProjection (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∉ Pm ∪ Pp) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v q :=
  contMDiffAt_stripMap (CurveProjection.isStripMap h) hq

/-- **The projection to the surface is smooth up to the boundary**, away from the punctures. -/
theorem contMDiffAt_surfaceProjection
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X} (hq : q ∉ Pm ∪ Pp ∪ E) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u q :=
  contMDiffAt_surfaceMap hJ (CurveProjection.isStripMap h) h.punctures.1 h.continuous.1
    (fun e he => ⟨(h.holomorphic e he).1, (h.holomorphic e he).2.1,
      fun z hz => ((h.holomorphic e he).2.2 z hz).1⟩)
    h.boundary (fun q => (h.eq_puncture_iff q).1) hq

end BorderedFloer.CurveRegularity
