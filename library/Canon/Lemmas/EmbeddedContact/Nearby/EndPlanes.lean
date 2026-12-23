/-
The tangent planes and the normal planes of a holomorphic curve at its ends.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TubePotential

/-!
# The planes of a curve at its ends

An end of a holomorphic curve converges to the cylinder over a closed orbit.  Its tangent planes and
its normal planes converge to those of the cylinder.

## Main results

* `EmbeddedContact.tendsto_normalDerivInChart`: the limit of the planes in a chart.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold3 Set
open Manifold (IsLocalAddition chartVectorField contDiffOn_chartVectorField)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- Limits of linear maps and of their arguments. -/
private theorem tendsto_apply {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Filter ι} {L : ι → V →L[ℝ] W} {L₀ : V →L[ℝ] W}
    {x : ι → V} {x₀ : V} (hL : Tendsto L F (𝓝 L₀)) (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun i => L i (x i)) F (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (L₀, x₀)).comp (hL.prodMk_nhds hx)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l k : v.Domain → ℤ}
  {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M} {x₀ : M}

/-- Tangent vectors in a chart and their complex multiples. -/
private theorem tendsto_planes (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) {ι : Type*}
    {F : Filter ι} {y : ι → Space} {d : ι → ℝ × Space} {a b : ι → ℂ} {x : M} {c : ℝ} {a₀ b₀ : ℂ}
    (hc : c ≠ 0) (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (hxψ : α x (fun _ => ψ x) = 0)
    (hy : Tendsto y F (𝓝 (extChartAt (𝓡 3) x₀ x))) (hd : Tendsto d F (𝓝 (c, 0)))
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀)) :
    Tendsto (fun i => ((chartLine α J x₀ (y i) (d i)).comp
        (a i • ContinuousLinearMap.id ℝ ℂ)).coprod
      ((chartLine α J x₀ (y i) (chartNormal α J x₀ (y i) (d i)
        (0, chartVectorField (E := Space) ψ x₀ (y i)))).comp (b i • ContinuousLinearMap.id ℝ ℂ))) F
      (𝓝 ((lineChange x x₀ x).comp
        (((complexLine α J x (c, 0)).comp (a₀ • ContinuousLinearMap.id ℝ ℂ)).coprod
        ((complexLine α J x (0, ψ x)).comp (b₀ • ContinuousLinearMap.id ℝ ℂ))))) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, extChartAt (𝓡 3) x₀ x = y₀ := ⟨_, rfl⟩
  rw [hy₀] at hy
  have hc₀ : lineChange x x₀ x (c, 0) = (c, 0) :=
    Prod.ext rfl (map_zero (tangentCoordChange (𝓡 3) x x₀ x))
  have hyT : (extChartAt (𝓡 3) x₀).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target x₀).mem_nhds (hy₀ ▸ (extChartAt (𝓡 3) x₀).map_source hx)
  have hline {d : ι → ℝ × Space} {d₀ : ℝ × Space} (hd : Tendsto d F (𝓝 d₀)) :
      Tendsto (fun i => chartLine α J x₀ (y i) (d i)) F (𝓝 (chartLine α J x₀ y₀ d₀)) :=
    Tendsto.comp (f := fun i => (y i, d i)) ((contDiffOn_chartLine (x₀ := x₀) hα
      hJ).continuousOn.continuousAt (x := (y₀, d₀)) (prod_mem_nhds hyT univ_mem))
        (hy.prodMk_nhds hd)
  have hfield : Tendsto (fun i => chartVectorField (E := Space) ψ x₀ (y i)) F
      (𝓝 (chartVectorField (E := Space) ψ x₀ y₀)) :=
    ((contDiffOn_chartVectorField hψ x₀).continuousOn.continuousAt hyT).tendsto.comp hy
  have h1 : chartNormal α J x₀ y₀ (c, 0) (0, chartVectorField (E := Space) ψ x₀ y₀) =
      lineChange x x₀ x (0, ψ x) := by
    have h2 : metricForm α J x (c, 0) (0, ψ x) = 0 := (metricForm_height _ _ _).trans (mul_zero _)
    have h3 : metricForm α J x (complexStructure α J x (c, 0)) (0, ψ x) = 0 := by
      rw [← neg_eq_zero, ← metricForm_complexStructure_right hα hJ, metricForm_height]
      exact mul_eq_zero_of_right _ (neg_eq_zero.2 ((contactCovector_apply x _).trans hxψ))
    rw [← hc₀, ← hy₀, ← lineChange_field hx]
    simp only [chartNormal, chartStructure_lineChange hx, chartMetric_lineChange hx]
    rw [h2, h3, zero_div, zero_smul, zero_smul, sub_zero, sub_zero]
  have h2 : Tendsto (fun i => chartNormal α J x₀ (y i) (d i)
      (0, chartVectorField (E := Space) ψ x₀ (y i))) F (𝓝 (lineChange x x₀ x (0, ψ x))) := by
    rw [← h1]
    exact Tendsto.comp (f := fun i => (y i, d i, (0, chartVectorField (E := Space) ψ x₀ (y i))))
      ((contDiffOn_chartNormal (x₀ := x₀) hα hJ).continuousOn.continuousAt
        (x := (y₀, (c, 0), (0, chartVectorField (E := Space) ψ x₀ y₀))) (prod_mem_nhds hyT
          (prod_mem_nhds (isOpen_compl_singleton.mem_nhds fun h => hc (congrArg Prod.fst h))
            univ_mem))) (hy.prodMk_nhds (hd.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hfield)))
  have h3 : Continuous fun q : ((ℂ →L[ℝ] ℝ × Space) × (ℂ →L[ℝ] ℝ × Space)) × ℂ × ℂ =>
      (q.1.1.comp (q.2.1 • ContinuousLinearMap.id ℝ ℂ)).coprod
        (q.1.2.comp (q.2.2 • ContinuousLinearMap.id ℝ ℂ)) := by
    have h4 (L L' : ℂ →L[ℝ] ℝ × Space) :
        L.coprod L' = L.comp (.fst ℝ ℂ ℂ) + L'.comp (.snd ℝ ℂ ℂ) := by
      ext <;> simp
    simp only [h4]
    fun_prop
  have h5 := (h3.tendsto _).comp (((hline hd).prodMk_nhds (hline h2)).prodMk_nhds
    (ha.prodMk_nhds hb))
  rw [← hc₀, ← hy₀, chartLine_lineChange hx, chartLine_lineChange hx,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_coprod] at h5
  exact h5

/-- **The curve and its normal planes at an end**, in a chart. -/
theorem tendsto_normalDerivInChart [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hψ : IsEndFrame α J v σ ψ)
    (hframe : IsLineFrame α J ψ v (normalPart α J v) σ k e) {p : v.Domain} (hp : p ∈ v.punctures)
    {γ : ℝ → M} {c θ t : ℝ} (hc : 0 < c) (hγ : IsReebTrajectory α γ) (hγc : Function.Periodic γ c)
    (hγψ : ∀ t, Manifold.extDeriv (𝓡 3) α (γ t) ![ψ (γ t), J (γ t) (ψ (γ t))] = 1)
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint p (σ p) (r, t))).2, γ (c * t + θ)) ∈ W)
    {x : M} (hx : γ (c * t + θ) = x) :
    let F := 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)
    Tendsto (fun z => (v.map z).2) F (𝓝 x) ∧ ∀ x₀, x ∈ (extChartAt (𝓡 3) x₀).source →
      Tendsto (fun z => normalDerivInChart α J E v e Y x₀ z 0) F
        (𝓝 (extChartAt (𝓡 3) x₀ x, (lineChange x x₀ x).comp
          (((complexLine α J x (c, 0)).comp
            (exp (2 * Real.pi * l p * t * I) • ContinuousLinearMap.id ℝ ℂ)).coprod
          ((complexLine α J x (0, ψ x)).comp
            (exp (2 * Real.pi * k p * t * I) • ContinuousLinearMap.id ℝ ℂ))))) := by
  intro F
  obtain ⟨-, hT2, -, hman, hvs, hvJ, -, -⟩ := id hv.isCurve
  obtain ⟨Ψ, K, hK, -⟩ := exists_isTube_frame hα hJ hψ.contMDiff hψ.contact_apply hc hγ hγc hγψ
  have hθ (t : ℝ) : c * (t + θ / c) = c * t + θ := by field_simp
  obtain ⟨U, R, hU⟩ := exists_isEndLift hα hn hJ hv.isCurve hc hγ (θ := θ / c) hK fun W hWd =>
    (hW W hWd).mono fun r hr t => hθ t ▸ hr t
  set ζ := endCoordinate v p (σ p)
  have ht : Tendsto (fun z => (ζ z).im) F (𝓝 t) := tendsto_comap.mono_left inf_le_right
  have hζ0 : Tendsto ζ (𝓝[≠] p) (comap (fun ζ : ℂ => (σ p : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p (σ p))
  have hζ : Tendsto ζ F (comap (fun ζ : ℂ => (σ p : ℤ) * ζ.re) atTop) := hζ0.mono_left inf_le_left
  set q₀ : ℝ × ℂ := (t + θ / c, 0)
  have hq₀ : Ψ q₀ = x := by rw [hK.map_zero, hθ, hx]
  have hq : Tendsto (fun z => (U (ζ z)).2) F (𝓝 q₀) := by
    obtain ⟨a₀, ha₀⟩ := hU.exists_tendsto
    have h1 : Tendsto (fun z => (U (ζ z)).2 - ((ζ z).im + θ / c, 0)) F (𝓝 0) :=
      (continuous_snd.tendsto' (0 : ℝ × ℝ × ℂ) 0 rfl).comp (ha₀.comp hζ)
    have h2 : Tendsto (fun z => (((ζ z).im + θ / c, 0) : ℝ × ℂ)) F (𝓝 q₀) :=
      (ht.add_const _).prodMk_nhds tendsto_const_nhds
    simpa using h1.add h2
  have hD : Tendsto (fun z => fderiv ℝ U (ζ z) 1) F (𝓝 (1, 0, 0)) := by
    have h1 : Tendsto (fun z => fderiv ℝ U (ζ z)) F (𝓝 cylinderMap) := hU.tendsto_fderiv.comp hζ
    simpa [cylinderMap] using tendsto_apply h1 (tendsto_const_nhds (x := (1 : ℂ)))
  obtain ⟨R₁, hco, -⟩ := exists_isCoordinate_end hv.isSurfaceField hp (eventually_true (𝓝[≠] p))
  have hnear : ∀ᶠ z in 𝓝[≠] p, z ∈ v.interior ∧ endMap v p (σ p) (ζ z) = z ∧
      v.map z = (c * (U (ζ z)).1, Ψ (U (ζ z)).2) ∧ e z = complexLine α J (v.map z).2
        (normalPart α J v z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z) ∧
          R < σ p * (ζ z).re ∧ R₁ < σ p * (ζ z).re := by
    filter_upwards [eventually_mem_interior p, self_mem_nhdsWithin, hframe.eventually_eq p hp,
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)),
      (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop R,
      (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop R₁] with z h1 h2 h3 h4 h5 h6
    have h7 := endMap_endCoordinate (σ p) h4 h2
    exact ⟨h1, h7, (congrArg v.map h7).symm.trans (hU.map_endMap h5), h3, h5, h6⟩
  refine ⟨?_, fun x₀ hx₀ => ?_⟩
  · refine (((hK.contMDiff.continuous.tendsto' q₀ x hq₀)).comp hq).congr' ?_
    filter_upwards [hnear.filter_mono inf_le_left] with z hz
    exact (congrArg Prod.snd hz.2.2.1).symm
  -- the curve in the chart
  set f : ℝ × ℂ → Space := fun q => extChartAt (𝓡 3) x₀ (Ψ q)
  have hS : IsOpen (Ψ ⁻¹' (extChartAt (𝓡 3) x₀).source) :=
    (isOpen_extChartAt_source x₀).preimage hK.contMDiff.continuous
  have hS₀ : Ψ ⁻¹' (extChartAt (𝓡 3) x₀).source ∈ 𝓝 q₀ :=
    hS.mem_nhds (by rwa [mem_preimage, hq₀])
  have hf := (contDiffOn_chart_comp (x₀ := x₀) hK.contMDiff).contDiffAt hS₀
  set y : v.Domain → Space := fun z => f (U (ζ z)).2
  have hy : Tendsto y F (𝓝 (extChartAt (𝓡 3) x₀ x)) := hq₀ ▸ hf.continuousAt.tendsto.comp hq
  set d : v.Domain → ℝ × Space := fun z =>
    (c * (fderiv ℝ U (ζ z) 1).1, fderiv ℝ f (U (ζ z)).2 (fderiv ℝ U (ζ z) 1).2)
  have hd : Tendsto d F (𝓝 (c, 0)) := by
    have h1 : Tendsto (fun z => fderiv ℝ f (U (ζ z)).2) F (𝓝 (fderiv ℝ f q₀)) :=
      (hf.fderiv_right (m := ∞) le_rfl).continuousAt.tendsto.comp hq
    have h2 := (hD.fst_nhds.const_mul c).prodMk_nhds (tendsto_apply h1 hD.snd_nhds)
    rwa [mul_one, Prod.mk_zero_zero, map_zero] at h2
  have hturn (n : ℤ) : Tendsto (endTurn v p (σ p) n) F (𝓝 (exp (2 * Real.pi * n * t * I))) := by
    have h1 : Continuous fun t : ℝ => exp (2 * Real.pi * n * t * I) := by fun_prop
    exact (h1.tendsto t).comp ht
  refine (hy.prodMk_nhds (tendsto_planes hα hJ hψ.contMDiff hc.ne' hx₀ (hψ.contact_apply x) hy hd
    (hturn (l p)) (hturn (k p)))).congr' ?_
  filter_upwards [hnear.filter_mono inf_le_left, hq.eventually hS₀]
    with z ⟨hz, hζz, hmap, hez, hR, hR₁⟩ hzS
  have hvz := hvJ z hz
  have hdz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z :=
    (hvs.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have hx' : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source := by rwa [hmap]
  have hyz : y z = extChartAt (𝓡 3) x₀ (v.map z).2 := by rw [hmap]
  set a := endTurn v p (σ p) (l p) z
  have ha : a * conj a = 1 := by
    rw [mul_conj', norm_endTurn]
    simp
  have hdz' : d z = lineChange (v.map z).2 x₀ (v.map z).2 (curveDeriv v z (conj a * Y z)) := by
    have h1 := hU.curveDeriv_eq (ζ := ζ z) (hζz.symm ▸ hdz) hco hR₁ hR hK.contMDiff 1
    rw [hζz, mul_one] at h1
    have h2 := hasFDerivAt_extChartAt_comp (x₀ := x₀)
      ((hK.contMDiff.mdifferentiable (by simp)) (U (ζ z)).2) hzS
    have h3 : curveDeriv v z (conj a * Y z) = tubeDeriv c Ψ (U (ζ z)).2 (fderiv ℝ U (ζ z) 1) := h1
    rw [h3, tubeDeriv_apply, hmap]
    exact Prod.ext rfl (DFunLike.congr_fun h2.fderiv _)
  have hd0 : curveDeriv v z (conj a * Y z) ≠ 0 := fun h =>
    mul_ne_zero (right_ne_zero_of_mul (ha.trans_ne one_ne_zero)) (hv.isSurfaceField.ne_zero _ hz)
      (hv.injective_curveDeriv z hz (h.trans (map_zero _).symm))
  have h0 : ((constantMove α J E v e 0).map z).2 = (v.map z).2 :=
    congrArg Prod.snd (congrFun (map_constantMove_zero hE) z)
  simp only [normalDerivInChart, h0]
  refine Prod.ext hyz (ContinuousLinearMap.ext fun w => ?_)
  have h1 := DFunLike.congr_fun (frameInChart_eq hα hJ hvz hx' hd0 hez) w.2
  rw [lineChange_field hx', ← hyz, ← hdz'] at h1
  have h2 : chartLine α J x₀ (y z) (d z) (a * w.1) =
      lineChange (v.map z).2 x₀ (v.map z).2 (curveDeriv v z (Y z * w.1)) := by
    rw [hdz', hyz, chartLine_lineChange hx', ContinuousLinearMap.comp_apply,
      ← curveDeriv_mul hα hJ hvz]
    congr 2
    linear_combination Y z * w.1 * ha
  refine (congrArg₂ (· + ·) h2 h1.symm).trans ((map_add (lineChange (v.map z).2 x₀ (v.map z).2)
    _ _).symm.trans (congrArg _ (normalDeriv_zero hE w.1 w.2).symm))

end EmbeddedContact
