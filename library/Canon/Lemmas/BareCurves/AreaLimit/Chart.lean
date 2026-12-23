/-
Weighted areas in the charts of another surface.
-/
import Canon.Lemmas.BareCurves.AreaLimit.Pushed
import Canon.Lemmas.BareCurves.ChartArea

/-!
# Weighted areas in the charts of another surface

A function with compact support in the half-plane gives one on a surface, through a chart, and one
on the domain of each map in which the surface is embedded.

## Main definitions

* `BareCurves.chartFunction p h`: the function `h` in the chart at `p`.
* `BareCurves.IsPrimitiveOn`: a primitive of the symplectic form.
* `BareCurves.IsPartOf`: an open part of a surface is embedded in the domain of a map.

## Main results

* `BareCurves.IsPartOf.integral_eq`: the weighted area is the integral of a Jacobian.
-/

open Filter Function Manifold MeasureTheory Module Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {h : EuclideanSpace ℝ (Fin 2) → ℝ} {p : S} {N : Set S}

theorem mem_chartPart_self (hp : p ∈ N) : extChartAt (𝓡∂ 2) p p ∈ chartPart p N :=
  (mem_chartPart_iff (show (0 : ℝ) ≤ extChartAt (𝓡∂ 2) p p 0 from
    (chartAt (EuclideanHalfSpace 2) p p).2)).2 ⟨mem_extChartAt_target p, by rwa [extChartAt_to_inv]⟩

/-- The function `h` in the chart at `p`, continued by zero. -/
def chartFunction (p : S) (h : EuclideanSpace ℝ (Fin 2) → ℝ) : S → ℝ :=
  (extChartAt (𝓡∂ 2) p).source.indicator fun q => h (extChartAt (𝓡∂ 2) p q)

theorem chartFunction_apply {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (extChartAt (𝓡∂ 2) p).target) :
    chartFunction p h ((extChartAt (𝓡∂ 2) p).symm z) = h z := by
  rw [chartFunction, indicator_of_mem ((extChartAt (𝓡∂ 2) p).map_target hz),
    (extChartAt (𝓡∂ 2) p).right_inv hz]

/-- The values of such a function. -/
theorem chartFunction_mem {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) (hs : ∀ z, h z ∈ s) (q : S) :
    chartFunction p h q ∈ s := by
  by_cases hq : q ∈ (extChartAt (𝓡∂ 2) p).source
  · rw [chartFunction, indicator_of_mem hq]
    exact hs _
  · rwa [chartFunction, indicator_of_notMem hq]

/-- The support of such a function. -/
theorem exists_of_chartFunction_ne_zero (hs : tsupport h ⊆ chartPart p N) {q : S}
    (hq : chartFunction p h q ≠ 0) : ∃ z ∈ chartPart p N, 0 ≤ z 0 ∧ h z ≠ 0 ∧
      (extChartAt (𝓡∂ 2) p).symm z = q := by
  have h1 := mem_of_indicator_ne_zero hq
  rw [chartFunction, indicator_of_mem h1] at hq
  refine ⟨extChartAt (𝓡∂ 2) p q, hs (subset_tsupport _ hq), ?_, hq,
    (extChartAt (𝓡∂ 2) p).left_inv h1⟩
  exact (extChartAt_target_subset_range p ((extChartAt (𝓡∂ 2) p).map_source h1)).elim
    fun y hy => hy ▸ y.2

theorem isCompact_image_chart (hc : HasCompactSupport h) (hs : tsupport h ⊆ chartPart p N) :
    IsCompact ((extChartAt (𝓡∂ 2) p).symm '' (tsupport h ∩ {z | 0 ≤ z 0})) :=
  (hc.inter_right isClosed_closedHalfPlane).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono fun _ hz => ((mem_chartPart_iff hz.2).1 (hs hz.1)).1)

theorem continuous_chartFunction [T2Space S] (hh : Continuous h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ chartPart p N) : Continuous (chartFunction p h) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ (extChartAt (𝓡∂ 2) p).source
  · refine (hh.continuousAt.comp (continuousAt_extChartAt' hq)).congr ?_
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hq] with y hy
    exact (indicator_of_mem hy _).symm
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    have h1 : q ∉ (extChartAt (𝓡∂ 2) p).symm '' (tsupport h ∩ {z | 0 ≤ z 0}) := by
      rintro ⟨z, hz, rfl⟩
      exact hq ((extChartAt (𝓡∂ 2) p).map_target ((mem_chartPart_iff hz.2).1 (hs hz.1)).1)
    filter_upwards [(isCompact_image_chart hc hs).isClosed.isOpen_compl.mem_nhds h1] with y hy
    by_contra h2
    obtain ⟨z, -, hz0, hz, rfl⟩ := exists_of_chartFunction_ne_zero hs (Ne.symm h2)
    exact hy ⟨z, ⟨subset_tsupport _ hz, hz0⟩, rfl⟩

theorem tsupport_chartFunction_subset [T2Space S] (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ chartPart p N) : tsupport (chartFunction p h) ⊆ N := by
  refine (closure_minimal (fun q hq => ?_) (isCompact_image_chart hc hs).isClosed).trans
    (image_subset_iff.2 fun z hz => ((mem_chartPart_iff hz.2).1 (hs hz.1)).2)
  obtain ⟨z, -, hz0, hz, rfl⟩ := exists_of_chartFunction_ne_zero hs hq
  exact ⟨z, ⟨subset_tsupport _ hz, hz0⟩, rfl⟩

end Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {v : BareMap L} {w : X → V} {C : ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {ψ : S → v.carrier} {O : Opens S} {p : S}
  {h : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- On the set `B` the symplectic form has the primitive `κ · dw`, where `κ` is a Lipschitz function
of `w` that vanishes on `L`. -/
structure IsPrimitiveOn (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V)
    (κ : X → V →L[ℝ] ℝ) (C : ℝ) (B : Set X) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ
  apply_eq : ∀ y ∈ B, ∀ a b, σ.toFun y ![a, b] =
    (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ y a) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y b) -
      (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) κ y b)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y a)
  norm_sub_le : ∀ y ∈ B, ∀ y' ∈ B, ‖κ y - κ y'‖ ≤ C * ‖w y - w y'‖
  eq_zero : ∀ y ∈ L, y ∈ B → κ y = 0

/-- The primitives near a point. -/
theorem HasPrimitiveNear.exists_isPrimitiveOn {r : ℝ} {x : X}
    (h : HasPrimitiveNear σ L w C r x) :
    ∃ κ, IsPrimitiveOn σ L w κ C {y | ‖w y - w x‖ < r} := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := h
  exact ⟨κ, h1, h2, fun y hy y' hy' => h3 y y' hy hy', h4⟩

/-- The map `ψ` is a holomorphic open embedding of the part `N` of a surface in the domain of `v`,
which `v` sends to `B`. -/
structure IsPartOf (N : Opens S) (v : BareMap L) (B : Set X) (ψ : S → v.carrier) : Prop where
  isOpenEmbedding : IsOpenEmbedding fun p : N => ψ p
  isHolomorphic : IsHolomorphic fun p : N => ψ p
  mem : ∀ q ∈ N, v.toFun (ψ q) ∈ B

omit [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace S] [BorderedRiemannSurface S] [ChartedSpace E X] in
theorem IsPartOf.injOn {N : Opens S} {B : Set X} (hψ : IsPartOf N v B ψ) : InjOn ψ N :=
  fun a ha b hb hab =>
    congrArg Subtype.val (hψ.isOpenEmbedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)

variable {N : Opens S} {B : Set X} {κ : X → V →L[ℝ] ℝ}

/-- **The weighted area** is the integral of a Jacobian. -/
theorem IsPartOf.integral_eq (hψ : IsPartOf N v B ψ) (hp : p ∈ N)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) {μ : Measure v.carrier} (hμ : IsAreaMeasure v σ μ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hκ : IsPrimitiveOn σ L w κ C B)
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : tsupport h ⊆ chartPart p N) :
    ∫ x, pushed ψ (chartFunction p h) x ∂μ = ∫ z in {z | 0 < z 0}, h z *
      jacobian ((κ ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm)
        ((w ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z ∂planeBasis.addHaar := by
  have hN := (subset_tsupport _).trans (tsupport_chartFunction_subset hc hs)
  refine integral_eq_setIntegral_jacobian hψ.1 hψ.2 hp hv hμ hw hκ.contMDiff hκ.apply_eq
    (continuous_pushed hψ.1 (continuous_chartFunction hh hc hs)
      (tsupport_chartFunction_subset hc hs)) (fun z hz h0 => ?_)
    (fun x hx => ?_) fun z h0 hz => ?_
  · obtain ⟨h1, h2⟩ := (mem_chartPart_iff h0).1 hz
    rw [pushed_apply hψ.injOn hN h2, chartFunction_apply h1]
  · obtain ⟨q, hq, rfl⟩ : x ∈ ψ '' support (chartFunction p h) := by
      by_contra h1
      exact hx (pushed_eq_zero h1)
    obtain ⟨z, hz, h0, -, rfl⟩ := exists_of_chartFunction_ne_zero hs hq
    exact ⟨z, hz, h0, rfl⟩
  · have h1 := hs (subset_tsupport _ hz)
    exact ⟨h1, hψ.mem _ ((mem_chartPart_iff h0.le).1 h1).2⟩

omit [CompactSpace S] in
/-- Smooth functions on the domain of a map are smooth in the coordinates of the embedded part. -/
theorem IsPartOf.contDiffOn (hψ : IsPartOf N v B ψ) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : v.carrier → W} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, W) ∞ f) :
    ContDiffOn ℝ 2 (f ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) ({z | 0 ≤ z 0} ∩ chartPart p N) := by
  refine (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn
    ((contMDiffOn_of_isOpenEmbedding hψ.1 hψ.2).1.comp
      ((contMDiffOn_extChartAt_symm (n := ∞) p).mono fun z hz => ?_) fun z hz => ?_))).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  · exact ((mem_chartPart_iff hz.1).1 hz.2).1
  · exact ((mem_chartPart_iff hz.1).1 hz.2).2

omit [CompactSpace S] in
/-- The primitive vanishes on the boundary. -/
theorem IsPartOf.eq_zero (hψ : IsPartOf N v B ψ) (hκ : IsPrimitiveOn σ L w κ C B)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ chartPart p N) (h0 : z 0 = 0) :
    ((κ ∘ v.toFun) ∘ ψ ∘ (extChartAt (𝓡∂ 2) p).symm) z = 0 := by
  obtain ⟨h1, h2⟩ := (mem_chartPart_iff h0.ge).1 hz
  refine hκ.eq_zero _ (v.mapsTo_boundary (((contMDiffOn_of_isOpenEmbedding hψ.1 hψ.2).2 _ h2).2 ?_))
    (hψ.mem _ h2)
  refine (isBoundaryPoint_iff_extChartAt_apply_zero ((extChartAt (𝓡∂ 2) p).map_target h1)).2 ?_
  rwa [(extChartAt (𝓡∂ 2) p).right_inv h1]

end BareCurves
