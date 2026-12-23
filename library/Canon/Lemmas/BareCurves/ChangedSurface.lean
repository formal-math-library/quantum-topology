/-
A surface with boundary and another complex structure is a Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.MixedFields
import Canon.Lemmas.Manifold.CodimensionZero
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.InteriorSurface

/-!
# Surfaces with a changed complex structure

A smooth complex structure on the tangent planes of a Riemann surface with boundary, which is the
given one near the boundary, has isothermal coordinates.  With these as charts the surface is a
Riemann surface with boundary.

## Main result

* `BareCurves.exists_changedSurface`
-/

open Filter Manifold Set SkeinCount Topology
open EuclideanHalfSpace (ofComplex toComplex)
open StatementNotions.OpenModuli (IsComplexChart exists_isComplexChart)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The open half-plane in its complex coordinate. -/
private def halfPlane : OpenPartialHomeomorph (EuclideanHalfSpace 2) ℂ :=
  interiorModel (𝓡∂ 2) ≫ₕ planeEquiv.toHomeomorph.toOpenPartialHomeomorph

private theorem mem_target_halfPlane {z : ℂ} : z ∈ halfPlane.target ↔ 0 < z.im := by
  have h : z ∈ halfPlane.target ↔ planeEquiv.symm z ∈ interior (range (𝓡∂ 2)) :=
    and_iff_right trivial
  rw [h, interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

private theorem contMDiffOn_halfPlane :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ halfPlane halfPlane.source :=
  planeEquiv.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_interiorModel (𝓡∂ 2) ∞).mono fun _ h => h.1)

private theorem contMDiffOn_halfPlane_symm :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ halfPlane.symm halfPlane.target :=
  (contMDiffOn_interiorModel_symm (𝓡∂ 2) ∞).comp planeEquiv.symm.contDiff.contMDiff.contMDiffOn
    fun _ h => h.2

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The coordinates `c` turn the complex structure `j` into multiplication by `i`. -/
private structure IsChangedChart (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) : Prop where
  mem : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S
  map_eq : ∀ x ∈ c.source, ∀ v,
    (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (toComplex ∘ c) x (j x v)) =
      Complex.I * (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (toComplex ∘ c) x v)

variable {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {c c' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}

namespace IsChangedChart

private theorem isComplexChart (h : IsChangedChart j c) :
    IsComplexChart (I := 𝓡∂ 2) (S := S) j (c ≫ₕ halfPlane) where
  contMDiffOn := contMDiffOn_halfPlane.comp
    ((contMDiffOn_of_mem_maximalAtlas h.mem).mono fun _ h => h.1) fun _ h => h.2
  contMDiffOn_symm := (contMDiffOn_symm_of_mem_maximalAtlas h.mem).comp
    (contMDiffOn_halfPlane_symm.mono fun _ h => h.1) fun _ h => h.2
  map_eq x hx := h.map_eq x hx.1

/-- The changes of such charts are holomorphic. -/
private theorem isHolomorphicInside (h : IsChangedChart j c)
    (h' : IsChangedChart j c') :
    BorderedRiemannSurface.IsHolomorphicInside (c' ∘ c.symm) (c.symm ≫ₕ c').source := by
  rintro z ⟨hz, hzc, hzc'⟩
  set x := c.symm (ofComplex z)
  have hcx : c x = ofComplex z := c.right_inv hzc
  have hxc : x ∈ c.source := c.map_target hzc
  have hx : c x ∈ halfPlane.source :=
    hcx ▸ halfPlane.map_target (mem_target_halfPlane.2 hz)
  have hx' : x ∈ (c' ≫ₕ halfPlane).source :=
    ⟨hzc', interior_mono (c'.extend_target_subset_range (I := 𝓡∂ 2))
      (mem_interior_extend_target_of_mem_maximalAtlas (by simp) h.mem h'.mem hxc hzc'
        (c.mem_interior_extend_target (c.map_source hxc) hx.1)), trivial⟩
  have h1 := h.isComplexChart.differentiableAt_comp h'.isComplexChart ⟨hxc, hx⟩
    (show id x ∈ (c' ≫ₕ halfPlane).source from hx') mdifferentiableAt_id fun v => by simp
  have h2 : (c ≫ₕ halfPlane) x = z :=
    (congrArg halfPlane hcx).trans (halfPlane.right_inv (mem_target_halfPlane.2 hz))
  rw [h2] at h1
  exact h1.differentiableWithinAt

end IsChangedChart

variable [BorderedRiemannSurface S]

/-- A smooth map of the tangent bundle that is linear on the tangent planes is a smooth field of
endomorphisms. -/
private theorem contMDiff_endomorphisms (hj : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, j v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S)) :
    ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∞
      fun x => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) x (j x) := by
  intro x₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, contMDiffAt_clm fun c => ?_⟩
  -- the field that is constant in the chart at the point
  have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x =>
      (⟨x, tangentCoordChange (𝓡∂ 2) x₀ x x c⟩ : TangentBundle (𝓡∂ 2) S)) x₀ := by
    refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id,
      (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_⟩
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡∂ 2) x₀).mem_nhds (mem_extChartAt_source x₀)]
      with x hx
    exact (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  have h2 := (Bundle.contMDiffAt_totalSpace.1 ((hj _).comp x₀ h1)).2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds (mem_chart_source _ x₀)]
    with x hx
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L c)
    (inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2) id id j (x₀ := x₀) (x := x) hx hx)

/-- Where the structure is the given one, the given charts will do. -/
private theorem exists_isChangedChart_of_eventually {p : S} (h : ∀ᶠ q in 𝓝 p, j q = turn) :
    ∃ c, IsChangedChart j c ∧ p ∈ c.source := by
  obtain ⟨O, hO, hOo, hp⟩ := eventually_nhds_iff.1 h
  refine ⟨(chartAt _ p).restr O, ⟨restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 2))
    (IsManifold.chart_mem_maximalAtlas p) hOo, fun x hx v => ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hOo] at hx
    have hx' : x ∈ (extChartAt (𝓡∂ 2) p).source := by
      rw [extChartAt_source]
      exact hx.1
    have h1 := (hasMFDerivAt_chartCoord hx').mfderiv
    rw [hO x hx.2]
    exact (DFunLike.congr_fun h1 _).trans ((chartDeriv_turn hx' v).trans
      (congrArg (Complex.I * ·) (DFunLike.congr_fun h1 v).symm))
  · rw [OpenPartialHomeomorph.restr_source' _ _ hOo]
    exact ⟨mem_chart_source _ p, hp⟩

/-- At interior points there are isothermal coordinates. -/
private theorem exists_isChangedChart_of_isInteriorPoint
    (hj : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, j v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S))
    (hj' : ∀ p v, j p (j p v) = -v) {p : S} (hp : (𝓡∂ 2).IsInteriorPoint p) :
    ∃ c, IsChangedChart j c ∧ p ∈ c.source := by
  obtain ⟨e, he, h⟩ := exists_isComplexChart (I := 𝓡∂ 2) (J := j) (by simp) hj'
    (contMDiff_endomorphisms hj) hp
  set a := Complex.I - e p
  have ha : ContDiff ℝ ∞ fun z : ℂ => z + a := contDiff_id.add contDiff_const
  have ha' : ContDiff ℝ ∞ fun z : ℂ => z + -a := contDiff_id.add contDiff_const
  refine ⟨(e ≫ₕ (Homeomorph.addRight a).toOpenPartialHomeomorph) ≫ₕ halfPlane.symm,
    ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, fun x hx v => ?_⟩, ?_⟩
  · exact contMDiffOn_halfPlane_symm.comp ((ha.contMDiff.comp_contMDiffOn h.contMDiffOn).mono
      fun x hx => hx.1.1) fun x hx => hx.2
  · exact h.contMDiffOn_symm.comp (ha'.contMDiff.comp_contMDiffOn
      (contMDiffOn_halfPlane.mono fun y hy => hy.1)) fun y hy => hy.2.2
  · set c := (e ≫ₕ (Homeomorph.addRight a).toOpenPartialHomeomorph) ≫ₕ halfPlane.symm
    have h1 : toComplex ∘ c =ᶠ[𝓝 x] fun y => e y + a := by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact halfPlane.right_inv hy.2
    have h2 := ((hasFDerivAt_id (𝕜 := ℝ) (e x)).add_const a).hasMFDerivAt.comp x
      ((h.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
        (e.open_source.mem_nhds hx.1.1)).hasMFDerivAt
    have h3 := h1.mfderiv_eq.trans h2.mfderiv
    exact (DFunLike.congr_fun h3 _).trans ((h.map_eq x hx.1.1 v).trans
      (congrArg (Complex.I * ·) (DFunLike.congr_fun h3 v).symm))
  · refine ⟨⟨he, trivial⟩, ?_⟩
    show e p + a ∈ halfPlane.target
    rw [mem_target_halfPlane, add_sub_cancel, Complex.I_im]
    exact one_pos

/-- A space with such charts is a Riemann surface with boundary. -/
private theorem exists_diffeomorph_of_charts {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] (h : S ≃ₜ T)
    (hT : ∀ e ∈ atlas (EuclideanHalfSpace 2) T, IsChangedChart j (h.toOpenPartialHomeomorph ≫ₕ e)) :
    ∃ (_ : BorderedRiemannSurface T) (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T), ∀ p v,
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p (j p v) : EuclideanSpace ℝ (Fin 2)) =
        turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p v) := by
  have hc (e e' : OpenPartialHomeomorph T (EuclideanHalfSpace 2)) :
      (h.toOpenPartialHomeomorph ≫ₕ e).symm ≫ₕ h.toOpenPartialHomeomorph ≫ₕ e' = e.symm ≫ₕ e' :=
    OpenPartialHomeomorph.ext _ _ (fun y => by simp) (fun y => by simp) (by ext y; simp)
  have hM : IsManifold (𝓡∂ 2) ∞ T :=
    { compatible := fun {e e'} he he' => hc e e' ▸
        IsManifold.compatible_of_mem_maximalAtlas (hT e he).mem (hT e' he').mem }
  have hR : BorderedRiemannSurface T :=
    { toT2Space := h.t2Space
      isHolomorphicInside := fun e he e' he' => by
        have h1 := (hT e he).isHolomorphicInside (hT e' he')
        rw [← OpenPartialHomeomorph.coe_trans, hc] at h1
        exact h1 }
  have h1 (q : T) := hT _ (chart_mem_atlas (EuclideanHalfSpace 2) q)
  have h2 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ h := fun p => by
    have hp : p ∈ (h.toOpenPartialHomeomorph ≫ₕ chartAt (EuclideanHalfSpace 2) (h p)).source :=
      ⟨trivial, mem_chart_source _ (h p)⟩
    refine ((contMDiffOn_chart_symm.contMDiffAt ((chartAt _ (h p)).open_target.mem_nhds
      (mem_chart_target _ (h p)))).comp p (contMDiffAt_of_mem_maximalAtlas (h1 (h p)).mem
        hp)).congr_of_eventuallyEq ?_
    filter_upwards [OpenPartialHomeomorph.open_source _ |>.mem_nhds hp] with q hq
    exact ((chartAt _ (h p)).left_inv hq.2).symm
  have h3 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ h.symm := fun q => by
    have hq : chartAt (EuclideanHalfSpace 2) q q ∈
        (h.toOpenPartialHomeomorph ≫ₕ chartAt (EuclideanHalfSpace 2) q).target :=
      ⟨mem_chart_target _ q, trivial⟩
    have hq' := (chartAt (EuclideanHalfSpace 2) q).open_source.mem_nhds (mem_chart_source _ q)
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (h1 q).mem hq).comp q
      (contMDiffOn_chart.contMDiffAt hq')).congr_of_eventuallyEq ?_
    filter_upwards [hq'] with r hr
    exact congrArg h.symm ((chartAt (EuclideanHalfSpace 2) q).left_inv hr).symm
  refine ⟨hR, ⟨h.toEquiv, h2, h3⟩, fun p v => planeEquiv.injective ?_⟩
  have h4 := ((hasMFDerivAt_chartCoord (mem_extChartAt_source (I := 𝓡∂ 2) (h p))).comp p
    ((h2 p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h5 (w : EuclideanSpace ℝ (Fin 2)) : chartDeriv (h p) (h p) w = planeEquiv w :=
    congrArg planeEquiv (tangentCoordChange_self (mem_extChartAt_source (h p)))
  have h6 (w : EuclideanSpace ℝ (Fin 2)) := (DFunLike.congr_fun h4 w).trans (h5 _)
  exact (h6 _).symm.trans (((h1 (h p)).map_eq p ⟨trivial, mem_chart_source _ (h p)⟩ v).trans
    ((congrArg (Complex.I * ·) (h6 v)).trans (planeEquiv_turn _).symm))

/-- **A surface with another complex structure**, which is the given one near the boundary, is a
Riemann surface with boundary. -/
theorem exists_changedSurface (hj : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, j v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S))
    (hj' : ∀ p v, j p (j p v) = -v) (hb : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), j p = turn) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace (EuclideanHalfSpace 2) T)
      (_ : BorderedRiemannSurface T) (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T), ∀ p v,
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p (j p v) : EuclideanSpace ℝ (Fin 2)) =
          turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p v) := by
  have h (p : S) : ∃ c, IsChangedChart j c ∧ p ∈ c.source := by
    by_cases hp : (𝓡∂ 2).IsInteriorPoint p
    · exact exists_isChangedChart_of_isInteriorPoint hj hj' hp
    · exact exists_isChangedChart_of_eventually (eventually_nhdsSet_iff_forall.1 hb p
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).2 hp))
  obtain ⟨T, _, _, e, he⟩ : ∃ (T : Type) (_ : TopologicalSpace T)
      (_ : ChartedSpace (EuclideanHalfSpace 2) T) (e : S ≃ₜ T),
      ∀ c ∈ atlas (EuclideanHalfSpace 2) T, IsChangedChart j (e.toOpenPartialHomeomorph ≫ₕ c) := by
    choose c hc hp using h
    refine ⟨S, inferInstance, ⟨range c, c, hp, mem_range_self⟩, Homeomorph.refl S, ?_⟩
    rintro _ ⟨p, rfl⟩
    rw [Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_trans]
    exact hc p
  exact ⟨T, _, _, exists_diffeomorph_of_charts e he⟩

end BareCurves
