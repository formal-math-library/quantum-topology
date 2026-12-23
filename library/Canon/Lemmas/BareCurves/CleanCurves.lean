/-
Clean holomorphic curves are determined by their images.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherProofs.OoguriVafa.HolomorphicFunction
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Clean curves with the same image

## Main results

* `BareCurves.isHolomorphic_of_surfaceDeriv`: maps of Riemann surfaces with complex linear
  derivatives.
* `BareCurves.exists_diffeomorph_of_range_eq`: embedded surfaces with the same image.
* `BareCurves.isIsomorphic_of_range_eq`: clean holomorphic curves with the same image are
  isomorphic.
-/

open EuclideanHalfSpace Filter Function Manifold Set Topology
open SkeinCount hiding planeEquiv planeEquiv_apply
open BorderedRiemannSurface (IsBiholomorphism IsHolomorphic)
open FurtherProofs.OoguriVafa (differentiableAt_comp_symm isBiholomorphism_of_isHolomorphic)
open SkeinsOnBranes.Disc (planeEquiv planeEquiv_apply)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Surfaces

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- A map of Riemann surfaces with complex linear derivatives is holomorphic. -/
theorem isHolomorphic_of_surfaceDeriv {e : S → T} (he : Continuous e)
    (hi : ∀ p ∈ (𝓡∂ 2).interior S, e p ∈ (𝓡∂ 2).interior T)
    (hd : ∀ p ∈ (𝓡∂ 2).interior S, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e p)
    (h : ∀ p ∈ (𝓡∂ 2).interior S, surfaceDeriv e p (EuclideanSpace.single 0 1) =
      turn (surfaceDeriv e p (EuclideanSpace.single 1 1))) : IsHolomorphic e := by
  refine ⟨he, fun c hc c' hc' =>
    BorderedRiemannSurface.isHolomorphicInside_of_eventuallyEq fun z hz hzs =>
      ⟨fun z => toComplex (c' (e (c.symm (ofComplex z)))), ?_, .of_forall fun _ => rfl⟩⟩
  have hp := BorderedRiemannSurface.symm_ofComplex_mem_interior hc hz hzs.1
  set p := c.symm (ofComplex z)
  set d := chartAt (EuclideanHalfSpace 2) (e p)
  -- the map in the chart at the value
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) (e p) ∘ e) p
      (surfaceDeriv e p) :=
    ⟨(continuousAt_extChartAt (e p)).comp he.continuousAt, (hd p hp).hasMFDerivAt.2⟩
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => toComplex (d (e q))) p
      ((planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp (surfaceDeriv e p)) :=
    ((planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasMFDerivAt.comp p h1).congr_of_eventuallyEq
      (.of_forall fun q => (Canon.Models.CayleyDisc.planeCoord_apply _).symm)
  have h3 : DifferentiableAt ℂ ((fun q => toComplex (d (e q))) ∘ c.symm ∘ ofComplex) z := by
    refine differentiableAt_comp_symm hc hz hzs.1 h2.mdifferentiableAt ?_
    refine (DFunLike.congr_fun h2.mfderiv _).trans (Eq.trans ?_ (congrArg (Complex.I * ·)
      (DFunLike.congr_fun h2.mfderiv _)).symm)
    change planeEquiv (surfaceDeriv e p _) = Complex.I * planeEquiv (surfaceDeriv e p _)
    rw [h p hp, planeEquiv_apply, planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply,
      Canon.Models.CayleyDisc.planeCoord_apply]
    apply Complex.ext <;> simp [turn]
  have h4 : DifferentiableAt ℂ (toComplex ∘ (c' ∘ d.symm) ∘ ofComplex) (toComplex (d (e p))) := by
    refine (BorderedRiemannSurface.isHolomorphicInside d (chart_mem_atlas _ _) c'
      hc').differentiableAt (((isOpen_lt continuous_const Complex.continuous_im).inter
        ((d.symm ≫ₕ c').open_source.preimage continuous_ofComplex)).mem_nhds ⟨?_, ?_⟩)
    · exact BorderedRiemannSurface.toComplex_chart_im_pos (chart_mem_atlas _ _)
        (mem_chart_source _ _) (hi p hp)
    · rw [mem_preimage, ofComplex_toComplex]
      refine ⟨mem_chart_target _ _, ?_⟩
      change d.symm (d (e p)) ∈ c'.source
      rw [d.left_inv (mem_chart_source _ _)]
      exact hzs.2
  refine (h4.comp z h3).congr_of_eventuallyEq ?_
  have h5 : ContinuousAt (fun z => e (c.symm (ofComplex z))) z :=
    he.continuousAt.comp
      (ContinuousAt.comp (c.continuousAt_symm hzs.1) continuous_ofComplex.continuousAt)
  filter_upwards [h5.eventually (d.open_source.mem_nhds (mem_chart_source _ _))] with w hw
  simp only [Function.comp_apply, ofComplex_toComplex]
  rw [d.left_inv hw]

/-- A diffeomorphism of Riemann surfaces with complex linear derivatives is a biholomorphism. -/
theorem isBiholomorphism_of_surfaceDeriv {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
    (h : ∀ p, surfaceDeriv e p (EuclideanSpace.single 0 1) =
      turn (surfaceDeriv e p (EuclideanSpace.single 1 1))) : IsBiholomorphism e :=
  isBiholomorphism_of_isHolomorphic (isHolomorphic_of_surfaceDeriv e.continuous
    (fun p => (BorderedRiemannSurface.apply_mem_interior_iff e p).2)
    (fun p _ => e.contMDiff.mdifferentiable (by simp) p) fun p _ => h p)

end Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A continuous map into a surface is smooth when its composite with an immersion is. -/
theorem contMDiff_of_comp {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] {f : S → X} {g : T → X}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ g)
    (hd : ∀ q, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g q)) {e : S → T} (he : Continuous e)
    (h : ∀ p, g (e p) = f p) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := by
  intro p
  let b : SmoothBumpFunction 𝓘(ℝ, E) (f p) := Classical.arbitrary _
  have hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x => b x • extChartAt 𝓘(ℝ, E) (f p) x :=
    b.contMDiff_smul (contMDiffOn_extChartAt (x := f p))
  refine contMDiffAt_of_comp_eq_of_injective_mfderiv (hb.comp hg) (hb.comp hf) he
    (fun q => by rw [Function.comp_apply, h, Function.comp_apply]) ?_
  have h1 : (fun x => b x • extChartAt 𝓘(ℝ, E) (f p) x) =ᶠ[𝓝 (g (e p))]
      extChartAt 𝓘(ℝ, E) (f p) := by
    rw [h]
    exact b.eventuallyEq_one.mono fun x hx => by simp [hx]
  rw [mfderiv_comp _ ((hb _).mdifferentiableAt (by simp)) ((hg _).mdifferentiableAt (by simp)),
    h1.mfderiv_eq]
  have h2 := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := f p) (y := g (e p))
    (by rw [h]; exact mem_extChartAt_source _)
  exact h2.bijective.1.comp (hd _)

/-- Embedded surfaces with the same image differ by a diffeomorphism. -/
theorem exists_diffeomorph_of_range_eq {S T : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [CompactSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] {f : S → X}
    {g : T → X} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hfi : Injective f)
    (hfd : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p)) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ g)
    (hgi : Injective g) (hgd : ∀ q, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g q))
    (h : range f = range g) : ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T, g ∘ e = f := by
  have h1 := (hf.continuous.isClosedEmbedding hfi).isEmbedding
  have h2 := (hg.continuous.isClosedEmbedding hgi).isEmbedding
  set e : S ≃ₜ T := h1.toHomeomorph.trans ((Homeomorph.setCongr h).trans h2.toHomeomorph.symm)
  have he (p : S) : g (e p) = f p := congrArg Subtype.val (h2.toHomeomorph.apply_symm_apply _)
  have he' (q : T) : f (e.symm q) = g q := by rw [← he, e.apply_symm_apply]
  exact ⟨⟨e.toEquiv, contMDiff_of_comp hf hg hgd e.continuous he,
    contMDiff_of_comp hg hf hfd e.symm.continuous he'⟩, funext he⟩

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Immersed holomorphic curves that differ by a diffeomorphism of their domains are isomorphic. -/
theorem isIsomorphic_of_comp_eq {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {L : Set X}
    {u v : BareMap L} (hu : u.IsHolomorphic fun _ => J) (hv : v.IsHolomorphic fun _ => J)
    (hv' : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun p))
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (h : v.toFun ∘ e = u.toFun) :
    u.IsIsomorphic v := by
  refine ⟨e, isBiholomorphism_of_surfaceDeriv fun p => hv' (e p) ?_, h⟩
  have h1 (a : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := E) v.toFun (e p) (surfaceDeriv e p a) = curveDeriv u.toFun p a := by
    rw [← h, curveDeriv_comp]
    rfl
  refine (h1 _).trans ((hu.2 p).trans (Eq.trans ?_ (hv.curveDeriv_turn (hJ.comp_self _) _).symm))
  change _ = structureAt J (v.toFun (e p)) (curveDeriv v.toFun (e p) _)
  rw [h1, ← congrFun h p]
  rfl

/-- **Clean holomorphic curves with the same image are isomorphic.** -/
theorem isIsomorphic_of_range_eq {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {L : Set X}
    {u v : BareMap L} (hu : u.IsHolomorphic fun _ => J) (hv : v.IsHolomorphic fun _ => J)
    (hu' : IsClean E u) (hv' : IsClean E v) (h : range u.toFun = range v.toFun) :
    u.IsIsomorphic v := by
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_eq hu'.1 hu'.2.1 hu'.2.2.1 hv'.1 hv'.2.1 hv'.2.2.1 h
  exact isIsomorphic_of_comp_eq hJ hu hv hv'.2.2.1 he

end BareCurves
