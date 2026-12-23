/-
The signs of holomorphic curves in open parts of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Value.CurveEquiv
import Canon.Lemmas.BareCurves.Value.MapEquation
import Canon.Lemmas.BareCurves.Value.OpenPart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding

/-!
# Signs in open parts

A holomorphic curve in an open part of a symplectic manifold has the same sign as the curve in the
whole manifold.

## Main results

* `BareCurves.contMDiff_mfderiv_field_iff`: smooth fields along maps and local diffeomorphisms.
* `BareCurves.IsOpenPart.hasSignFor_comp_iff`: the signs.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {X' : Type*} [TopologicalSpace X'] [ChartedSpace E' X']
  [IsManifold 𝓘(ℝ, E') ∞ X']
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {φ : X' → X} {g : N → X'}
  {w : N → E'}

/-- A field along a continuous map is smooth when its image by a local diffeomorphism is smooth. -/
theorem contMDiff_mfderiv_field_iff (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ)
    (hg : Continuous g) : ContMDiff K 𝓘(ℝ, E).tangent ∞ (fun q =>
      (⟨φ (g q), mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (g q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) ↔
    ContMDiff K 𝓘(ℝ, E').tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E') X') := by
  refine ⟨fun h q₀ => ?_, fun h => (hφ.contMDiff.contMDiff_tangentMap le_rfl).comp h⟩
  let ρ := (hφ (g q₀)).localInverse
  have hs : IsOpen ρ.source := (hφ (g q₀)).localInverse_open_source
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E').tangent ∞
      (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E') ρ ρ.source)
      ⟨φ (g q₀), mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (g q₀) (w q₀)⟩ :=
    ((hφ (g q₀)).localInverse_contMDiffOn.contMDiffOn_tangentMapWithin le_rfl
      hs.uniqueMDiffOn).contMDiffAt ((hs.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (hφ (g q₀)).localInverse_mem_source)
  refine (h1.comp q₀ (h q₀)).congr_of_eventuallyEq ?_
  have h2 := (hφ (g q₀)).localInverse_eventuallyEq_left
  filter_upwards [hg.continuousAt.eventually h2.eventually_nhds,
    (hφ.contMDiff.continuous.comp hg).continuousAt.preimage_mem_nhds
      (hs.mem_nhds (hφ (g q₀)).localInverse_mem_source)] with q hq hq'
  have h3 := ((hφ (g q₀)).localInverse_contMDiffOn.contMDiffAt (hs.mem_nhds hq')).mdifferentiableAt
    (by simp)
  replace hq : (hφ (g q₀)).localInverse ∘ φ =ᶠ[𝓝 (g q)] id := hq
  have h4 := (mfderiv_comp (g q) h3 (hφ.mdifferentiable (by simp) _)).symm.trans
    (hq.mfderiv_eq.trans mfderiv_id)
  refine Bundle.TotalSpace.ext hq.self_of_nhds.symm (heq_of_eq ?_)
  refine (DFunLike.congr_fun h4 (w q)).symm.trans ?_
  exact congrArg (fun L : E →L[ℝ] E' => L (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (g q) (w q)))
    (mfderivWithin_of_isOpen hs hq').symm

end Fields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)

include h

theorem isOpenEmbedding : IsOpenEmbedding φ :=
  h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective

/-- The threefolds have the same dimension. -/
theorem isLocalDiffeomorph_threefold : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun m =>
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => h.contMDiff.contMDiffAt) (by
      obtain ⟨A, hA, -⟩ := h.preserves m
      exact (funext hA : ⇑A = _) ▸ A.bijective)

/-- The threefolds are differentiable at the same points. -/
theorem mdifferentiableAt_threefold_iff (m : M') :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i (ψ m) ↔ MDifferentiableAt (𝓡 3) 𝓘(ℝ, E') i' m := by
  have hc : i ∘ ψ = φ ∘ i' := funext fun m => (h.comm m).symm
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) (φ ∘ i') m :=
      hc ▸ hi.comp m (h.contMDiff.mdifferentiable (by simp) m)
    have h2 : ContinuousAt i' m := h.isOpenEmbedding.isInducing.continuousAt_iff.2 h1.continuousAt
    have h3 := (h.isLocalDiffeomorph (i' m)).localInverse_mdifferentiableAt (by simp)
    exact (MDifferentiableAt.comp m h3 h1).congr_of_eventuallyEq ((h2.eventually
      (h.isLocalDiffeomorph (i' m)).localInverse_eventuallyEq_left).mono fun q hq => hq.symm)
  · have h1 := h.isLocalDiffeomorph_threefold m
    have h2 : h1.localInverse (ψ m) = m := h1.localInverse_left_inv h1.localInverse_mem_target
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) (i ∘ ψ) (h1.localInverse (ψ m)) := by
      rw [h2, hc]
      exact (h.isLocalDiffeomorph.mdifferentiable (by simp) _).comp m hi
    exact (h3.comp (ψ m) (h1.localInverse_mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (h1.localInverse_eventuallyEq_right.mono fun y hy => congrArg i hy.symm)

/-- The differentials of the threefolds correspond. -/
theorem threefoldDeriv_eq (m : M') (v : EuclideanSpace ℝ (Fin 3)) :
    threefoldDeriv (E := E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (i' m) (threefoldDeriv (E := E') i' m v) := by
  by_cases hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E') i' m
  · have hc : i ∘ ψ = φ ∘ i' := funext fun m => (h.comm m).symm
    have h1 : threefoldDeriv (E := E) (i ∘ ψ) m = threefoldDeriv (φ ∘ i') m := by rw [hc]
    have h2 := mfderiv_comp m ((h.mdifferentiableAt_threefold_iff m).2 hi)
      (h.contMDiff.mdifferentiable (by simp) m)
    have h3 := mfderiv_comp m (h.isLocalDiffeomorph.mdifferentiable (by simp) _) hi
    exact DFunLike.congr_fun (h2.symm.trans (h1.trans h3)) v
  · rw [threefoldDeriv, threefoldDeriv, mfderiv_zero_of_not_mdifferentiableAt hi,
      mfderiv_zero_of_not_mdifferentiableAt (mt (h.mdifferentiableAt_threefold_iff m).1 hi)]
    exact (map_zero (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (i' m))).symm

variable {J₁' : EndoField E' X'} {J₁ : EndoField E X} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → X'}

/-- The isomorphisms of the tangent spaces of an open part. -/
private def tangentEquiv (x : X') : E' ≃L[ℝ] E :=
  (h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)

private theorem tangentEquiv_threefoldDeriv (m : M') (v : EuclideanSpace ℝ (Fin 3)) :
    h.tangentEquiv (i' m) (threefoldDeriv i' m v) =
      threefoldDeriv i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v) :=
  (h.threefoldDeriv_eq m v).symm

/-- The frames of the open part, as frames of the whole threefold. -/
private def frames : C(OrientedFrameBundle o', OrientedFrameBundle o) :=
  OrientedFrameBundle.push h.preserves (h.contMDiff.of_le (by simp))

private theorem frameVector_frames (F : OrientedFrameBundle o') (k : Fin 3) :
    frameVector i (h.frames F) k = h.tangentEquiv (i' F.1.1) (frameVector i' F k) :=
  (congrArg (threefoldDeriv (E := E) i (ψ F.1.1)) (OrientedFrameBundle.vec_pushMap
    (hf := h.preserves) (hc := h.contMDiff.of_le (by simp)) (h := rfl) F _)).trans
      (h.threefoldDeriv_eq F.1.1 (F.vec (finCongr finrank_euclideanSpace_fin.symm k)))

omit [BorderedRiemannSurface S] in
private theorem curveDeriv_comp_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (φ ∘ u) p v = h.tangentEquiv (u p) (curveDeriv u p v) :=
  DFunLike.congr_fun (mfderiv_comp p (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
    (hu.mdifferentiable (by simp) p)) v

private theorem isCurveEquiv (hJ' : IsAlmostComplexStructure J₁') (hJ : IsAlmostComplexStructure J₁)
    (h₁ : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J₁' x v) =
      J₁ (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u)
    (hu' : ∀ p v, curveDeriv (E := E') u p (turn v) = structureAt J₁' (u p) (curveDeriv u p v)) :
    IsCurveEquiv J₁' i' closes' u J₁ i closes (φ ∘ u) fun p => h.tangentEquiv (u p) where
  isSmoothAlong_iff w := contMDiff_mfderiv_field_iff h.isLocalDiffeomorph hu.continuous
  contMDiff_iff f := contMDiff_mfderiv_field_iff h.isLocalDiffeomorph
    (hu.continuous.comp (FiberBundle.continuous_proj _ _))
  curveDeriv_eq := h.curveDeriv_comp_eq hu
  structure_eq p e := (h₁ (u p) e).symm
  linearisedEquation_eq w hw p v := (mfderiv_linearisedEquation h.isLocalDiffeomorph.contMDiff hJ'
    hJ h₁ hu' hw p v).symm
  threefold_iff p e := by
    constructor
    · rintro ⟨m, hm, v, hv⟩
      obtain ⟨m', hm', rfl⟩ := h.exists_eq (u p) m hm.symm
      obtain ⟨v, rfl⟩ := ((h.isLocalDiffeomorph_threefold m').mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      refine ⟨m', hm', v, (h.tangentEquiv (u p)).injective (hv.trans ?_)⟩
      rw [← hm']
      exact (h.tangentEquiv_threefoldDeriv m' v).symm
    · rintro ⟨m', hm', v, rfl⟩
      refine ⟨ψ m', (h.comm m').symm.trans (congrArg φ hm'), mfderiv (𝓡 3) (𝓡 3) ψ m' v, ?_⟩
      rw [← hm', h.tangentEquiv_threefoldDeriv]
  exists_frame f' hf' := by
    refine ⟨h.frames.comp f', fun p => (h.comm _).symm.trans (congrArg φ (hf' p)), fun p k => ?_,
      fun γ => (h.closes_iff _).1⟩
    rw [← hf' p]
    exact h.frameVector_frames _ k
  exists_frame_symm f hf := by
    have h2 (p) : f p ∈ range h.frames := by
      obtain ⟨m, -, hm⟩ := h.exists_eq (u p) _ (hf p).symm
      exact OrientedFrameBundle.mem_range_push h.preserves (h.contMDiff.of_le (by simp)) _ ⟨m, hm⟩
    choose f' hf' using h2
    have h3 : IsEmbedding h.frames := OrientedFrameBundle.isEmbedding_push h.preserves
      (h.contMDiff.of_le (by simp)) h.isEmbedding
    have h4 (p) : i' (f' p).1.1 = u p := h.injective ((h.comm _).trans
      ((congrArg (fun F : OrientedFrameBundle o => i F.1.1) (hf' p)).trans (hf p)))
    refine ⟨⟨f', h3.continuous_iff.2 (f.continuous.congr fun p => (hf' p).symm)⟩, h4,
      fun p k => ?_, fun γ hγ => (h.closes_iff _).2 ?_⟩
    · rw [← h4 p, ← hf' p]
      exact h.frameVector_frames _ k
    · exact (congrArg closes (ContinuousMap.ext fun z => hf' (γ z))).mpr hγ

/-- **Curves in an open part** have the same sign in the whole manifold. -/
theorem hasSignFor_comp_iff (hJ' : IsAlmostComplexStructure J₁') (hJ : IsAlmostComplexStructure J₁)
    (h₁ : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J₁' x v) =
      J₁ (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) {ε : ℤˣ} :
    HasSignFor J₁ i closes (φ ∘ u) ε ↔ HasSignFor J₁' i' closes' u ε := by
  refine ⟨fun hs => ?_, fun hs => (h.isCurveEquiv hJ' hJ h₁ hs.contMDiff hs.1).hasSignFor_iff.2 hs⟩
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u := (h.isLocalDiffeomorph.contMDiff_comp_iff_left
    (h.isOpenEmbedding.continuous_iff.2 hs.contMDiff.continuous)).1 hs.contMDiff
  refine (h.isCurveEquiv hJ' hJ h₁ hu fun p v =>
    (h.tangentEquiv (u p)).injective ?_).hasSignFor_iff.1 hs
  rw [← h.curveDeriv_comp_eq hu, hs.1, h.curveDeriv_comp_eq hu]
  exact (h₁ (u p) _).symm

end IsOpenPart

end BareCurves
