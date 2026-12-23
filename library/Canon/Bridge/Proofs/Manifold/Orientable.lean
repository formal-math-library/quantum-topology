/-
Orientable smooth manifolds are orientable topological manifolds in the sense of the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.SeifertFibred
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation

/-!
# Orientable manifolds in the two parts of the library

`Canon.IsOrientableManifold` asks for an atlas of the interior whose changes of charts have local
degree one.  A smooth orientation of a manifold, with boundary or without, gives one.

## Main results

* `Bridge.exists_degreeOneAtlas`: the oriented atlas of the interior, for any model with corners
  on Euclidean space.
* `Bridge.isOrientableManifold_of_isOrientableB_halfSpace`: orientable manifolds with boundary.
* `Bridge.isOrientableManifold_of_isOrientableB`: orientable manifolds without boundary.
-/

open Filter Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The preferred extended chart at a point, cut down to where its values are interior to its
target: a chart into Euclidean space. -/
def interiorChart (x : M) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) where
  toPartialEquiv :=
    { toFun := extChartAt I x
      invFun := (extChartAt I x).symm
      source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (extChartAt I x).target
      target := interior (extChartAt I x).target
      map_source' := fun _ hy => hy.2
      map_target' := fun v hv => ⟨(extChartAt I x).map_target (interior_subset hv), by
        rw [mem_preimage, (extChartAt I x).right_inv (interior_subset hv)]; exact hv⟩
      left_inv' := fun _ hy => (extChartAt I x).left_inv hy.1
      right_inv' := fun _ hv => (extChartAt I x).right_inv (interior_subset hv) }
  open_source := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono interior_subset

/-- A smooth orientation gives charts at all interior points whose changes have local degree
one. -/
theorem exists_degreeOneAtlas [NeZero n] [IsManifold I 1 M] (o : Manifold.Orientation I M) :
    ∃ A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      (∀ x, I.IsInteriorPoint x → ∃ e ∈ A, x ∈ e.source) ∧
      ∀ e ∈ A, ∀ e' ∈ A, ∀ z ∈ e.source ∩ e'.source,
        Canon.IsOrientationPreservingAt (e' ∘ e.symm) (e z) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨∅, fun x => isEmptyElim x, by simp⟩
  let o' := o.toOther
  let std := o'.orient (Classical.arbitrary M)
  choose L hL using fun x => Canon.exists_preservesOrientation (o'.orient x) std
  have hW (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, Canon.PreservesOrientation
      (tangentCoordChange I y x y).toLinearMap (o'.orient y) (o'.orient x) := by
    obtain ⟨W, hWsub, hWo, hxW⟩ := _root_.mem_nhds_iff.1 (o'.eventually_preserves x)
    exact ⟨W, hWo, hxW, fun y hy => hWsub hy⟩
  choose W hWo hxW hWp using hW
  let c := fun x : M => ((interiorChart I x).restrOpen (W x) (hWo x)).trans
    (L x).toHomeomorph.toOpenPartialHomeomorph
  refine ⟨range c, fun x hx => ⟨c x, mem_range_self x, ?_⟩, ?_⟩
  · refine ⟨⟨⟨mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.1 hx⟩, hxW x⟩,
      mem_univ _⟩
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ z ⟨hz, hz'⟩
  obtain ⟨⟨⟨hsx, hzi⟩, hzW⟩, -⟩ := hz
  obtain ⟨⟨⟨hsx', hzi'⟩, hzW'⟩, -⟩ := hz'
  have hrange : range I ∈ 𝓝 (extChartAt I x z) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hzi)
      (interior_subset.trans (extChartAt_target_subset_range x))
  have hT : HasFDerivAt ((extChartAt I x') ∘ (extChartAt I x).symm)
      (tangentCoordChange I x x' z) (extChartAt I x z) :=
    (hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hsx, hsx'⟩).hasFDerivAt hrange
  have hTo : Canon.PreservesOrientation (tangentCoordChange I x x' z).toLinearMap
      (o'.orient x) (o'.orient x') := by
    refine (hWp x z hzW).of_comp_right ?_
    convert hWp x' z hzW' using 1
    refine LinearMap.ext fun v => ?_
    exact tangentCoordChange_comp (I := I) (w := z) (x := x) (y := x') (z := z) (v := v)
      ⟨⟨mem_extChartAt_source z, hsx⟩, hsx'⟩
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((L x' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (tangentCoordChange I x x' z)).comp
      ((L x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hD : Canon.PreservesOrientation D.toLinearMap std std :=
    ((hL x).symm (B := (L x).symm.toLinearEquiv.toLinearMap)
      fun y => (L x).apply_symm_apply y).comp (hTo.comp (hL x'))
  let D' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective D.toLinearMap hD.bijective).toContinuousLinearEquiv
  have hDD : (D' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = D := by
    ext v; rfl
  have hpt : extChartAt I x z = (L x).symm (c x z) :=
    ((L x).symm_apply_apply (extChartAt I x z)).symm
  have hzc : z ∈ (c x).source := ⟨⟨⟨hsx, hzi⟩, hzW⟩, mem_univ _⟩
  have hzc' : z ∈ (c x').source := ⟨⟨⟨hsx', hzi'⟩, hzW'⟩, mem_univ _⟩
  have hsrc : c x z ∈ ((c x).symm.trans (c x')).source := by
    refine ⟨(c x).map_source hzc, ?_⟩
    change (c x).symm (c x z) ∈ (c x').source
    rwa [(c x).left_inv hzc]
  refine (Canon.isOrientationPreservingAt_iff_det_pos (L := D') ?_
    (Canon.OpenPartialHomeomorph.eventually_continuousAt _ hsrc)).2
    (hDD.symm ▸ (Canon.preservesOrientation_self_iff_det_pos _ _).1 hD)
  rw [hDD]
  have h1 : HasFDerivAt (L x' ∘ (extChartAt I x' ∘ (extChartAt I x).symm))
      ((L x' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (tangentCoordChange I x x' z)) ((L x).symm (c x z)) :=
    hpt ▸ (L x').hasFDerivAt.comp _ hT
  exact (h1.comp (c x z) (L x).symm.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun v => rfl)

variable [NeZero n]

/-- An orientable manifold with boundary is an orientable topological manifold. -/
theorem isOrientableManifold_of_isOrientableB_halfSpace {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) 1 M] (h : Manifold.IsOrientableB (𝓡∂ n) M) :
    Canon.IsOrientableManifold n M := by
  obtain ⟨o⟩ := h
  obtain ⟨A, hA, hA'⟩ := exists_degreeOneAtlas (𝓡∂ n) o
  refine ⟨⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩, A,
    fun x hx => hA x ?_, hA'⟩
  rwa [TopManifold.other_manifoldInterior_eq_modelInterior] at hx

/-- An orientable manifold without boundary is an orientable topological manifold. -/
theorem isOrientableManifold_of_isOrientableB {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    (h : Manifold.IsOrientableB (𝓡 n) M) : Canon.IsOrientableManifold n M :=
  let ⟨o⟩ := h
  Canon.isOrientableManifold_of_manifoldOrientation o.toOther

end Bridge
