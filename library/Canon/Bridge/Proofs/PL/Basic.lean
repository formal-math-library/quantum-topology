import Canon.PL.Groupoid
import Canon.PL.Map
import Canon.Other.Proofs.Manifold.PL.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Piecewise-linear manifolds and maps in the two parts of the library

`PL.plGroupoid`, `PL.IsPLManifold` and `PL.IsPLMap` compared with `Canon.plGroupoid`,
`Canon.IsPLManifold` and `Canon.IsPLMapOn`, and the standard ball and sphere compared with the
cube and its frontier.

## Main results

* `PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt`: the two notions of a piecewise-linear
  function on a set agree.
* `PL.plGroupoid_eq`: the two groupoids are equal.
* `PL.IsPLManifold.toOther`: a piecewise-linear manifold is one in the sense of the other part of the library.
* `PL.isPLMap_domRestrict`: a piecewise-linear map on a set restricts to a `PL.IsPLMap`.
-/

open Set Filter Topology
open scoped Manifold

namespace PL

section Selection

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An affine selection near a point of a set is a selection among finitely many continuous affine
maps near that point within the set. -/
theorem isAffineSelectionAt_val_iff {s : Set V} (f : V → W) (p : s) :
    IsAffineSelectionAt (Subtype.val : s → V) (fun q : s => f q) p ↔
      ∃ U ∈ 𝓝[s] (p : V), ∃ A : Set (V →ᴬ[ℝ] W),
        A.Finite ∧ ∀ y ∈ U, ∃ g ∈ A, f y = g y := by
  classical
  constructor
  · rintro ⟨u, hu, A, hA⟩
    refine ⟨Subtype.val '' u, ?_,
      (fun a => (⟨a, a.continuous_of_finiteDimensional⟩ : V →ᴬ[ℝ] W)) ''
        (A : Set (V →ᵃ[ℝ] W)),
      A.finite_toSet.image _, ?_⟩
    · rw [← map_nhds_subtype_val p]
      exact image_mem_map hu
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hya⟩ := hA y hy
      exact ⟨_, mem_image_of_mem _ ha, hya⟩
  · rintro ⟨U, hU, A, hA, hUA⟩
    refine ⟨Subtype.val ⁻¹' U, preimage_coe_mem_nhds_subtype.2 hU,
      hA.toFinset.image ContinuousAffineMap.toAffineMap, fun y hy => ?_⟩
    obtain ⟨g, hg, hyg⟩ := hUA y hy
    exact ⟨g.toAffineMap, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 hg), hyg⟩

/-- A function is piecewise affine on a set in the sense of the other part of the library exactly when it is
continuous there and an affine selection at each point of the set. -/
theorem isPiecewiseAffineOn_iff_forall_isAffineSelectionAt {s : Set V} (f : V → W) :
    Canon.IsPiecewiseAffineOn f s ↔ ContinuousOn f s ∧
      ∀ p : s, IsAffineSelectionAt (Subtype.val : s → V) (fun q : s => f q) p := by
  simp only [Canon.IsPiecewiseAffineOn, isAffineSelectionAt_val_iff, Subtype.forall]

end Selection

section Groupoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A local homeomorphism of the model is an affine selection at each point of its source exactly
when its expression in the vector space is piecewise affine on the image of the source. -/
theorem isPiecewiseAffineOn_model_iff (e : OpenPartialHomeomorph H H) :
    Canon.IsPiecewiseAffineOn (I ∘ e ∘ I.symm) (I.symm ⁻¹' e.source ∩ range I) ↔
      ∀ x ∈ e.source, IsAffineSelectionAt I (I ∘ e) x := by
  classical
  constructor
  · rintro ⟨-, h⟩ x hx
    obtain ⟨U, hU, A, hA, hUA⟩ := h (I x) ⟨by simpa using hx, mem_range_self x⟩
    refine ⟨I ⁻¹' U ∩ e.source, inter_mem ?_ (e.open_source.mem_nhds hx),
      hA.toFinset.image ContinuousAffineMap.toAffineMap, fun y hy => ?_⟩
    · have hsrc : I.symm ⁻¹' e.source ∈ 𝓝[range I] (I x) := mem_nhdsWithin_of_mem_nhds
        ((e.open_source.preimage I.continuous_symm).mem_nhds (by simpa using hx))
      rw [inter_comm, nhdsWithin_inter_of_mem' hsrc] at hU
      rw [← I.map_nhds_eq] at hU
      exact hU
    · obtain ⟨g, hg, hyg⟩ := hUA (I y) hy.1
      exact ⟨g.toAffineMap, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 hg),
        by simpa using hyg⟩
  · intro h
    refine ⟨(I.continuous.comp_continuousOn e.continuousOn).comp I.continuous_symm.continuousOn
      fun z hz => hz.1, ?_⟩
    rintro _ ⟨hx, x, rfl⟩
    obtain ⟨u, hu, A, hA⟩ := h x (by simpa using hx)
    refine ⟨I '' u, ?_,
      (fun a => (⟨a, a.continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] E)) ''
        (A : Set (E →ᵃ[ℝ] E)),
      A.finite_toSet.image _, ?_⟩
    · exact nhdsWithin_mono _ inter_subset_right (I.image_mem_nhdsWithin hu)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hya⟩ := hA y hy
      exact ⟨_, mem_image_of_mem _ ha, by simpa using hya⟩

/-- The piecewise-linear groupoid is that of the other part of the library. -/
theorem plGroupoid_eq (I : ModelWithCorners ℝ E H) : plGroupoid I = Canon.plGroupoid I := by
  refine le_antisymm ?_ ?_ <;> intro e he
  · exact mem_groupoid_of_pregroupoid.2 ⟨(isPiecewiseAffineOn_model_iff e).2 he.1,
      (isPiecewiseAffineOn_model_iff e.symm).2 he.2⟩
  · have he' := mem_groupoid_of_pregroupoid.1 he
    exact ⟨(isPiecewiseAffineOn_model_iff e).1 he'.1,
      (isPiecewiseAffineOn_model_iff e.symm).1 he'.2⟩

/-- A Hausdorff, second countable piecewise-linear manifold is a piecewise-linear manifold in the
sense of the other part of the library. -/
theorem IsPLManifold.toOther {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] [IsPLManifold I M] : Canon.IsPLManifold I M :=
  haveI : HasGroupoid M (Canon.plGroupoid I) :=
    plGroupoid_eq I ▸ (inferInstance : HasGroupoid M (plGroupoid I))
  {}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
/-- A piecewise-linear map on a set, in the sense of the other part of the library, restricts to a
piecewise-linear map on that set. -/
theorem isPLMap_domRestrict [HasGroupoid M (plGroupoid I)] {f : V → M} {P : Set V}
    (hf : Canon.IsPLMapOn I f P) : IsPLMap I (P.domRestrict f) := by
  have hc : Continuous fun q : P => f q := continuousOn_iff_continuous_domRestrict.1 hf.1
  refine ⟨hc, fun e he p hp => ?_⟩
  set c := chartAt H (f p) with hcdef
  obtain ⟨U, hU, A, hA, hUA⟩ := (hf.2 p p.2).2 p ⟨p.2, mem_chart_source H (f p)⟩
  have hsrc : f ⁻¹' c.source ∈ 𝓝[P] (p : V) :=
    (hf.1 p p.2).preimage_mem_nhdsWithin (c.open_source.mem_nhds (mem_chart_source H (f p)))
  have hU' : U ∈ 𝓝[P] (p : V) := by
    rwa [nhdsWithin_inter_of_mem' hsrc] at hU
  have hsel : IsAffineSelectionAt (Subtype.val : P → V)
      (fun q : P => extChartAt I (f p) (f q)) p :=
    (isAffineSelectionAt_val_iff (fun v => extChartAt I (f p) (f v)) p).2
      ⟨U, hU', A, hA, hUA⟩
  have hmem : c.symm ≫ₕ e ∈ plGroupoid I :=
    StructureGroupoid.compatible_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas _ (f p)) he
  have hcp : c (f p) ∈ (c.symm ≫ₕ e).source := by
    refine ⟨c.map_source (mem_chart_source H (f p)), ?_⟩
    simpa [c.left_inv (mem_chart_source H (f p))] using hp
  have hcc : ContinuousAt (fun q : P => c (f q)) p :=
    ContinuousAt.comp (g := c) (f := fun q : P => f q) (x := p)
      (c.continuousAt (mem_chart_source H (f p))) hc.continuousAt
  have hcomp := IsAffineSelectionAt.comp (f' := fun q : P => c (f q)) (hmem.1 _ hcp) hsel hcc
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source H (f p)))] with q hq
  simp only [Function.comp_apply, Set.domRestrict_apply, OpenPartialHomeomorph.trans_apply]
  exact congrArg (fun z => I (e z)) (c.left_inv hq).symm

end Groupoid

section Cube

/-- The standard ball of the other part of the library is the cube of side two. -/
theorem plBall_eq_Icc (n : ℕ) : Canon.plBall n = Icc (-1 : Fin n → ℝ) 1 := by
  ext x
  simp [Canon.plBall, abs_le, Pi.le_def, forall_and]

/-- The standard sphere of the other part of the library is the frontier of the cube of side two. -/
theorem plSphere_eq_frontier (n : ℕ) :
    Canon.plSphere n = frontier (Icc (-1 : Fin (n + 1) → ℝ) 1) := by
  rw [← plBall_eq_Icc, Canon.plBall_eq_closedBall, Canon.plSphere_eq_sphere,
    frontier_closedBall _ one_ne_zero]

end Cube

end PL
