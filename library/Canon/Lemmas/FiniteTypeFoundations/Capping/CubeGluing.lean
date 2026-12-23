/-
A cobordism between discs capped with a ball is glued to the cube along the model sphere.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamGluing
import Canon.Lemmas.Topology.RadialExtension

/-!
# Capping as gluing to the cube

The boundary of a cobordism from `F_0` to `F_0` is parametrised by the frontier of the cube, a
two-sphere.  As homeomorphisms of the sphere extend over the ball, a capped cobordism is glued to
the cube along this parametrisation, so that the results on gluing along a seam apply to it.

## Main results

* `FiniteTypeFoundations.Cobordism.isSeamSide_param_zero`: the boundary is a seam.
* `FiniteTypeFoundations.Cobordism.exists_isSeamGluing_of_capping`: a capping is a gluing to the
  cube.
* `FiniteTypeFoundations.exists_ball_of_isSeamGluing`: a gluing to the cube has a capping ball.
-/

open Set Topology TopManifold Metric
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

/-- Two embeddings with the same range differ by a homeomorphism of their sources. -/
theorem exists_homeomorph_of_isEmbedding_range_eq {X Y P : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace P] {u : X → P} {v : Y → P} (hu : IsEmbedding u)
    (hv : IsEmbedding v)
    (hr : range u = range v) : ∃ e : X ≃ₜ Y, ∀ x, v (e x) = u x :=
  ⟨(hu.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hv.toHomeomorph.symm, fun _ =>
    congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply _)⟩

/-- An ambient homeomorphism takes the cube to the ball and the model sphere to the unit
sphere. -/
theorem exists_homeomorph_cube_to_ball :
    ∃ H : Space ≃ₜ Space, (∀ x, x ∈ standardCube ↔ H x ∈ closedBall (0 : Space) 1) ∧
      ∀ x, x ∈ modelSurface 0 0 ↔ H x ∈ sphere (0 : Space) 1 := by
  obtain ⟨h, -, hball, hsph⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_standardCube nonempty_interior_standardCube isBounded_standardCube
  rw [isClosed_standardCube.closure_eq] at hball
  have hfr : modelSurface 0 0 = frontier standardCube := by
    ext x
    rw [isClosed_standardCube.frontier_eq, interior_standardCube]
    exact mem_modelSurface_zero
  refine ⟨h, fun x => ?_, fun x => ?_⟩
  · rw [← hball, h.injective.mem_set_image]
  · rw [hfr, ← hsph, h.injective.mem_set_image]

/-- The model surface of genus zero is a closed surface. -/
theorem isTopologicalManifold_modelSurface_zero :
    IsTopologicalManifold 2 (modelSurface 0 0) ∧ boundary 2 (modelSurface 0 0) = ∅ := by
  obtain ⟨H, -, hs⟩ := exists_homeomorph_cube_to_ball
  let s : modelSurface 0 0 ≃ₜ sphere (0 : Space) 1 := H.subtype hs
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨IsTopologicalManifold.of_chartedSpace_euclideanSpace.of_homeomorph s.symm, ?_⟩
  rw [← preimage_boundary s, boundary_eq_empty_of_forall_exists_chart fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩, preimage_empty]

/-- The model surface of genus zero is path connected. -/
theorem pathConnectedSpace_modelSurface_zero : PathConnectedSpace (modelSurface 0 0) := by
  obtain ⟨H, -, hs⟩ := exists_homeomorph_cube_to_ball
  let s : modelSurface 0 0 ≃ₜ sphere (0 : Space) 1 := H.subtype hs
  have : PathConnectedSpace (sphere (0 : Space) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact s.symm.surjective.pathConnectedSpace s.symm.continuous

/-- **The boundary of a cobordism between discs is a seam**: a closed surface. -/
theorem Cobordism.isSeamSide_param_zero (M : Cobordism 0 0) : IsSeamSide M.param where
  isTopologicalManifold_surface := isTopologicalManifold_modelSurface_zero.1
  compactSpace_surface := by
    have := M.compactSpace
    have := M.isTopologicalManifold.t2Space
    have hr : IsClosed (range M.param) :=
      M.range_param.symm ▸ M.isTopologicalManifold.isClosed_boundary
    exact (IsClosedEmbedding.mk M.isEmbedding_param hr).compactSpace
  isTopologicalManifold := M.isTopologicalManifold
  compactSpace := M.compactSpace
  isEmbedding := M.isEmbedding_param
  range_subset := M.range_param.subset
  exists_outerCollar := by
    have he : IsEmpty (boundary 2 (modelSurface 0 0)) :=
      isEmpty_coe_sort.2 isTopologicalManifold_modelSurface_zero.2
    exact ⟨⟨fun p => he.elim p.1, continuous_of_discreteTopology⟩, fun p => he.elim p.1,
      fun _ ⟨p, _⟩ => he.elim p.1, fun y => he.elim y, fun p => he.elim p.1⟩

/-- A space glued from `M` and the cube along the parametrisations has a capping ball. -/
theorem exists_ball_of_isSeamGluing {M : Cobordism 0 0} {P : Type} [TopologicalSpace P]
    {i : C(M.carrier, P)} {J : C(standardCube, P)} (h : IsSeamGluing M.param cubeParam i J) :
    ∃ j : C(closedBall (0 : Space) 1, P), IsEmbedding i ∧ IsEmbedding j ∧
      range i ∪ range j = univ ∧ range i ∩ range j = i '' range M.param ∧
      range i ∩ range j = j '' {x | ‖(x : Space)‖ = 1} := by
  obtain ⟨H, hc, hs⟩ := exists_homeomorph_cube_to_ball
  let b : standardCube ≃ₜ closedBall (0 : Space) 1 := H.subtype hc
  have hrj : range (J ∘ b.symm) = range J := b.symm.surjective.range_comp J
  have hsplit : range i ∩ range J = i '' range M.param := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, rfl⟩, v, hv⟩
      obtain ⟨x, rfl, -⟩ := h.meet u v hv.symm
      exact ⟨_, mem_range_self x, rfl⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨mem_range_self _, cubeParam x, (h.glue x).symm⟩
  refine ⟨J.comp ⟨b.symm, b.symm.continuous⟩, h.isClosedEmbedding_left.isEmbedding,
    h.isClosedEmbedding_right.isEmbedding.comp b.symm.isEmbedding, ?_, ?_, ?_⟩
  · show range i ∪ range (J ∘ b.symm) = univ
    rw [hrj, h.range_union]
  · show range i ∩ range (J ∘ b.symm) = _
    rw [hrj, hsplit]
  · show range i ∩ range (J ∘ b.symm) = (J ∘ b.symm) '' _
    rw [hrj, hsplit]
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨b (cubeParam x), mem_sphere_zero_iff_norm.1 ((hs x).1 x.2), ?_⟩
      show J (b.symm (b (cubeParam x))) = _
      rw [b.symm_apply_apply, h.glue x]
    · rintro ⟨y, hy, rfl⟩
      have hm : H.symm (y : Space) ∈ modelSurface 0 0 := by
        rw [hs, H.apply_symm_apply, mem_sphere_zero_iff_norm]
        exact hy
      exact ⟨_, mem_range_self ⟨_, hm⟩, h.glue _⟩

/-- **A capping is a gluing to the cube** along the parametrisation of the boundary: the
homeomorphism between the two spheres extends over the ball. -/
theorem Cobordism.exists_isSeamGluing_of_capping (M : Cobordism 0 0) {P : Type}
    [TopologicalSpace P] [T2Space P] {i : C(M.carrier, P)} {j : C(closedBall (0 : Space) 1, P)}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hu : range i ∪ range j = univ)
    (hb : range i ∩ range j = i '' range M.param)
    (hsp : range i ∩ range j = j '' {x | ‖(x : Space)‖ = 1}) :
    ∃ J : C(standardCube, P), IsSeamGluing M.param cubeParam i J := by
  obtain ⟨H, hc, hs⟩ := exists_homeomorph_cube_to_ball
  let b : standardCube ≃ₜ closedBall (0 : Space) 1 := H.subtype hc
  let s : modelSurface 0 0 ≃ₜ sphere (0 : Space) 1 := H.subtype hs
  -- the two parametrisations of the common sphere
  let v : sphere (0 : Space) 1 → P := fun y => j (inclusion sphere_subset_closedBall y)
  have hue : IsEmbedding (i ∘ M.param) := hi.comp M.isEmbedding_param
  have hve : IsEmbedding v := hj.comp (IsEmbedding.inclusion sphere_subset_closedBall)
  have hr : range (i ∘ M.param) = range v := by
    rw [range_comp, ← hb, hsp]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : Space) ∈ sphere (0 : Space) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact hy
      exact ⟨⟨y, hy'⟩, congrArg j (Subtype.ext rfl)⟩
    · rintro ⟨y, rfl⟩
      refine ⟨inclusion sphere_subset_closedBall y, ?_, rfl⟩
      rw [mem_ofPred_eq, coe_inclusion]
      exact mem_sphere_zero_iff_norm.1 y.2
  obtain ⟨e, he⟩ := exists_homeomorph_of_isEmbedding_range_eq hue hve hr
  let k : sphere (0 : Space) 1 ≃ₜ sphere (0 : Space) 1 := s.symm.trans e
  have hk : ∀ x, v (k (s x)) = i (M.param x) := fun x => by
    show v (e (s.symm (s x))) = _
    rw [s.symm_apply_apply]
    exact he x
  let Φ : standardCube ≃ₜ closedBall (0 : Space) 1 :=
    b.trans (Homeomorph.radialExtensionClosedBall k)
  have hΦ : ∀ x, Φ (cubeParam x) = inclusion sphere_subset_closedBall (k (s x)) := fun x =>
    Subtype.ext (Homeomorph.radialExtension_of_mem_sphere k (s x))
  have hJ : ∀ x, j (Φ (cubeParam x)) = i (M.param x) := fun x => by rw [hΦ]; exact hk x
  refine ⟨j.comp ⟨Φ, Φ.continuous⟩, M.isSeamSide_param_zero, cubeCobordism.isSeamSide_param_zero,
    inferInstance, hi.injective, hj.injective.comp Φ.injective, ?_, fun x => (hJ x).symm,
    fun u w e => ?_⟩
  · rw [show range (j.comp ⟨Φ, Φ.continuous⟩) = range j from Φ.surjective.range_comp j]
    exact hu
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hb.subset ⟨mem_range_self u, Φ w, e.symm⟩
    refine ⟨x, (hi.injective hx).symm, Φ.injective (hj.injective ?_)⟩
    exact (e.symm.trans hx.symm).trans (hJ x).symm

end FiniteTypeFoundations

end
