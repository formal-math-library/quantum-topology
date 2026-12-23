/-
Tests for punctured surfaces: the sphere with points removed, compact surfaces, the empty
surface, two spheres, the plane without a row of points.
-/
import Canon.FactorizationHomology.PuncturedSurface
import Canon.FactorizationHomology.Surface.Sanity
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.FactorizationHomology.InfinitelyPunctured
import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transverse
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.Punctured
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for punctured surfaces

* a compact connected oriented surface without boundary, with the points of a nonempty finite
  set removed, is a punctured surface (`isPunctured_restrict_compl`); in particular the sphere
  with finitely many points removed, at least one, is one (`isPunctured_sphere_compl`), and so
  is the torus `ℝ² / ℤ²` with such points removed, a punctured surface of genus one
  (`isPunctured_torus_compl`, `isPunctured_puncturedTorus`);
* a punctured surface is not compact (`IsPunctured.not_compactSpace`), so that the sphere is
  not a punctured surface (`not_isPunctured_sphere`) and neither is the torus
  (`not_isPunctured_torus`); it is not empty (`IsPunctured.nonempty`)
  and it has no boundary (`IsPunctured.boundarylessManifold`);
* a punctured surface is connected (`IsPunctured.connectedSpace`): removing finitely many
  points from a connected surface without boundary leaves it connected; so the disjoint union
  of two spheres with one point removed, which is not connected, is not a punctured surface
  (`not_isPunctured_twoSpheres_compl`), although it is a compact surface without boundary
  with a point removed;
* finite type: a punctured surface has finitely many ends (`IsPunctured.exists_finite_ends`):
  for some `n` there are, outside every compact subset, `n` preconnected subsets whose union
  has a compact complement; so the plane without the points `(k, 0)`, `k = 0, 1, 2, …`, which
  has infinitely many ends, is not a punctured surface (`not_isPunctured_rowPuncturedCompl`),
  although it meets every other condition (`exists_orientedEmbedding_rowPuncturedCompl`): it
  is a connected surface without boundary with a point removed, but that surface, the plane
  without the points `(k, 0)`, `k ≥ 1`, is not compact;
* a punctured surface is second countable (`IsPunctured.secondCountableTopology`), so its set
  of points is small in every universe (`IsPunctured.small`): it is among the surfaces at
  which factorization homology is asked to be the colimit over the disks;
* a surface isomorphic to a punctured surface is a punctured surface (`IsPunctured.of_iso`).
* there are punctured surfaces in every universe (`exists_isPunctured`): the unit sphere of the
  space `ℝ³` with coordinates indexed in the universe `u` is a compact connected oriented
  surface of that universe, and with finitely many points removed, at least one, it is a
  punctured surface (`isPunctured_sphereOfUniverse_compl`).
* the plane `ℝ²`, with its standard orientation, is a punctured surface (`isPunctured_plane`):
  the inverse of the stereographic projection embeds it in the sphere with image the complement
  of one point, and it preserves the orientations for one of the two orientations of the
  sphere.
* the link with the topological notion `Surface.IsPuncturedSurface` of `Canon.Surface.Punctured`,
  which records the genus and the number of punctures and knows no orientation: the compact
  surface and the embedding of a punctured surface present it as a punctured surface in that
  sense, of the genus of the compact surface and with a positive number of punctures
  (`IsPunctured.exists_isPuncturedSurface`); for the sphere with the points of a nonempty finite
  set `F` removed the genus is zero and there are as many punctures as `F` has points
  (`isPunctured_and_isPuncturedSurface_sphere_compl`).
* the fundamental group of a punctured surface of genus `g` with `n` punctures is free on
  `2g + n - 1` generators; in genus zero: the sphere with one point removed is simply connected
  (`isPunctured_and_simplyConnectedSpace_sphere_compl_singleton`), and the fundamental group of
  the sphere with a point and the opposite point removed, an annulus, is infinite cyclic
  (`isPunctured_and_nonempty_fundamentalGroup_mulEquiv_sphere_compl_antipodalPair`).
-/

namespace FactorizationHomology

namespace Surface

open scoped Manifold ContDiff

open CategoryTheory Set

universe u v

section General

/-- A point of a surface without boundary is not an open subset of it. -/
theorem not_isOpen_singleton_of_boundaryless (N : Surface.{u} false)
    [BoundarylessManifold N.corners N] (x : N) : ¬ IsOpen ({x} : Set N) := by
  intro h1
  have h2 : IsOpen ((chartAt N.model x) '' {x}) :=
    (chartAt N.model x).isOpen_image_of_subset_source h1
      (by simp [mem_chart_source N.model x])
  have h3 : N.corners.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have h4 : IsOpen (N.corners.symm ⁻¹' ((chartAt N.model x) '' {x}) ∩
      interior (range N.corners)) :=
    (h2.preimage N.corners.continuous_symm).inter isOpen_interior
  have h5 : N.corners.symm ⁻¹' ((chartAt N.model x) '' {x}) ∩ interior (range N.corners) =
      {N.corners (chartAt N.model x x)} := by
    ext y
    simp only [image_singleton, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h, hy⟩
      rw [← h, N.corners.right_inv (interior_subset hy)]
    · rintro rfl
      exact ⟨N.corners.left_inv _, h3⟩
  rw [h5] at h4
  exact _root_.not_isOpen_singleton _ h4

/-- In a connected surface without boundary, the complement of a nonempty finite set is not
closed. -/
theorem not_isClosed_compl_finset (N : Surface.{u} false) [ConnectedSpace N]
    [BoundarylessManifold N.corners N] (F : Finset N) (hF : F.Nonempty) :
    ¬ IsClosed ((↑F : Set N)ᶜ) := by
  intro hc
  rcases isClopen_iff.1 ⟨hc, F.finite_toSet.isClosed.isOpen_compl⟩ with h | h
  · have hfin : Finite N := finite_univ_iff.1 (compl_empty_iff.1 h ▸ F.finite_toSet)
    obtain ⟨x⟩ := (inferInstance : Nonempty N)
    exact not_isOpen_singleton_of_boundaryless N x (isOpen_discrete _)
  · exact hF.ne_empty (by simpa using h)

/-- A compact connected oriented surface without boundary, with the points of a nonempty
finite set removed, is a punctured surface. -/
theorem isPunctured_restrict_compl (N : Surface.{u} false) [CompactSpace N] [ConnectedSpace N]
    [BoundarylessManifold N.corners N] (F : Finset N) (hF : F.Nonempty) :
    IsPunctured (N.restrict ⟨(↑F : Set N)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) :=
  ⟨N, F, N.ofRestrict _, inferInstance, inferInstance, inferInstance, hF,
    Subtype.range_coe (s := (↑F : Set N)ᶜ)⟩

/-- The image of a punctured surface in its compactification is not closed. -/
theorem IsPunctured.exists_not_isClosed_range {S : Surface.{u} false} (h : IsPunctured S) :
    ∃ (N : Surface.{u} false) (e : C(S, N)), ¬ IsClosed (Set.range e) := by
  obtain ⟨N, F, e, _, _, _, hF, he⟩ := h
  exact ⟨N, e.1, he ▸ not_isClosed_compl_finset N F hF⟩

/-- A punctured surface is not compact. -/
theorem IsPunctured.not_compactSpace {S : Surface.{u} false} (h : IsPunctured S) :
    ¬ CompactSpace S := by
  intro hS
  obtain ⟨N, e, he⟩ := h.exists_not_isClosed_range
  exact he (isCompact_range e.continuous).isClosed

/-- A punctured surface is not empty. -/
theorem IsPunctured.nonempty {S : Surface.{u} false} (h : IsPunctured S) : Nonempty S := by
  by_contra hS
  rw [not_nonempty_iff] at hS
  obtain ⟨N, e, he⟩ := h.exists_not_isClosed_range
  exact he (by rw [Set.range_eq_empty]; exact isClosed_empty)

/-- A punctured surface is connected: a connected surface without boundary stays connected
when finitely many points are removed. -/
theorem IsPunctured.connectedSpace {S : Surface.{u} false} (h : IsPunctured S) :
    ConnectedSpace S := by
  have hne := h.nonempty
  obtain ⟨N, F, e, _, _, _, -, he⟩ := h
  have h1 : IsPreconnected (e.1 '' univ) := by
    rw [image_univ, he]
    exact isPreconnected_compl_finset N F
  exact { isPreconnected_univ := (e.2.1.isOpenEmbedding.isInducing.isPreconnected_image).1 h1
          toNonempty := hne }

/-- A punctured surface has no boundary. -/
theorem IsPunctured.boundarylessManifold {S : Surface.{u} false} (h : IsPunctured S) :
    BoundarylessManifold S.corners S := by
  obtain ⟨N, F, e, _, _, hN, -, -⟩ := h
  refine ⟨fun x => ?_⟩
  by_contra hx
  have h1 : S.corners.IsBoundaryPoint x :=
    (S.corners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
  have h2 : N.corners.IsBoundaryPoint (e.1 x) := (e.2.1.isBoundaryPoint_iff x).2 h1
  exact (N.corners.isInteriorPoint_iff_not_isBoundaryPoint (e.1 x)).1
    BoundarylessManifold.isInteriorPoint h2

/-- Finite type. A punctured surface has finitely many ends: for some `n` there are, outside
every compact subset, `n` preconnected subsets whose union has a compact complement.  They are
small discs around the removed points, without their centres, and `n` is the number of these
points. -/
theorem IsPunctured.exists_finite_ends {S : Surface.{u} false} (h : IsPunctured S) :
    ∃ n : ℕ, ∀ K : Set S, IsCompact K → ∃ C : Fin n → Set S,
      (∀ i, IsPreconnected (C i)) ∧ (∀ i, Disjoint (C i) K) ∧ IsCompact (⋃ i, C i)ᶜ := by
  obtain ⟨N, F, e, _, _, _, -, he⟩ := h
  refine ⟨F.card, fun K hK => ?_⟩
  obtain ⟨C, hC, hCK, hcomp⟩ := exists_preconnected_of_range_eq_compl_finset N F
    e.2.1.isOpenEmbedding he hK
  refine ⟨fun i => C (F.equivFin.symm i), fun i => hC _, fun i => hCK _, ?_⟩
  rw [F.equivFin.symm.surjective.iUnion_comp C]
  exact hcomp

/-- A punctured surface is second countable: it is an open subset of a compact surface. -/
theorem IsPunctured.secondCountableTopology {S : Surface.{u} false} (h : IsPunctured S) :
    SecondCountableTopology S := by
  obtain ⟨N, F, e, _, _, _, -, -⟩ := h
  have : SecondCountableTopology N.model := N.corners.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact N.model N
  exact e.2.1.isOpenEmbedding.isEmbedding.secondCountableTopology

/-- The set of points of a punctured surface is small in every universe. -/
theorem IsPunctured.small {S : Surface.{u} false} (h : IsPunctured S) : Small.{v} S :=
  have := h.secondCountableTopology
  S.small_of_secondCountableTopology

/-- A surface isomorphic to a punctured surface is a punctured surface. -/
theorem IsPunctured.of_iso {S S' : Surface.{u} false} (i : S' ≅ S) (h : IsPunctured S) :
    IsPunctured S' := by
  obtain ⟨N, F, e, h1, h2, h3, hF, he⟩ := h
  refine ⟨N, F, i.hom ≫ (e : S ⟶ N), h1, h2, h3, hF, ?_⟩
  have hsurj : Function.Surjective (Hom.toContinuousMap i.hom) := fun y =>
    ⟨Hom.toContinuousMap i.inv y, by
      have h4 := congrArg (fun f : C(S, S) => f y)
        ((Hom.toContinuousMap_comp i.inv i.hom).symm.trans
          ((congrArg Hom.toContinuousMap i.inv_hom_id).trans (Hom.toContinuousMap_id S)))
      exact h4⟩
  have h5 : ((i.hom ≫ (e : S ⟶ N) : S' ⟶ N) : OrientedEmbedding S' N).1 =
      e.1.comp (Hom.toContinuousMap i.hom) :=
    Hom.toContinuousMap_comp i.hom (e : S ⟶ N)
  rw [h5, ContinuousMap.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ, he]

end General

section Sphere

/-- The unit sphere of the space `ℝ³`, as an oriented surface, with the orientation of the
boundary of the unit ball. -/
noncomputable def sphere : Surface.{0} false where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  model := EuclideanSpace ℝ (Fin 2)
  corners := 𝓡 2
  range_corners := ⟨∅, by simp⟩
  tangential := Manifold.sphereOrientation 2

instance compactSpace_sphere : CompactSpace sphere :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

instance boundarylessManifold_sphere : BoundarylessManifold sphere.corners sphere :=
  inferInstanceAs (BoundarylessManifold (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

instance connectedSpace_sphere : ConnectedSpace sphere :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)

/-- The sphere with the points of a nonempty finite set removed is a punctured surface. -/
theorem isPunctured_sphere_compl (F : Finset sphere) (hF : F.Nonempty) :
    IsPunctured (sphere.restrict ⟨(↑F : Set sphere)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) :=
  isPunctured_restrict_compl sphere F hF

/-- The sphere is not a punctured surface. -/
theorem not_isPunctured_sphere : ¬ IsPunctured sphere :=
  fun h => h.not_compactSpace inferInstance

end Sphere

section Torus

/-- The torus is connected. -/
theorem connectedSpace_torus : ConnectedSpace (torus false) :=
  (Manifold.FlatTorus.proj_surjective (d := 2)).connectedSpace Manifold.FlatTorus.continuous_proj

/-- The torus has no boundary. -/
theorem boundarylessManifold_torus : BoundarylessManifold (torus false).corners (torus false) :=
  inferInstanceAs (BoundarylessManifold (𝓡 2) (Manifold.FlatTorus 2))

/-- The torus with the points of a nonempty finite set removed is a punctured surface, of
genus one. -/
theorem isPunctured_torus_compl (F : Finset (torus false)) (hF : F.Nonempty) :
    IsPunctured ((torus false).restrict
      ⟨(↑F : Set (torus false))ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) :=
  haveI := compactSpace_torus false
  haveI := connectedSpace_torus
  haveI := boundarylessManifold_torus
  isPunctured_restrict_compl (torus false) F hF

/-- The punctured torus is a punctured surface. -/
theorem isPunctured_puncturedTorus (p : torus false) : IsPunctured (puncturedTorus false p) :=
  ⟨torus false, {p}, (torus false).ofRestrict _, compactSpace_torus false, connectedSpace_torus,
    boundarylessManifold_torus, Finset.singleton_nonempty p, by
      rw [Finset.coe_singleton]
      exact Subtype.range_coe (s := ({p}ᶜ : Set (torus false)))⟩

/-- The torus is not a punctured surface. -/
theorem not_isPunctured_torus : ¬ IsPunctured (torus false) :=
  fun h => h.not_compactSpace (compactSpace_torus false)

end Torus

section Universe

/-- The space `ℝ³` with its three coordinates indexed in the universe `u`. -/
abbrev Space3 : Type u := EuclideanSpace ℝ (ULift.{u} (Fin 3))

theorem finrank_space3 : Module.finrank ℝ Space3.{u} = 2 + 1 := by
  simp [Space3]

/-- The differential of the inclusion of the unit sphere of `Space3` is injective. -/
theorem injective_mfderiv_val_space3 [Fact (Module.finrank ℝ Space3.{u} = 2 + 1)]
    (x : Metric.sphere (0 : Space3.{u}) 1) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, Space3.{u})
      (Subtype.val : Metric.sphere (0 : Space3.{u}) 1 → Space3.{u}) x) := by
  convert! injective_mvfderiv_subtypeVal_sphere x

/-- A point of the unit sphere of `Space3` is not tangent to the sphere at that point. -/
theorem val_notMem_range_mfderiv_val_space3 [Fact (Module.finrank ℝ Space3.{u} = 2 + 1)]
    (x : Metric.sphere (0 : Space3.{u}) 1) :
    (x : Space3.{u}) ∉ Set.range (mfderiv (𝓡 2) 𝓘(ℝ, Space3.{u})
      (Subtype.val : Metric.sphere (0 : Space3.{u}) 1 → Space3.{u}) x) := by
  intro hx
  have h1 : (x : Space3.{u}) ∈ (mvfderiv (𝓡 2)
      (Subtype.val : Metric.sphere (0 : Space3.{u}) 1 → Space3.{u}) x).range := by
    convert! hx
  rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right] at h1
  have h2 : ‖(x : Space3.{u})‖ = 1 := by simp
  rw [real_inner_self_eq_norm_sq, h2] at h1
  norm_num at h1

/-- The unit sphere of the space `ℝ³` with coordinates indexed in the universe `u`, as an
oriented surface of the universe `u`, with the orientation of the boundary of the unit ball:
tangent vectors `v₁, v₂` at `x` are a positive basis when `x, v₁, v₂` have a positive
determinant in a fixed basis of the space. -/
noncomputable def sphereOfUniverse : Surface.{u} false :=
  haveI : Fact (Module.finrank ℝ Space3.{u} = 2 + 1) := ⟨finrank_space3⟩
  { carrier := Metric.sphere (0 : Space3.{u}) 1
    model := EuclideanSpace ℝ (Fin 2)
    corners := 𝓡 2
    range_corners := ⟨∅, by simp⟩
    tangential := Manifold.Orientation.ofTransverse
      (Module.finBasisOfFinrankEq ℝ Space3.{u} (by simp [Space3]))
      (ι := (Subtype.val : Metric.sphere (0 : Space3.{u}) 1 → Space3.{u}))
      contMDiff_coe_sphere
      (N := (Subtype.val : Metric.sphere (0 : Space3.{u}) 1 → Space3.{u}))
      continuous_subtype_val injective_mfderiv_val_space3 val_notMem_range_mfderiv_val_space3 }

instance compactSpace_sphereOfUniverse : CompactSpace sphereOfUniverse.{u} :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : Space3.{u}) 1))

instance connectedSpace_sphereOfUniverse : ConnectedSpace sphereOfUniverse.{u} :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_space3]
    norm_num) (0 : Space3.{u}) zero_le_one)

instance boundarylessManifold_sphereOfUniverse :
    BoundarylessManifold sphereOfUniverse.{u}.corners sphereOfUniverse.{u} :=
  haveI : Fact (Module.finrank ℝ Space3.{u} = 2 + 1) := ⟨finrank_space3⟩
  inferInstanceAs (BoundarylessManifold (𝓡 2) (Metric.sphere (0 : Space3.{u}) 1))

/-- In every universe the sphere with the points of a nonempty finite set removed is a
punctured surface. -/
theorem isPunctured_sphereOfUniverse_compl (F : Finset sphereOfUniverse.{u}) (hF : F.Nonempty) :
    IsPunctured (sphereOfUniverse.{u}.restrict
      ⟨(↑F : Set sphereOfUniverse.{u})ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) :=
  isPunctured_restrict_compl sphereOfUniverse F hF

/-- There are punctured surfaces in every universe. -/
theorem exists_isPunctured : ∃ S : Surface.{u} false, IsPunctured S := by
  obtain ⟨x⟩ := (inferInstance : Nonempty sphereOfUniverse.{u})
  exact ⟨_, isPunctured_sphereOfUniverse_compl {x} (Finset.singleton_nonempty x)⟩

end Universe

section Plane

theorem fact_finrank_space3 : Fact (Module.finrank ℝ Space3.{u} = 2 + 1) := ⟨finrank_space3⟩

attribute [local instance] fact_finrank_space3

/-- The plane, as a manifold, is diffeomorphic to the space `ℝ²`. -/
noncomputable def planeDiffeomorph :
    Diffeomorph (orthantCorners ∅) (𝓡 2) (ModelDisk.{u} (Orthant ∅))
      (EuclideanSpace ℝ (Fin 2)) ∞ where
  toFun := ModelDisk.toPlane
  invFun := ModelDisk.ofPlane
  left_inv := ModelDisk.ofPlane_toPlane
  right_inv := ModelDisk.toPlane_ofPlane
  contMDiff_toFun := ModelDisk.contMDiff_toPlane ∞
  contMDiff_invFun := ModelDisk.contMDiff_ofPlane ∞

/-- The inverse of the stereographic projection from the point `x₀` of the sphere, as a map
from the plane to the sphere. -/
noncomputable def planeToSphere (x₀ : Metric.sphere (0 : Space3.{u}) 1) :
    C(plane.{u} false, sphereOfUniverse.{u}) where
  toFun p := (stereographic' 2 x₀).symm (ModelDisk.toPlane p)
  continuous_toFun := by
    have h := (stereographic' 2 x₀).continuousOn_symm
    rw [stereographic'_target, continuousOn_univ] at h
    exact h.comp ModelDisk.continuous_toPlane

theorem range_planeToSphere (x₀ : Metric.sphere (0 : Space3.{u}) 1) :
    Set.range (planeToSphere x₀) = ({x₀}ᶜ : Set (Metric.sphere (0 : Space3.{u}) 1)) := by
  have h1 : Set.range (planeToSphere x₀) = (stereographic' 2 x₀).symm '' Set.univ := by
    rw [Set.image_univ]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨ModelDisk.toPlane p, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨ModelDisk.ofPlane q, rfl⟩
  rw [h1, ← stereographic'_target (n := 2) x₀, (stereographic' 2 x₀).symm_image_target_eq_source,
    stereographic'_source]

theorem isEmbedding_planeToSphere (x₀ : Metric.sphere (0 : Space3.{u}) 1) :
    IsEmbedding (plane.{u} false) sphereOfUniverse.{u} (planeToSphere x₀) := by
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · have h2 : ModelDisk.toPlane p = ModelDisk.toPlane q := by
      apply (stereographic' 2 x₀).symm.injOn (by simp) (by simp)
      exact h
    exact congrArg ModelDisk.ofPlane h2
  · have h1 : IsLocalDiffeomorphAt (orthantCorners ∅) (𝓡 2) ∞ (planeDiffeomorph.{u}) p :=
      planeDiffeomorph.isLocalDiffeomorph p
    have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (stereographic' 2 x₀).symm
        (planeDiffeomorph.{u} p) :=
      Manifold.isLocalDiffeomorphAt_chart_symm (Manifold.stereographic'_mem_maximalAtlas x₀)
        (by simp)
    exact IsLocalDiffeomorphAt.comp (𝓡 2) (Metric.sphere (0 : Space3.{u}) 1) h1 h2

/-- The unit sphere of `Space3` with the orientation opposite to that of `sphereOfUniverse`. -/
noncomputable def sphereOfUniverseReversed : Surface.{u} false :=
  { sphereOfUniverse.{u} with tangential := -sphereOfUniverse.{u}.orientation }

instance compactSpace_sphereOfUniverseReversed : CompactSpace sphereOfUniverseReversed.{u} :=
  compactSpace_sphereOfUniverse

instance connectedSpace_sphereOfUniverseReversed : ConnectedSpace sphereOfUniverseReversed.{u} :=
  connectedSpace_sphereOfUniverse

instance boundarylessManifold_sphereOfUniverseReversed :
    BoundarylessManifold sphereOfUniverseReversed.{u}.corners sphereOfUniverseReversed.{u} :=
  boundarylessManifold_sphereOfUniverse

/-- The plane is connected. -/
theorem connectedSpace_plane : ConnectedSpace (plane.{u} false) :=
  planeDiffeomorph.{u}.symm.toHomeomorph.surjective.connectedSpace
    planeDiffeomorph.{u}.symm.toHomeomorph.continuous

/-- The plane `ℝ²`, with its standard orientation, is a punctured surface: the inverse of the
stereographic projection embeds it in the sphere, with image the complement of one point, and
it preserves the orientations for one of the two orientations of the sphere. -/
theorem isPunctured_plane : IsPunctured (plane.{u} false) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty sphereOfUniverse.{u})
  have hemb := isEmbedding_planeToSphere x₀
  have hf : ContMDiff (plane.{u} false).corners sphereOfUniverse.{u}.corners 1
      (planeToSphere x₀) := hemb.2.contMDiff.of_le (by simp)
  have hf' : ∀ p, Function.Bijective
      (mfderiv (plane.{u} false).corners sphereOfUniverse.{u}.corners (planeToSphere x₀) p) :=
    fun p => (hemb.2 p).bijective_mfderiv (by simp)
  have hrange : Set.range (planeToSphere x₀) =
      ((({x₀} : Finset sphereOfUniverse.{u}) : Set sphereOfUniverse.{u}))ᶜ := by
    rw [Finset.coe_singleton]
    exact range_planeToSphere x₀
  have : ConnectedSpace (plane.{u} false) := connectedSpace_plane
  rcases Manifold.Orientation.eq_or_eq_neg (plane.{u} false).orientation
    (sphereOfUniverse.{u}.orientation.comap (planeToSphere x₀) hf hf') with h | h
  · refine ⟨sphereOfUniverse, {x₀}, ⟨planeToSphere x₀, hemb, ?_⟩, inferInstance, inferInstance,
      inferInstance, Finset.singleton_nonempty _, ?_⟩
    · exact (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h
    · exact hrange
  · refine ⟨sphereOfUniverseReversed, {x₀}, ⟨planeToSphere x₀, hemb, ?_⟩, inferInstance,
      inferInstance, inferInstance, Finset.singleton_nonempty _, ?_⟩
    · refine (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 ?_
      rw [h]
      exact (Manifold.Orientation.comap_neg _ _ hf hf').symm
    · exact hrange

end Plane

section Topological

/-- The compact surface and the embedding of a punctured surface present it as a punctured
surface in the topological sense of `Surface.IsPuncturedSurface`, of the genus of the compact
surface and with a positive number of punctures. -/
theorem IsPunctured.exists_isPuncturedSurface {S : Surface.{u} false} (h : IsPunctured S) :
    ∃ (N : Surface.{u} false) (e : C(S, N)) (p : ℕ), 0 < p ∧
      ∀ g : ℕ, _root_.Surface.IsOfType N g 0 0 → _root_.Surface.IsPuncturedSurface e g p := by
  obtain ⟨N, F, e, -, -, -, hF, he⟩ := h
  refine ⟨N, e.1, F.card, Finset.card_pos.2 hF, fun g hg => ⟨hg, e.2.1.isOpenEmbedding, ?_, ?_⟩⟩
  · rw [he, compl_compl]
    exact F.finite_toSet
  · rw [he, compl_compl, Set.ncard_coe_finset]

/-- The sphere with the points of a nonempty finite set `F` removed is a punctured surface, and
its inclusion into the sphere presents it as a punctured surface of genus zero with as many
punctures as `F` has points, in the topological sense of `Surface.IsPuncturedSurface`. -/
theorem isPunctured_and_isPuncturedSurface_sphere_compl (F : Finset sphere) (hF : F.Nonempty) :
    IsPunctured (sphere.restrict ⟨(↑F : Set sphere)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) ∧
      _root_.Surface.IsPuncturedSurface
        (Subtype.val : ((↑F : Set sphere)ᶜ : Set sphere) → sphere) 0 F.card := by
  have hr : (Set.range (Subtype.val : ((↑F : Set sphere)ᶜ : Set sphere) → sphere))ᶜ = ↑F := by
    rw [Subtype.range_coe, compl_compl]
  refine ⟨isPunctured_sphere_compl F hF, ?_, ?_, ?_, ?_⟩
  · exact _root_.Surface.isOfType_of_homeomorph_standard (S := sphere)
      (Homeomorph.setCongr _root_.Surface.standard_zero.symm)
  · exact F.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  · rw [hr]
    exact F.finite_toSet
  · rw [hr, Set.ncard_coe_finset]

end Topological

section FundamentalGroup

/-- The sphere with one point removed is a punctured surface of genus zero with one puncture,
and it is simply connected: its fundamental group is trivial, the free group on
`2g + n - 1 = 0` generators. -/
theorem isPunctured_and_simplyConnectedSpace_sphere_compl_singleton (x : sphere) :
    IsPunctured (sphere.restrict ⟨({x}ᶜ : Set sphere), isOpen_compl_singleton⟩) ∧
      SimplyConnectedSpace (sphere.restrict ⟨({x}ᶜ : Set sphere), isOpen_compl_singleton⟩) := by
  refine ⟨?_, ?_⟩
  · have h := isPunctured_sphere_compl {x} (Finset.singleton_nonempty x)
    simpa using h
  · exact @SimplyConnectedSpace.ofContractible _ _
      (Metric.contractibleSpace_sphere_compl_singleton
        (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- A point of the sphere and the opposite point. -/
noncomputable def antipodalPair (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Finset.cons v {-v} fun h => ne_neg_of_mem_unit_sphere ℝ v (Finset.mem_singleton.1 h)

theorem card_antipodalPair (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (antipodalPair v).card = 2 := by
  rw [antipodalPair, Finset.card_cons, Finset.card_singleton]

theorem coe_antipodalPair_compl (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((↑(antipodalPair v) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))ᶜ =
      {v}ᶜ ∩ {-v}ᶜ := by
  ext y
  simp [antipodalPair]

/-- The unit circle of the plane `ℝ²` is homeomorphic to the circle of complex numbers of
norm one. -/
noncomputable def sphereHomeomorphCircle :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
  Metric.sphereHomeomorphOfLinearIsometryEquiv Complex.orthonormalBasisOneI.repr.symm

/-- The sphere with a point and the opposite point removed, an annulus, is a punctured surface
of genus zero with two punctures, and its fundamental group is infinite cyclic: the free group
on `2g + n - 1 = 1` generator. -/
theorem isPunctured_and_nonempty_fundamentalGroup_mulEquiv_sphere_compl_antipodalPair
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (F : Finset sphere)
    (hF : F = antipodalPair v)
    (x : sphere.restrict ⟨(↑F : Set sphere)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) :
    IsPunctured (sphere.restrict ⟨(↑F : Set sphere)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) ∧
      F.card = 2 ∧
      Nonempty (FundamentalGroup
        (sphere.restrict ⟨(↑F : Set sphere)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩) x ≃*
          Multiplicative ℤ) := by
  subst hF
  refine ⟨isPunctured_sphere_compl _ ⟨v, Finset.mem_cons_self _ _⟩, card_antipodalPair v, ?_⟩
  obtain ⟨c⟩ := Metric.nonempty_homotopyEquiv_sphere_compl_pair
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by simp) v
  let e : ContinuousMap.HomotopyEquiv
      (((↑(antipodalPair v) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) Circle :=
    ((Homeomorph.setCongr (coe_antipodalPair_compl v)).toHomotopyEquiv.trans c).trans
      sphereHomeomorphCircle.toHomotopyEquiv
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e x).trans (Circle.fundamentalGroupEquiv _)⟩

end FundamentalGroup

section TwoSpheres

/-- The disjoint union of two unit spheres of the space `ℝ³`, as an oriented surface. -/
noncomputable def twoSpheres : Surface.{0} false where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  model := EuclideanSpace ℝ (Fin 2)
  corners := 𝓡 2
  range_corners := ⟨∅, by simp⟩
  tangential := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)

instance compactSpace_twoSpheres : CompactSpace twoSpheres :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

instance boundarylessManifold_twoSpheres :
    BoundarylessManifold twoSpheres.corners twoSpheres :=
  inferInstanceAs (BoundarylessManifold (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The disjoint union of two spheres with a point of the first sphere removed is not
connected: the second sphere is open and closed in it, and the first sphere has another
point. -/
theorem not_connectedSpace_twoSpheres_compl
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ ConnectedSpace (twoSpheres.restrict
      ⟨({Sum.inl x} : Set twoSpheres)ᶜ, isClosed_singleton.isOpen_compl⟩) := by
  intro hc
  let e : C(twoSpheres.restrict ⟨({Sum.inl x} : Set twoSpheres)ᶜ,
      isClosed_singleton.isOpen_compl⟩, twoSpheres) :=
    (twoSpheres.ofRestrict ⟨({Sum.inl x} : Set twoSpheres)ᶜ,
      isClosed_singleton.isOpen_compl⟩ : OrientedEmbedding _ _).1
  have hrange : Set.range e = ({Sum.inl x} : Set twoSpheres)ᶜ :=
    Subtype.range_coe (s := ({Sum.inl x} : Set twoSpheres)ᶜ)
  have hclopen : IsClopen (e ⁻¹' Set.range (Sum.inr : _ → twoSpheres)) :=
    ⟨isClosed_range_inr.preimage e.continuous, isOpen_range_inr.preimage e.continuous⟩
  have hnorm : ‖-(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm_neg]
    exact mem_sphere_zero_iff_norm.1 x.2
  have hx : (Sum.inl ⟨-(x : EuclideanSpace ℝ (Fin 3)), mem_sphere_zero_iff_norm.2 hnorm⟩ :
      twoSpheres) ≠ Sum.inl x := by
    intro h
    have h1 : -(x : EuclideanSpace ℝ (Fin 3)) = x := congrArg Subtype.val (Sum.inl_injective h)
    have h2 : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have h3 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    rw [h2, neg_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨y, hy⟩ : (Sum.inr x : twoSpheres) ∈ Set.range e := by
    rw [hrange]
    exact fun h => Sum.inr_ne_inl h
  obtain ⟨z, hz⟩ : (Sum.inl ⟨-(x : EuclideanSpace ℝ (Fin 3)),
      mem_sphere_zero_iff_norm.2 hnorm⟩ : twoSpheres) ∈ Set.range e := by
    rw [hrange]
    exact hx
  rcases isClopen_iff.1 hclopen with h | h
  · have h1 : y ∈ e ⁻¹' Set.range (Sum.inr : _ → twoSpheres) := ⟨x, hy.symm⟩
    rw [h] at h1
    exact h1
  · have h1 : z ∈ e ⁻¹' Set.range (Sum.inr : _ → twoSpheres) := by
      rw [h]
      exact mem_univ _
    obtain ⟨w, hw⟩ := h1
    rw [hz] at hw
    exact Sum.inr_ne_inl hw

/-- The disjoint union of two spheres with a point removed is not a punctured surface: it is
a compact surface without boundary with a point removed, but it is not connected. -/
theorem not_isPunctured_twoSpheres_compl
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsPunctured (twoSpheres.restrict
      ⟨({Sum.inl x} : Set twoSpheres)ᶜ, isClosed_singleton.isOpen_compl⟩) :=
  fun h => not_connectedSpace_twoSpheres_compl x h.connectedSpace

end TwoSpheres

section RowPunctured

/-- The surface `rowPuncturedCompl` is the plane without the points `(k, 0)`, for
`k = 0, 1, 2, …`: it has an open embedding in the plane whose image is the complement of
these points. -/
theorem exists_isOpenEmbedding_rowPuncturedCompl :
    ∃ φ : rowPuncturedCompl → EuclideanSpace ℝ (Fin 2), Topology.IsOpenEmbedding φ ∧
      Set.range φ = (Set.range fun k : ℕ => EuclideanSpace.single (0 : Fin 2) (k : ℝ))ᶜ :=
  ⟨rowPuncturedCompl.coords, rowPuncturedCompl.isOpenEmbedding_coords,
    rowPuncturedCompl.range_coords⟩

/-- The surface `rowPuncturedCompl` meets every condition on a punctured surface but one: it
is a connected oriented surface without boundary, the plane without the points `(k, 0)` for
`k ≥ 1`, from which one point is removed; that surface is not asked to be compact. -/
theorem exists_orientedEmbedding_rowPuncturedCompl :
    ∃ (N : Surface.{0} false) (F : Finset N) (e : OrientedEmbedding rowPuncturedCompl N),
      ConnectedSpace N ∧ BoundarylessManifold N.corners N ∧ F.Nonempty ∧
        Set.range e.1 = (↑F : Set N)ᶜ :=
  ⟨rowPunctured, {rowPunctured.origin}, rowPunctured.ofRestrict _, inferInstance,
    inferInstance, Finset.singleton_nonempty _,
    Subtype.range_coe
      (s := (↑({rowPunctured.origin} : Finset rowPunctured) : Set rowPunctured)ᶜ)⟩

/-- Non-example. The plane without the points `(k, 0)`, for `k = 0, 1, 2, …`, is not a
punctured surface: it has infinitely many ends.  It is a connected oriented surface without
boundary with one point removed, but that surface, the plane without the points `(k, 0)` for
`k ≥ 1`, is not compact. -/
theorem not_isPunctured_rowPuncturedCompl : ¬ IsPunctured rowPuncturedCompl := fun h => by
  obtain ⟨n, hn⟩ := h.exists_finite_ends
  exact not_finite_ends_rowPuncturedCompl n hn

end RowPunctured

end Surface

end FactorizationHomology
