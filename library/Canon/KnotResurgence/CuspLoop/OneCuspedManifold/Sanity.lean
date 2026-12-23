/-
Tests for one-cusped 3-manifolds.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.BorderedFloer.BorderedDiagram
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.KnotResurgence.CuspLoop.OneCuspedManifold
import Canon.Lemmas.ComparisonTheorems.OneCusped.Boundary
import Canon.Lemmas.ComparisonTheorems.OneCusped.Examples
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.Lemmas.Knot.ExteriorChart
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.AnnulusModels
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeComplement
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.Surface.Marked.Closed
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Manifold3.BoundaryTori.Sanity
import Canon.TopManifold.Orientation.Sanity

/-!
# Tests for one-cusped 3-manifolds

* The exterior of every knot in the 3-sphere is one-cusped, among them that of the figure-eight
  knot, and so is the solid torus.
* Each condition is needed: a space that fails only one of them is not one-cusped.  Neither are the
  ball, the thickened torus and the manifolds without boundary.
* One-cusped manifolds have Euler characteristic zero, as the count of edges and tetrahedra needs.
* They are the manifolds with exactly one boundary torus in the sense of `Manifold3.BoundaryTori`,
  and the bordered manifolds of bordered Floer homology without their parametrisation.
* A triangulation that is one-cusped in the combinatorial sense triangulates a one-cusped manifold.
-/

namespace ComparisonTheorems.OneCusped.IsOneCuspedManifold.Sanity

open BorderedFloer Set Topology
open scoped Manifold EuclideanSpace

/-! ### Examples -/

/-- Example. The solid torus is one-cusped. -/
theorem solidTorus : IsOneCuspedManifold SolidTorus.Space :=
  ⟨SolidTorus.isTopologicalManifold_space, inferInstance, SolidTorus.connectedSpace_space,
    SolidTorus.nonempty_orientation_space, boundary_solidTorus⟩

section KnotExterior

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exterior of a knot in the 3-sphere is orientable: its interior embeds openly into `ℝ³`. -/
theorem nonempty_orientation_exterior (T : Knot.Tube K) :
    Nonempty (TopManifold.Orientation 3 ↥T.exterior) := by
  set σ := stereographic' 3 (T 0 (0, 0)) with hσ
  have hi : ∀ y : ↥T.exterior, y ∈ TopManifold.manifoldInterior 3 ↥T.exterior ↔
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.closedTubeᶜ := fun y => by
    rw [mem_compl_iff, T.closedTube_eq]
    refine ⟨fun hy hc => hc.elim y.2 fun hc => hy (T.boundary_exterior ▸ hc), fun hy _ hb => ?_⟩
    rw [T.boundary_exterior] at hb
    exact hy (Or.inr hb)
  have hι : IsOpenEmbedding fun y : ↥(TopManifold.manifoldInterior 3 ↥T.exterior) =>
      (y.1.1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert T.isClosed_closedTube.isOpen_compl using 1
    refine Subset.antisymm (range_subset_iff.2 fun y => (hi y.1).1 y.2) fun x hx => ?_
    have hx' : x ∈ T.exterior := fun h => hx (T.closedTube_eq ▸ Or.inl h)
    exact ⟨⟨⟨x, hx'⟩, (hi ⟨x, hx'⟩).2 hx⟩, rfl⟩
  have hσ' : IsOpenEmbedding fun y : ↥(TopManifold.manifoldInterior 3 ↥T.exterior) =>
      (⟨y.1.1, by rw [hσ, stereographic'_source]; exact T.exterior_subset_compl_center y.1.2⟩ :
        σ.source) := IsOpenEmbedding.of_comp _ σ.open_source.isOpenEmbedding_subtypeVal hι
  exact TopManifold.nonempty_orientation_of_isOpenEmbedding _
    (σ.isOpenEmbedding_restrict.comp hσ')

/-- Example. The exterior of every knot in the 3-sphere is one-cusped. -/
theorem exterior (T : Knot.Tube K) : IsOneCuspedManifold ↥T.exterior := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by norm_num : 1 < 4)) 0 zero_le_one)
  have hb : Nonempty (TopManifold.boundary 3 ↥T.exterior ≃ₜ Circle × Circle) := by
    obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus 0
    have h : Subtype.val '' TopManifold.boundary 3 ↥T.exterior = T.boundaryTorus 0 := by
      rw [T.boundary_exterior_knot, Subtype.image_preimage_coe,
        inter_eq_right.2 (T.boundaryTorus_subset_exterior 0)]
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr h).trans e)⟩
  have x := hb.some.symm (1, 1)
  exact ⟨T.isTopologicalManifold_exterior, isCompact_iff_compactSpace.1 T.isCompact_exterior,
    isConnected_iff_connectedSpace.1 ⟨⟨x.1.1, x.1.2⟩, T.isPreconnected_exterior⟩,
    nonempty_orientation_exterior T, hb⟩

/-- Example. The figure-eight knot has a tubular neighbourhood whose exterior is one-cusped. -/
theorem figureEight : ∃ T : Knot.Tube Knot.figureEight.toSphere, IsOneCuspedManifold ↥T.exterior :=
  ⟨(Knot.Tube.nonempty Knot.figureEight).some.toSphere, exterior _⟩

end KnotExterior

/-! ### Spaces that are not one-cusped -/

/-- Non-example. The solid torus without its core circle is not compact. -/
theorem not_punctured : ¬ IsOneCuspedManifold SolidTorus.Punctured := fun h =>
  SolidTorus.not_compactSpace_punctured h.compactSpace

/-- Non-example. The Möbius band times the circle is not orientable. -/
theorem not_moebiusCircle : ¬ IsOneCuspedManifold MoebiusCircle.Space := fun h =>
  MoebiusCircle.not_nonempty_orientation h.orientable

/-- Non-example. The solid torus with one of its inner points doubled is not Hausdorff. -/
theorem not_doubled : ¬ IsOneCuspedManifold SolidTorus.Doubled := fun h =>
  SolidTorus.not_t2Space_doubled h.isTopologicalManifold.2.1

/-- Non-example. The solid torus together with a 3-sphere is not connected. -/
theorem not_sum_sphere : ¬ IsOneCuspedManifold (SolidTorus.Space ⊕ SolidTorus.Sphere3) := by
  intro h
  have := h.connectedSpace
  have := SolidTorus.connectedSpace_space.toNonempty
  have hr := IsClopen.eq_univ (isClopen_range_inl (X := SolidTorus.Space)
    (Y := SolidTorus.Sphere3)) (range_nonempty _)
  obtain ⟨x, hx⟩ := hr.ge (mem_univ (Sum.inr ⟨EuclideanSpace.single 0 1, by simp⟩))
  cases hx

/-- Non-example. The thickened torus has two boundary tori. -/
theorem not_thickenedTorus : ¬ IsOneCuspedManifold ((Circle × Circle) × unitInterval) := by
  intro h
  obtain ⟨e⟩ := h.torus
  have hp : IsPreconnected (TopManifold.boundary 3 ((Circle × Circle) × unitInterval)) :=
    (isConnected_iff_connectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous)).isPreconnected
  rw [TopManifold.boundary_torus_prod_unitInterval] at hp
  have h' := hp.image (fun p => (p.2 : ℝ)) (by fun_prop)
  obtain ⟨p, hp, h2⟩ := h'.Icc_subset ⟨((1, 1), 0), Or.inl rfl, rfl⟩ ⟨((1, 1), 1), Or.inr rfl, rfl⟩
    (show (1 / 2 : ℝ) ∈ Icc (((0 : unitInterval) : ℝ)) ((1 : unitInterval) : ℝ) by
      constructor <;> norm_num)
  rcases hp with hp | hp <;> simp [hp] at h2

/-- Non-example. The boundary of the closed ball is a sphere. -/
theorem not_closedBall :
    ¬ IsOneCuspedManifold (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  obtain ⟨e⟩ := h.torus
  have h' : Subtype.val ''
      TopManifold.boundary 3 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        Metric.sphere 0 1 := by
    rw [TopManifold.boundary_closedBall]
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ mem_sphere_zero_iff_norm.2 hy, fun hx =>
      ⟨⟨x, Metric.sphere_subset_closedBall hx⟩, mem_sphere_zero_iff_norm.1 hx, rfl⟩⟩
  exact MarkedModel.not_nonempty_torus_homeomorph_sphere
    ⟨e.symm.trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h'))⟩

universe u

variable {M : Type u} [TopologicalSpace M]

/-- Non-example. A manifold without boundary has no cusp. -/
theorem not_of_boundary_eq_empty (h : TopManifold.boundary 3 M = ∅) :
    ¬ IsOneCuspedManifold M := fun hM =>
  h.le (hM.torus.some.symm (1, 1)).2

/-! ### Properties -/

/-- Property. A space homeomorphic to a one-cusped manifold is one. -/
theorem of_homeomorph {N : Type u} [TopologicalSpace N] (h : IsOneCuspedManifold M) (e : M ≃ₜ N) :
    IsOneCuspedManifold N :=
  have := h.compactSpace
  have := h.connectedSpace
  ⟨h.isTopologicalManifold.of_homeomorph e, e.compactSpace,
    e.surjective.connectedSpace e.continuous,
    NormalSurfaces.nonempty_orientation_of_homeomorph e h.orientable.some,
    ⟨((e.symm.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (TopManifold.image_boundary e.symm))).trans h.torus.some⟩⟩

/-- Property. A one-cusped manifold has Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero {M : Type} [TopologicalSpace M] (h : IsOneCuspedManifold M) :
    AlgebraicTopology.eulerCharacteristic M = 0 := by
  have := h.compactSpace
  obtain ⟨o⟩ := h.orientable
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  have h2 := TopManifold.eulerCharacteristic_boundary_eq_two_mul (d := 2) (by decide)
    h.isTopologicalManifold μ
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph h.torus.some,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_torus] at h2
  linarith

/-- Link. For a compact connected orientable 3-manifold given by charts, one-cusped means that the
boundary is exactly one torus, in the sense of `Manifold3.BoundaryTori`. -/
theorem iff_nonempty_boundaryTori [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (o : TopManifold.Orientation 3 M) :
    IsOneCuspedManifold M ↔ Nonempty (Manifold3.BoundaryTori M 1) := by
  rw [Manifold3.nonempty_boundaryTori_iff_nonempty_homeomorph,
    ← TopManifold.boundary_eq_modelBoundary]
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  refine ⟨fun h => ⟨(Homeomorph.uniqueProd _ _).trans h.torus.some.symm⟩, fun ⟨e⟩ =>
    ⟨TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt _ x, mem_chart_source _ x⟩, inferInstance, inferInstance, ⟨o⟩,
      ⟨e.symm.trans (Homeomorph.uniqueProd _ _)⟩⟩⟩

/-- Link. A connected oriented space with a triangulation that is one-cusped in the combinatorial
sense of `TuraevViro.GluedTetrahedra.IsOneCusped` is a one-cusped manifold. -/
theorem of_isOneCusped [ConnectedSpace M] (o : TopManifold.Orientation 3 M)
    (T : TuraevViro.GluedTetrahedra M) (h : T.IsOneCusped) : IsOneCuspedManifold M := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨e⟩ := SpineCalculus.Peripheral.nonempty_homeomorph_cuspTorus
    (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped h) (T.cuspAt x.1 x.2)
  exact ⟨OneCusped.isTopologicalManifold h.1,
    (IdealTriangulation.compactSpace_t2Space_secondCountableTopology T h.1.1).1, inferInstance, ⟨o⟩,
    ⟨(Homeomorph.setCongr (cuspTorus_eq_boundary h.1 hx)).symm.trans e⟩⟩

/-- Link. One-cusped manifolds are the bordered 3-manifolds of bordered Floer homology with the
parametrisation of their boundary forgotten. -/
theorem iff_exists_isBorderedStructure : IsOneCuspedManifold M ↔
    ∃ bd φ, BorderedFloer.IsBorderedStructure (M := M) bd φ := by
  refine ⟨fun h => ?_, fun ⟨bd, φ, h⟩ => ?_⟩
  · obtain ⟨e⟩ := h.torus
    let q : ℝ × ℝ → Circle × Circle := fun x =>
      (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2))
    have hq : Function.Surjective q := fun ⟨u, v⟩ => by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective u
      obtain ⟨b, rfl⟩ := Circle.exp_surjective v
      exact ⟨(a / (2 * Real.pi), b / (2 * Real.pi)), by simp [q]; constructor <;> field_simp⟩
    refine ⟨_, fun x => e.symm (q x), h.isTopologicalManifold, h.compactSpace, h.connectedSpace,
      h.orientable, rfl, by fun_prop, ?_, fun x y => ?_⟩
    · rw [range_comp' Subtype.val, range_comp' e.symm, hq.range_eq, image_univ, e.symm.range_coe,
        image_univ, Subtype.range_coe]
    · rw [Subtype.val_injective.eq_iff, e.symm.injective.eq_iff]
      simp only [q, Prod.ext_iff, Circle.exp_eq_exp]
      constructor
      · rintro ⟨⟨i, hi⟩, j, hj⟩
        refine ⟨i, j, ?_, ?_⟩ <;> simp <;> nlinarith [Real.pi_pos]
      · rintro ⟨i, j, h1, h2⟩
        exact ⟨⟨i, by simp [h1]; ring⟩, j, by simp [h2]; ring⟩
  · have := h.isTopologicalManifold.2.1
    exact ⟨h.isTopologicalManifold, h.compactSpace, h.connectedSpace, h.orientable,
      nonempty_homeomorph_of_lattice h.continuous (h.range_eq.trans h.boundary_eq.symm)
        h.apply_eq_iff⟩

end ComparisonTheorems.OneCusped.IsOneCuspedManifold.Sanity
