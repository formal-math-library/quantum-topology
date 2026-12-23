/-
Tests for knot exteriors: examples, non-examples and first properties.
-/
import Canon.Knot.Exterior
import Canon.Knot.Tame.Sanity
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.OpenTube
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.Manifold3.LevelTorus

/-!
# Tests for `Knot.IsExterior`

The `3`-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.

## Examples

* `isExterior_greatCircle`: the set `x₂² + x₃² ≥ 1 / 2` is an exterior of the great circle
  `x₂ = x₃ = 0`, the unknot; it is compact, and the unknot has an exterior that is a solid torus
  (`exists_isExterior_greatCircle_homeomorph_solidTorus`).
* `exists_isExterior_figureEight`, `exists_isExterior_torusKnot`,
  `exists_isExterior_torusKnot_two`: the figure-eight knot and the torus knots, among them the
  knots `T(2, 2n + 1)`, have exteriors.
* `exists_isExterior_carrier`, `exists_isExterior_carrier_toSphere`: so does every smooth knot of
  the `3`-sphere, and the image in the sphere of every smooth knot of Euclidean `3`-space.
* `IsPiecewiseLinearKnot.exists_isExterior`: so does every piecewise linear knot.

## Non-examples

* `not_isExterior_compl`: the complement of a knot is not one of its exteriors.
* `not_isExterior_greatCircle_open`: the complement of the closed tube, an open set, is not an
  exterior.
* `not_isExterior_univ`, `not_isExterior_empty`, `not_isExterior_singleton`: the whole sphere and
  the empty set are not exteriors, and a point has no exterior.

## Properties

* an exterior of `K` is closed, compact, non-empty, not open, disjoint from `K`, and its
  complement is a neighbourhood of `K`;
* a set has an exterior exactly when it is a tame knot (`exists_isExterior_iff_isTame`);
* an exterior of `K` is obtained by deleting the interior of a tube, an embedded solid torus
  `S¹ × D²` with core `K` (`IsExterior.exists_isEmbedding_eq_compl_interior_range`);
* the complement of a knot is homeomorphic to the interior of each of its exteriors
  (`IsExterior.nonempty_homeomorph_compl_interior`), each exterior is a deformation retract of the
  complement (`IsExterior.exists_deformationRetraction`), and the topological boundary of an
  exterior is an embedded torus (`IsExterior.exists_isEmbedding_range_eq_frontier`);
* an exterior is a `3`-manifold with boundary (`IsExterior.exists_chart_or_mem_boundary`) and its
  boundary as a manifold is an embedded torus (`IsExterior.exists_isEmbedding_range_eq_boundary`);
* the exterior of a smooth tubular neighbourhood of a knot, `Knot.Tube.exterior`, is an exterior
  of the image of the knot (`isExterior_carrier_exterior`);
* exteriors are carried along homeomorphisms of the sphere.
-/

namespace Knot

open Topology
open scoped Manifold

variable {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

section Properties

/-- The open solid torus `S¹ × {w | ‖w‖ < 1}` is open in `S¹ × ℂ`. -/
theorem isOpen_unitTube : IsOpen {p : Circle × ℂ | ‖p.2‖ < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- Property. An exterior is closed: the neighbourhood that is removed is open. -/
theorem IsExterior.isClosed (h : IsExterior K E) : IsClosed E := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  exact (hν.isOpenMap _ isOpen_unitTube).isClosed_compl

/-- Property. An exterior is compact: it is closed in the `3`-sphere. -/
theorem IsExterior.isCompact (h : IsExterior K E) : IsCompact E :=
  h.isClosed.isCompact

/-- Property. An exterior of `K` is disjoint from `K`. -/
theorem IsExterior.disjoint (h : IsExterior K E) : Disjoint K E := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hE
  have hp' : p.2 = 0 := hp
  exact hE ⟨p, by show ‖p.2‖ < 1; rw [hp', norm_zero]; exact one_pos, rfl⟩

/-- Property. The complement of an exterior of `K` is a neighbourhood of `K`. -/
theorem IsExterior.compl_mem_nhdsSet (h : IsExterior K E) : Eᶜ ∈ nhdsSet K := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  rw [compl_compl]
  refine (hν.isOpenMap _ isOpen_unitTube).mem_nhdsSet.2 (Set.image_mono fun p hp => ?_)
  have hp' : p.2 = 0 := hp
  show ‖p.2‖ < 1
  rw [hp', norm_zero]
  exact one_pos

/-- Property. An exterior is not empty: it contains the boundary torus of the tube. -/
theorem IsExterior.nonempty (h : IsExterior K E) : E.Nonempty := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  refine ⟨ν (1, 1), ?_⟩
  rintro ⟨q, hq, hq1⟩
  have hq' : ‖q.2‖ < 1 := hq
  rw [hν.injective hq1] at hq'
  simp at hq'

/-- Non-example. The complement of a knot is not one of its exteriors: an exterior misses a
whole neighbourhood of the knot. -/
theorem not_isExterior_compl (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsExterior K Kᶜ := by
  rintro ⟨ν, hν, hK, hE⟩
  have h1 : ν (1, (1 / 2 : ℂ)) ∈ ν '' {p | ‖p.2‖ < 1} := ⟨(1, (1 / 2 : ℂ)), by
    show ‖(1 / 2 : ℂ)‖ < 1
    norm_num, rfl⟩
  have h2 : ν (1, (1 / 2 : ℂ)) ∈ Kᶜ := by
    rw [← hK]
    rintro ⟨q, hq, hq1⟩
    have hq' : q.2 = 0 := hq
    rw [hν.injective hq1] at hq'
    norm_num at hq'
  rw [hE] at h2
  exact h2 h1

/-- Non-example. The whole sphere is not an exterior. -/
theorem not_isExterior_univ (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsExterior K Set.univ := by
  rintro ⟨ν, hν, -, hE⟩
  have h1 : ν (1, 0) ∈ (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Set.mem_univ _
  rw [hE] at h1
  exact h1 ⟨(1, 0), by show ‖(0 : ℂ)‖ < 1; simp, rfl⟩

/-- Non-example. The empty set is not an exterior. -/
theorem not_isExterior_empty (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsExterior K ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- The `3`-sphere is connected. -/
theorem preconnectedSpace_sphere :
    PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 4)
  exact isPreconnected_iff_preconnectedSpace.1
    (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one).isPreconnected

/-- Property. An exterior is not open: it is closed, and neither empty nor the whole sphere, and
the sphere is connected. -/
theorem IsExterior.not_isOpen (h : IsExterior K E) : ¬ IsOpen E := by
  intro hE
  have := preconnectedSpace_sphere
  rcases isClopen_iff.1 ⟨h.isClosed, hE⟩ with h0 | h1
  · exact h.nonempty.ne_empty h0
  · rw [h1] at h
    exact not_isExterior_univ K h

/-- Property. A set that has an exterior is a tame knot: the closed unit disc bundle of the
tubular neighbourhood is a tube. -/
theorem IsExterior.isTame (h : IsExterior K E) : IsTame K := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  refine ⟨fun p => ν (p.1, (p.2 : ℂ)), hν.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 0 := hp
      exact ⟨(p.1, ⟨0, by simp⟩), rfl, by rw [← hp']⟩
  · refine Filter.mem_of_superset
      ((hν.isOpenMap _ isOpen_unitTube).mem_nhdsSet.2 (Set.image_mono fun p hp => ?_)) ?_
    · have hp' : p.2 = 0 := hp
      show ‖p.2‖ < 1
      rw [hp', norm_zero]
      exact one_pos
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : ‖p.2‖ < 1 := hp
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp'.le⟩), rfl⟩

/-- Property. Every tame knot has an exterior: an open regular neighbourhood is the image of
`S¹ × ℂ` under a reparametrisation of the interior of a tube. -/
theorem IsTame.exists_isExterior (hK : IsTame K) : ∃ E, IsExterior K E := by
  obtain ⟨ν, hν, rfl⟩ := isTame_iff_exists_isOpenEmbedding.1 hK
  refine ⟨_, fun p => ν (p.1, Homeomorph.unitBall p.2), ?_, ?_, rfl⟩
  · exact hν.comp (IsOpenEmbedding.id.prodMap Homeomorph.unitBall.isOpenEmbedding)
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 0 := hp
      refine ⟨(p.1, Homeomorph.unitBall p.2), ?_, rfl⟩
      show ((Homeomorph.unitBall p.2 : Metric.ball (0 : ℂ) 1) : ℂ) = 0
      rw [hp']
      simp
    · rintro ⟨p, hp, rfl⟩
      have hp' : (p.2 : ℂ) = 0 := hp
      refine ⟨(p.1, Homeomorph.unitBall.symm p.2), ?_, by simp⟩
      show Homeomorph.unitBall.symm p.2 = 0
      have h0 : p.2 = Homeomorph.unitBall (0 : ℂ) := Subtype.ext (by rw [hp']; simp)
      rw [h0, Homeomorph.symm_apply_apply]

/-- Property. A set has an exterior exactly when it is a tame knot. -/
theorem exists_isExterior_iff_isTame : (∃ E, IsExterior K E) ↔ IsTame K :=
  ⟨fun ⟨_, h⟩ => h.isTame, IsTame.exists_isExterior⟩

/-- Non-example. A point has no exterior. -/
theorem not_isExterior_singleton (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ¬ IsExterior {x} E := fun h =>
  not_isTame_singleton x h.isTame

/-- Property (the description of the exterior by a tube). An exterior of `K` is obtained by
deleting the interior of a tube: there is an embedding `e` of the solid torus `S¹ × D²` that maps
the core circle `S¹ × {0}` onto `K`, and the exterior is the complement of the interior of the
image of `e`. -/
theorem IsExterior.exists_isEmbedding_eq_compl_interior_range (h : IsExterior K E) :
    ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ e '' {p | (p.2 : ℂ) = 0} = K ∧ E = (interior (Set.range e))ᶜ := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  refine ⟨fun p => ν (p.1, (p.2 : ℂ)),
    hν.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 0 := hp
      exact ⟨(p.1, ⟨p.2, by simp [hp']⟩), hp, rfl⟩
  · have hrange : Set.range (fun p : Circle × Metric.closedBall (0 : ℂ) 1 => ν (p.1, (p.2 : ℂ))) =
        ν '' {p | ‖p.2‖ ≤ 1} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, (p.2 : ℂ)), mem_closedBall_zero_iff.1 p.2.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), rfl⟩
    have hint : interior {p : Circle × ℂ | ‖p.2‖ ≤ 1} = {p | ‖p.2‖ < 1} := by
      have h1 : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1 := by
        ext p
        simp
      have h2 : {p : Circle × ℂ | ‖p.2‖ < 1} = Set.univ ×ˢ Metric.ball (0 : ℂ) 1 := by
        ext p
        simp
      rw [h1, h2, interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero]
    have himage : interior (ν '' {p | ‖p.2‖ ≤ 1}) = ν '' {p | ‖p.2‖ < 1} := by
      refine subset_antisymm ?_ ?_
      · intro y hy
        obtain ⟨p, -, rfl⟩ := interior_subset hy
        refine ⟨p, ?_, rfl⟩
        rw [← hint]
        refine mem_interior.2 ⟨ν ⁻¹' interior (ν '' {p | ‖p.2‖ ≤ 1}), ?_,
          isOpen_interior.preimage hν.continuous, hy⟩
        intro q hq
        obtain ⟨q', hq', hqq⟩ := interior_subset hq
        rwa [← hν.injective hqq]
      · rw [← hint]
        exact hν.isOpenMap.image_interior_subset _
    rw [hrange, himage]

/-- Property. Exteriors are carried along homeomorphisms of the sphere. -/
theorem IsExterior.image (h : IsExterior K E)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsExterior (φ '' K) (φ '' E) := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  refine ⟨φ ∘ ν, φ.isOpenEmbedding.comp hν, by rw [Set.image_comp], ?_⟩
  rw [Set.image_compl_eq φ.bijective, Set.image_comp]

/-- The open unit tube of a map `ν` of `S¹ × ℂ` is the open unit tube of the restriction of `ν`
to the solid torus of radius `2`. -/
theorem image_unitTube_eq_image_restrict {X : Type*} (ν : Circle × ℂ → X) :
    ν '' {p | ‖p.2‖ < 1} =
      (fun p : Circle × Metric.closedBall (0 : ℂ) 2 => ν (p.1, (p.2 : ℂ))) ''
        {p | ‖(p.2 : ℂ)‖ < 1} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖p.2‖ < 1 := hp
    exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (by linarith)⟩), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩

/-- Property. The boundary of an exterior, a space with the subspace topology, is an embedded
torus. -/
theorem IsExterior.exists_isEmbedding_range_eq_boundary (h : IsExterior K E) :
    ∃ e : Circle × Circle → ↥E, IsEmbedding e ∧ Set.range e = TopManifold.boundary 3 ↥E := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  have hν₂ : IsEmbedding fun p : Circle × Metric.closedBall (0 : ℂ) 2 => ν (p.1, (p.2 : ℂ)) :=
    hν.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  rw [image_unitTube_eq_image_restrict ν]
  obtain ⟨e, he, hr⟩ := Manifold3.TubeExterior.exists_isEmbedding_range_eq hν₂
  exact ⟨e, he, by rw [hr, Manifold3.TubeExterior.boundary_exterior hν₂]⟩

/-- Property (the sentence of the source). An exterior is a `3`-manifold with boundary: each of
its points has a neighbourhood in the exterior that is homeomorphic to an open subset of `ℝ³`, or
is a boundary point, with a neighbourhood homeomorphic to an open subset of the closed
half-space. -/
theorem IsExterior.exists_chart_or_mem_boundary (h : IsExterior K E) (x : ↥E) :
    (∃ φ : OpenPartialHomeomorph ↥E (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source) ∨
      x ∈ TopManifold.boundary 3 ↥E := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  have hν₂ : IsEmbedding fun p : Circle × Metric.closedBall (0 : ℂ) 2 => ν (p.1, (p.2 : ℂ)) :=
    hν.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  by_cases hx : x ∈ TopManifold.boundary 3 ↥(ν '' {p | ‖p.2‖ < 1})ᶜ
  · exact Or.inr hx
  left
  -- the closed unit tube is closed, and `x` lies outside it
  have hclosed : IsClosed (ν '' {p : Circle × ℂ | ‖p.2‖ ≤ 1}) := by
    have hc : IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ 1} := by
      have : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1 := by
        ext p
        simp
      rw [this]
      exact isCompact_univ.prod (isCompact_closedBall 0 1)
    exact (hc.image hν.continuous).isClosed
  have hxW : x.1 ∈ (ν '' {p : Circle × ℂ | ‖p.2‖ ≤ 1})ᶜ := by
    rintro ⟨p, hp, hpx⟩
    have hp' : ‖p.2‖ ≤ 1 := hp
    rcases lt_or_eq_of_le hp' with hlt | heq
    · exact x.2 ⟨p, hlt, hpx⟩
    · apply hx
      revert x
      rw [image_unitTube_eq_image_restrict ν]
      intro x _ hpx
      rw [Manifold3.TubeExterior.boundary_exterior hν₂]
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (by linarith)⟩), heq, hpx⟩
  have hWopen : IsOpen (ν '' {p : Circle × ℂ | ‖p.2‖ ≤ 1})ᶜ := hclosed.isOpen_compl
  have hWE : (ν '' {p : Circle × ℂ | ‖p.2‖ ≤ 1})ᶜ ⊆ (ν '' {p | ‖p.2‖ < 1})ᶜ := by
    rintro y hy ⟨p, hp, rfl⟩
    have hp' : ‖p.2‖ < 1 := hp
    exact hy ⟨p, hp'.le, rfl⟩
  -- the part of the exterior outside the closed tube is open in the exterior and in the sphere
  let U : TopologicalSpace.Opens ↥(ν '' {p | ‖p.2‖ < 1})ᶜ :=
    ⟨Subtype.val ⁻¹' (ν '' {p : Circle × ℂ | ‖p.2‖ ≤ 1})ᶜ, hWopen.preimage continuous_subtype_val⟩
  have hne : Nonempty U := ⟨⟨x, hxW⟩⟩
  have hf : IsOpenEmbedding fun y : U =>
      ((y : ↥(ν '' {p | ‖p.2‖ < 1})ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : Set.range (fun y : U =>
        ((y : ↥(ν '' {p | ‖p.2‖ < 1})ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        (ν '' {p : Circle × ℂ | ‖p.2‖ ≤ 1})ᶜ := by
      ext y
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hy
        exact ⟨⟨⟨y, hWE hy⟩, hy⟩, rfl⟩
    rw [hr]
    exact hWopen
  refine ⟨(U.openPartialHomeomorphSubtypeCoe hne).symm.trans
    ((hf.toOpenPartialHomeomorph _).trans (chartAt (EuclideanSpace ℝ (Fin 3))
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))), ?_⟩
  have hxU : x ∈ (U.openPartialHomeomorphSubtypeCoe hne).target := by
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hxW
  have hsymm : (U.openPartialHomeomorphSubtypeCoe hne).symm x = ⟨x, hxW⟩ := by
    apply Subtype.ext
    have := (U.openPartialHomeomorphSubtypeCoe hne).right_inv hxU
    simpa using this
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨hxU, ?_⟩
  rw [Set.mem_preimage, hsymm, OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  rw [Set.mem_preimage]
  exact mem_chart_source _ _

/-- Property (the sentence of the source). The complement of a knot is homeomorphic to the
interior of each of its exteriors. -/
theorem IsExterior.nonempty_homeomorph_compl_interior (h : IsExterior K E) :
    Nonempty (↥Kᶜ ≃ₜ ↥(interior E)) := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  rw [OpenTube.interior_compl_image_unitTube hν]
  exact OpenTube.nonempty_homeomorph_compl_core hν

/-- Property. An exterior of a knot is a deformation retract of the complement of the knot: there
is a homotopy of the complement that starts at the identity, ends at a map into the exterior, and
fixes every point of the exterior at all times. -/
theorem IsExterior.exists_deformationRetraction (h : IsExterior K E) :
    ∃ H : ↥Kᶜ × unitInterval → ↥Kᶜ, Continuous H ∧ (∀ x, H (x, 0) = x) ∧
      (∀ x, (H (x, 1)).1 ∈ E) ∧
      ∀ (x : ↥Kᶜ) (t : unitInterval), x.1 ∈ E → H (x, t) = x := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  have hmem : ∀ (x : ↥(ν '' {p | p.2 = 0})ᶜ) (t : unitInterval),
      OpenTube.push ν (OpenTube.radialRetract t) x.1 ∈ (ν '' {p | p.2 = 0})ᶜ := by
    rintro ⟨x, hx⟩ t ⟨q, hq, hqx⟩
    by_cases hr : x ∈ Set.range ν
    · obtain ⟨p, rfl⟩ := hr
      have hp0 : p.2 ≠ 0 := fun h0 => hx ⟨p, h0, rfl⟩
      rw [OpenTube.push_apply hν.injective] at hqx
      have hq' : q.2 = 0 := hq
      rw [hν.injective hqx] at hq'
      exact OpenTube.radialRetract_ne_zero t hp0 hq'
    · rw [OpenTube.push_of_notMem _ hr] at hqx
      exact hx ⟨q, hq, hqx⟩
  refine ⟨fun q => ⟨OpenTube.push ν (OpenTube.radialRetract q.2) q.1.1, hmem q.1 q.2⟩,
    ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 ?_) _
    rintro ⟨x, t⟩
    exact ContinuousAt.comp
      (g := fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval =>
        OpenTube.push ν (OpenTube.radialRetract q.2) q.1)
      (f := fun q : ↥(ν '' {p | p.2 = 0})ᶜ × unitInterval => (q.1.1, q.2)) (x := (x, t))
      (OpenTube.continuousAt_push_radialRetract hν x.2 t) (by fun_prop)
  · rintro ⟨x, hx⟩
    refine Subtype.ext ?_
    show OpenTube.push ν (OpenTube.radialRetract ((0 : unitInterval) : ℝ)) x = x
    by_cases hr : x ∈ Set.range ν
    · obtain ⟨p, rfl⟩ := hr
      rw [OpenTube.push_apply hν.injective, Set.Icc.coe_zero, OpenTube.radialRetract_zero]
    · exact OpenTube.push_of_notMem _ hr
  · rintro ⟨x, hx⟩ ⟨q, hq, hqx⟩
    have hq' : ‖q.2‖ < 1 := hq
    change ν q = OpenTube.push ν (OpenTube.radialRetract ((1 : unitInterval) : ℝ)) x at hqx
    by_cases hr : x ∈ Set.range ν
    · obtain ⟨p, rfl⟩ := hr
      have hp0 : p.2 ≠ 0 := fun h0 => hx ⟨p, h0, rfl⟩
      rw [OpenTube.push_apply hν.injective, Set.Icc.coe_one] at hqx
      rw [hν.injective hqx] at hq'
      exact absurd hq' (not_lt.2 (OpenTube.one_le_norm_radialRetract_one hp0))
    · rw [OpenTube.push_of_notMem _ hr] at hqx
      exact hr ⟨q, hqx⟩
  · rintro ⟨x, hx⟩ t hxE
    refine Subtype.ext ?_
    show OpenTube.push ν (OpenTube.radialRetract (t : ℝ)) x = x
    by_cases hr : x ∈ Set.range ν
    · obtain ⟨p, rfl⟩ := hr
      have hp : 1 ≤ ‖p.2‖ := by
        by_contra hw
        exact hxE ⟨p, not_le.1 hw, rfl⟩
      rw [OpenTube.push_apply hν.injective, OpenTube.radialRetract_of_one_le t.2.1 hp]
    · exact OpenTube.push_of_notMem _ hr

/-- Property. The topological boundary of an exterior is an embedded torus, the boundary torus of
the tube. -/
theorem IsExterior.exists_isEmbedding_range_eq_frontier (h : IsExterior K E) :
    ∃ e : Circle × Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ Set.range e = frontier E := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  refine ⟨fun x => ν (x.1, (x.2 : ℂ)), hν.isEmbedding.comp
    (IsEmbedding.id.prodMap Circle.isEmbedding_coe), ?_⟩
  have hcl : IsClosed (ν '' {p | ‖p.2‖ < 1})ᶜ := (hν.isOpenMap _ isOpen_unitTube).isClosed_compl
  rw [frontier, hcl.closure_eq, OpenTube.interior_compl_image_unitTube hν]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, fun hx => hx ⟨(x.1, (x.2 : ℂ)), ?_, rfl⟩⟩
    · rintro ⟨q, hq, hqx⟩
      have hq' : ‖q.2‖ < 1 := hq
      rw [hν.injective hqx] at hq'
      have hq'' : ‖(x.2 : ℂ)‖ < 1 := hq'
      rw [Circle.norm_coe] at hq''
      exact lt_irrefl _ hq''
    · show ‖(x.2 : ℂ)‖ ≤ 1
      exact (Circle.norm_coe x.2).le
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := not_not.1 h2
    have hq' : ‖q.2‖ ≤ 1 := hq
    have hq1 : ‖q.2‖ = 1 := le_antisymm hq' (not_lt.1 fun hlt => h1 ⟨q, hlt, rfl⟩)
    have hq0 : q.2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hq1
      exact zero_ne_one hq1
    refine ⟨(q.1, Circle.ofNonzero ⟨q.2, hq0⟩), ?_⟩
    show ν (q.1, ((Circle.ofNonzero ⟨q.2, hq0⟩ : Circle) : ℂ)) = ν q
    congr 1
    refine Prod.ext rfl ?_
    show q.2 / (‖q.2‖ : ℂ) = q.2
    rw [hq1]
    simp

end Properties

section Tube

variable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The link with the exterior of a smooth tubular neighbourhood.  For a smooth knot `L` of the
`3`-sphere with a smooth tubular neighbourhood `T`, the exterior `T.exterior` of the tube is an
exterior of the image of `L`. -/
theorem isExterior_carrier_exterior (T : Tube L) : IsExterior L.carrier T.exterior :=
  ⟨_, T.isOpenEmbedding_apply_arg, T.image_apply_arg_core, by
    rw [T.image_apply_arg_unitTube, Tube.exterior]⟩

/-- Example (the setting of the source). Every smooth knot of the `3`-sphere has an exterior, the
exterior of a smooth tubular neighbourhood. -/
theorem exists_isExterior_carrier
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ E, IsExterior L.carrier E := by
  obtain ⟨T⟩ := Tube.nonempty_sphere L
  exact ⟨T.exterior, isExterior_carrier_exterior T⟩

end Tube

section Examples

/-- Example. In the `3`-sphere, the set `x₂² + x₃² ≥ 1 / 2` is an exterior of the great circle
`x₂ = x₃ = 0`, the unknot. -/
theorem isExterior_greatCircle :
    IsExterior ({x | x.1 2 = 0 ∧ x.1 3 = 0} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      {x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} := by
  have h := isExterior_carrier_exterior (SphereTube.tube 0)
  rw [SphereTube.carrier_greatCircle, Surgery.Unknot.exterior_tube_zero] at h
  exact h

/-- Value. The unknot has an exterior that is a solid torus `D² × S¹`. -/
theorem exists_isExterior_greatCircle_homeomorph_solidTorus :
    ∃ E, IsExterior ({x | x.1 2 = 0 ∧ x.1 3 = 0} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) E ∧
      Nonempty (Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ ↥E) := by
  have h := isExterior_carrier_exterior (SphereTube.tube 0)
  rw [SphereTube.carrier_greatCircle] at h
  exact ⟨_, h, ⟨Surgery.Unknot.exteriorHomeo⟩⟩

/-- Non-example. In the `3`-sphere, the open set `x₂² + x₃² > 1 / 2`, the complement of the
closed tube of the great circle, is not an exterior of the great circle: an exterior is not
open. -/
theorem not_isExterior_greatCircle_open :
    ¬ IsExterior ({x | x.1 2 = 0 ∧ x.1 3 = 0} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      {x | 1 / 2 < x.1 2 ^ 2 + x.1 3 ^ 2} := by
  intro h
  refine h.not_isOpen (isOpen_lt continuous_const ?_)
  have h2 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2 :=
    (continuous_apply (2 : Fin 4)).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have h3 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3 :=
    (continuous_apply (3 : Fin 4)).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  exact (h2.pow 2).add (h3.pow 2)

/-- Example. The exterior `x₂² + x₃² ≥ 1 / 2` of the great circle in the `3`-sphere is
compact, and its boundary is an embedded torus. -/
theorem isCompact_exterior_greatCircle :
    IsCompact ({x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      ∃ e : Circle × Circle → ↥({x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} :
          Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        IsEmbedding e ∧ Set.range e = TopManifold.boundary 3
          ↥({x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} :
            Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨isExterior_greatCircle.isCompact, isExterior_greatCircle.exists_isEmbedding_range_eq_boundary⟩

/-- Example. Every torus knot of the `3`-sphere has an exterior. -/
theorem exists_isExterior_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    ∃ E, IsExterior (torusKnot p q h).carrier E :=
  (isTame_carrier_torusKnot p q h).exists_isExterior

/-- Example. The torus knots `T(2, 2n + 1)` of the `3`-sphere have exteriors. -/
theorem exists_isExterior_torusKnot_two (n : ℤ) (h : Int.gcd 2 (2 * n + 1) = 1) :
    ∃ E, IsExterior (torusKnot 2 (2 * n + 1) h).carrier E :=
  exists_isExterior_torusKnot 2 (2 * n + 1) h

/-- Example. The image in the `3`-sphere of a smooth knot of Euclidean `3`-space, under the
inverse stereographic projection, has an exterior. -/
theorem exists_isExterior_carrier_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ E, IsExterior L.toSphere.carrier E :=
  (isTame_carrier_toSphere L).exists_isExterior

/-- Example. The figure-eight knot, placed in the `3`-sphere, has an exterior. -/
theorem exists_isExterior_figureEight : ∃ E, IsExterior figureEight.toSphere.carrier E :=
  exists_isExterior_carrier_toSphere figureEight

/-- Example. Every piecewise linear knot of the `3`-sphere has an exterior. -/
theorem IsPiecewiseLinearKnot.exists_isExterior (hK : IsPiecewiseLinearKnot K) :
    ∃ E, IsExterior K E :=
  hK.isTame.exists_isExterior

end Examples

end Knot
