/-
Tests for connected oriented surfaces.
-/
import Canon.FurtherTheorems.ConnectedSurface
import Canon.FactorizationHomology.Surface
import Canon.Lemmas.FactorizationHomology.PruferSurface
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.TwoOriginLine
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sanity
import Canon.Surface.CompactConnectedOriented
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tests for `FurtherTheorems.ConnectedSurface`

* Examples: the plane, which is not compact; the closed unit disc, whose boundary is the unit
  circle; the strip `ℝ × [0, 1]`, which is not compact and has a boundary; every connected open
  subset of a connected oriented surface.
* Non-examples: the interval and the three-dimensional space, which are not of dimension two; a
  disjoint union of two non-empty surfaces and the empty surface, which are not connected; the plane
  with a doubled line, which is not Hausdorff; the Prüfer surface, which has no countable basis; the
  Möbius strip, which has no orientation.
* Properties: a connected oriented surface is metrizable and has `n` distinct points in its interior
  for every `n`; there are exactly two structures on such a surface.
* Links: on a compact manifold these structures are the structures of a compact connected oriented
  surface; the surfaces with charts in the plane, a half-plane or a quadrant are the connected
  oriented surfaces with corners of factorization homology that have a countable basis.
-/

namespace FurtherTheorems.ConnectedSurfaceSanity

open scoped Manifold ContDiff

universe u

/-! ### Examples -/

/-- Example.  The plane with its standard orientation is a connected oriented surface, and it is not
compact. -/
theorem exists_plane :
    (∃ T : ConnectedSurface (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      T.orientation = Manifold.Orientation.euclidean 2) ∧
      ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨⟨Manifold.Orientation.euclidean 2, finrank_euclideanSpace_fin, inferInstance, inferInstance,
    inferInstance⟩, rfl⟩, not_compactSpace_iff.2 inferInstance⟩

/-- Example (a surface with boundary).  The closed unit disc with its standard orientation is a
connected oriented surface, and its boundary is the unit circle. -/
theorem exists_disc :
    (∃ T : ConnectedSurface (𝓡∂ 2) (Manifold.ClosedBall 2),
      T.orientation = Manifold.ClosedBall.orientation 2) ∧
      (𝓡∂ 2).boundary (Manifold.ClosedBall 2) = {x | ‖x.val‖ = 1} :=
  ⟨⟨⟨Manifold.ClosedBall.orientation 2, finrank_euclideanSpace_fin, inferInstance, inferInstance,
    inferInstance⟩, rfl⟩, Manifold.ClosedBall.boundary_eq⟩

/-- Example (a surface with boundary that is not compact).  The strip `ℝ × [0, 1]`, with the product
of the orientations of the line and of the interval, is a connected oriented surface. -/
theorem exists_strip :
    (∃ T : ConnectedSurface ((𝓡 1).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 1) × Set.Icc (0 : ℝ) 1),
      T.orientation = (Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.icc 0 1)) ∧
      ¬ CompactSpace (EuclideanSpace ℝ (Fin 1) × Set.Icc (0 : ℝ) 1) ∧
      (((𝓡 1).prod (𝓡∂ 1)).boundary (EuclideanSpace ℝ (Fin 1) × Set.Icc (0 : ℝ) 1)).Nonempty := by
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  refine ⟨⟨⟨(Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.icc 0 1), by simp,
    inferInstance, inferInstance, inferInstance⟩, rfl⟩, fun h => ?_, ?_⟩
  · have h' := isCompact_range (continuous_fst (X := EuclideanSpace ℝ (Fin 1))
      (Y := Set.Icc (0 : ℝ) 1))
    rw [Prod.range_fst] at h'
    exact not_compactSpace_iff.2 inferInstance ⟨h'⟩
  · rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨(0, ⊥), Set.mem_univ _, Set.mem_insert _ _⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Example.  A connected open subset of a connected oriented surface is a connected oriented
surface, with the same orientation. -/
theorem exists_opens (T : ConnectedSurface I S) (U : TopologicalSpace.Opens S)
    (hU : IsConnected (U : Set S)) :
    ∃ T' : ConnectedSurface I U, T'.orientation = T.orientation.restrictOpens U := by
  have := T.t2Space
  have := T.secondCountableTopology
  exact ⟨⟨T.orientation.restrictOpens U, T.finrank_eq_two, inferInstance, inferInstance,
    isConnected_iff_connectedSpace.1 hU⟩, rfl⟩

/-! ### Non-examples -/

/-- Non-example (connectedness).  The disjoint union of two non-empty surfaces carries no structure
of a connected oriented surface. -/
theorem isEmpty_sum {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
    [Nonempty S] [Nonempty S'] : IsEmpty (ConnectedSurface I (S ⊕ S')) :=
  ⟨fun T => by
    have := T.connectedSpace
    rcases isClopen_iff.1 (⟨isClosed_range_inl, isOpen_range_inl⟩ :
      IsClopen (Set.range (Sum.inl : S → S ⊕ S'))) with h | h
    · exact (Set.range_nonempty (Sum.inl : S → S ⊕ S')).ne_empty h
    · obtain ⟨x, hx⟩ := h ▸ Set.mem_univ (Sum.inr (Classical.arbitrary S') : S ⊕ S')
      exact Sum.inl_ne_inr hx⟩

end General

/-- Non-example.  The empty surface, as the empty open subset of the plane, is not a connected
oriented surface. -/
theorem isEmpty_bot :
    IsEmpty (ConnectedSurface (𝓡 2)
      (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨fun T => T.connectedSpace.toNonempty.elim fun x => x.2⟩

/-- Non-example (dimension).  The interval `[0, 1]` is connected and oriented, but of dimension
one. -/
theorem isEmpty_interval : IsEmpty (ConnectedSurface (𝓡∂ 1) (Set.Icc (0 : ℝ) 1)) :=
  ⟨fun T => absurd (finrank_euclideanSpace_fin.symm.trans T.finrank_eq_two) (by norm_num)⟩

/-- Non-example (dimension).  The three-dimensional space is connected and oriented, but not of
dimension two. -/
theorem isEmpty_space : IsEmpty (ConnectedSurface (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⟨fun T => absurd (finrank_euclideanSpace_fin.symm.trans T.finrank_eq_two) (by norm_num)⟩

/-- Non-example (orientation).  The open Möbius strip carries no structure of a connected oriented
surface. -/
theorem isEmpty_moebiusStrip : IsEmpty (ConnectedSurface 𝓘(ℝ, ℝ × ℝ) Manifold.MoebiusStrip) :=
  ⟨fun T => Manifold.MoebiusStrip.not_exists_coherent_orientation
    ⟨T.orientation.toFun, T.orientation.locally_const⟩⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-! ### Properties -/

/-- Property.  The model vector space of a connected oriented surface has finite dimension. -/
theorem finiteDimensional (T : ConnectedSurface I S) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by rw [T.finrank_eq_two]; norm_num)

/-- Property.  A connected oriented surface is metrizable. -/
theorem metrizableSpace (T : ConnectedSurface I S) : TopologicalSpace.MetrizableSpace S := by
  have := finiteDimensional T
  have := T.t2Space
  have := T.secondCountableTopology
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H S
  infer_instance

/-- Property (points of the interior).  A connected oriented surface has `n` distinct points in its
interior, for every `n`. -/
theorem exists_injective_mem_interior (T : ConnectedSurface I S) (n : ℕ) :
    ∃ x : Fin n → S, Function.Injective x ∧ ∀ i, x i ∈ I.interior S := by
  have := T.connectedSpace.toNonempty
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [T.finrank_eq_two]; norm_num)
  exact I.exists_injective_mem_interior n

/-- Value.  A connected oriented surface has exactly two structures of a connected oriented surface:
its orientation and the reversed one. -/
theorem natCard_eq_two (T : ConnectedSurface I S) : Nat.card (ConnectedSurface I S) = 2 := by
  have := finiteDimensional T
  have := T.connectedSpace
  rw [← T.orientation.card_eq_two]
  exact Nat.card_congr
    { toFun := fun T' => T'.orientation
      invFun := fun o =>
        ⟨o, T.finrank_eq_two, T.t2Space, T.secondCountableTopology, T.connectedSpace⟩
      left_inv := fun T' => by cases T'; rfl
      right_inv := fun _ => rfl }

/-! ### Links -/

/-- Link (compact surfaces).  On a compact manifold the structures of a connected oriented surface
are the structures of a compact connected oriented surface, with the same orientation. -/
theorem exists_equiv_compactConnectedOriented [CompactSpace S] :
    ∃ e : ConnectedSurface I S ≃ Surface.CompactConnectedOriented I S,
      ∀ T, (e T).orientation = T.orientation :=
  ⟨{ toFun := fun T => ⟨T.orientation, T.finrank_eq_two, T.t2Space, inferInstance, T.connectedSpace⟩
     invFun := fun T => ⟨T.orientation, T.finrank_eq_two, T.t2Space, by
        have : FiniteDimensional ℝ E :=
          Module.finite_of_finrank_pos (by rw [T.finrank_eq_two]; norm_num)
        have := I.secondCountableTopology
        exact ChartedSpace.secondCountable_of_sigmaCompact H S, T.connectedSpace⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

end General

/-- Link.  A connected oriented surface with charts in the plane, a half-plane or a quadrant is an
oriented surface with corners, with the same smooth structure and the same orientation. -/
theorem exists_surface {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    (hI : ∃ σ : Finset (Fin 2), Set.range I = {y | ∀ i ∈ σ, 0 ≤ y i}) {S : Type u}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (T : ConnectedSurface I S) :
    ∃ (M : FactorizationHomology.Surface.{u} false) (e : M ≃ₘ^∞⟮M.corners, I⟯ S),
      M.orientation.Preserves T.orientation e := by
  have := T.t2Space
  have := metrizableSpace T
  let _ := TopologicalSpace.metrizableSpaceMetric S
  exact ⟨⟨S, H, I, hI, T.orientation⟩, Diffeomorph.refl _ _ _, T.orientation.preserves_id_self⟩

/-- Link.  A connected oriented surface with corners that has a countable basis is a connected
oriented surface, with the same orientation. -/
theorem exists_of_surface (M : FactorizationHomology.Surface false) [ConnectedSpace M]
    [SecondCountableTopology M] :
    ∃ T : ConnectedSurface M.corners M, T.orientation = M.orientation :=
  ⟨⟨M.orientation, finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance⟩, rfl⟩

/-- Non-example (countable basis).  The Prüfer surface, a connected oriented surface in all other
respects, is not one. -/
theorem isEmpty_pruferSurface :
    IsEmpty (ConnectedSurface (FactorizationHomology.orthantCorners ({1} : Finset (Fin 2)))
      FactorizationHomology.PruferSurface) :=
  ⟨fun T => by
    have := metrizableSpace T
    let _ := TopologicalSpace.metrizableSpaceMetric FactorizationHomology.PruferSurface
    exact FactorizationHomology.PruferSurface.not_paracompactSpace inferInstance⟩

/-- Non-example (Hausdorff spaces).  The plane with a doubled line, the product of the line with two
origins and a line, carries no structure of a connected oriented surface. -/
theorem isEmpty_doubledLine :
    IsEmpty (ConnectedSurface ((𝓡 1).prod (𝓡 1)) (TwoOriginLine × EuclideanSpace ℝ (Fin 1))) :=
  ⟨fun T => by
    have := T.t2Space
    exact TwoOriginLine.not_t2Space
      (isEmbedding_prodMkLeft (X := TwoOriginLine) (0 : EuclideanSpace ℝ (Fin 1))).t2Space⟩

end FurtherTheorems.ConnectedSurfaceSanity
