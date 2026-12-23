/-
Tests for the moves of the genus zero Lego game.
-/
import Canon.BordismPresentation.GenusZero
import Canon.BordismPresentation.GenusZero.Witnesses.FusionEdge
import Canon.BordismPresentation.GenusZero.Witnesses.NonAdjacent
import Canon.BordismPresentation.GenusZero.Witnesses.SMoveNotPlanar
import Canon.BordismPresentation.GenusZero.Witnesses.TwistEdge
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Surface.LegoGraph.Sanity

/-!
# Tests for the graph of twist, braiding and fusion moves

* The graph is the part of the Lego graph without S-moves: its edges are Lego edges, and every
  other Lego edge comes from an S-move.
* The homeomorphisms which fix the boundary and keep the orientation act on it.
* Example: the standard and the braided marking of the pair of pants are joined, both ways, and
  so are the standard marking and its image under a twist which fixes the boundary, and on the
  four-holed sphere two markings whose curves differ.
* Non-example: no vertex is joined to itself, the class of seams around both holes is no
  vertex, and on the four-holed sphere two different vertices are not joined; on the one-holed
  torus two vertices joined by an S-move in the Lego graph are not joined here.
-/

namespace BordismPresentation.GenusZeroSanity

open scoped Manifold ContDiff
open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Property. Every edge is an edge of the Lego graph. -/
theorem le_legoGraph (X : ESurface I S) : planarMoveGraph X ≤ legoGraph X := by
  intro a b h
  simp only [planarMoveGraph, SimpleGraph.fromRel_adj] at h
  simp only [legoGraph, SimpleGraph.fromRel_adj]
  obtain ⟨hne, ⟨M, M', hM, hM', hm⟩ | ⟨M, M', hM, hM', hm⟩⟩ := h
  · exact ⟨hne, .inl ⟨M, M', hM, hM', hm.imp_right (Or.imp_right Or.inl)⟩⟩
  · exact ⟨hne, .inr ⟨M, M', hM, hM', hm.imp_right (Or.imp_right Or.inl)⟩⟩

/-- Property. An edge of the Lego graph is an edge here, unless an S-move gives it. -/
theorem adj_or_exists_sMove {X : ESurface I S} {a b : StandardMarkingClass X}
    (h : (legoGraph X).Adj a b) :
    (planarMoveGraph X).Adj a b ∨ ∃ M M' : Marking X, M.IsSMove M' ∧
      (M.toClass = a.1 ∧ M'.toClass = b.1 ∨ M.toClass = b.1 ∧ M'.toClass = a.1) := by
  simp only [legoGraph, SimpleGraph.fromRel_adj] at h
  simp only [planarMoveGraph, SimpleGraph.fromRel_adj]
  obtain ⟨hne, ⟨M, M', hM, hM', hm⟩ | ⟨M, M', hM, hM', hm⟩⟩ := h
  all_goals rcases hm with hm | hm | hm | hm
  · exact .inl ⟨hne, .inl ⟨M, M', hM, hM', .inl hm⟩⟩
  · exact .inl ⟨hne, .inl ⟨M, M', hM, hM', .inr (.inl hm)⟩⟩
  · exact .inl ⟨hne, .inl ⟨M, M', hM, hM', .inr (.inr hm)⟩⟩
  · exact .inr ⟨M, M', hm, .inl ⟨hM, hM'⟩⟩
  · exact .inl ⟨hne, .inr ⟨M, M', hM, hM', .inl hm⟩⟩
  · exact .inl ⟨hne, .inr ⟨M, M', hM, hM', .inr (.inl hm)⟩⟩
  · exact .inl ⟨hne, .inr ⟨M, M', hM, hM', .inr (.inr hm)⟩⟩
  · exact .inr ⟨M, M', hm, .inr ⟨hM, hM'⟩⟩

/-- Non-example. No vertex is joined to itself. -/
theorem not_adj_self (X : ESurface I S) (a : StandardMarkingClass X) :
    ¬ (planarMoveGraph X).Adj a a :=
  SimpleGraph.irrefl _

open PantsModel MarkingSanity

/-- Property. The orientation-preserving homeomorphisms fixing the boundary act on the graph: two
classes are joined exactly when their images are. -/
theorem adj_classImage_iff [T2Space S] {X : ESurface I S}
    (h : homeoGroup X.orientation (∅ : Set S)) {a b : StandardMarkingClass X} :
    (planarMoveGraph X).Adj (classImage h a) (classImage h b) ↔ (planarMoveGraph X).Adj a b := by
  refine ⟨fun e => ?_, adj_classImage h⟩
  have e' := adj_classImage h⁻¹ e
  rwa [← classImage_mul, ← classImage_mul, inv_mul_cancel, classImage_one, classImage_one] at e'

/-- Example. Two markings of the pair of pants without curves, one with the standard seams and
one with their half twisted images, are joined, both ways. -/
theorem exists_adj_halfTwisted :
    ∃ (a b : StandardMarkingClass eSurface) (M N : Marking eSurface),
      M.toClass = a.1 ∧ M.curves = ∅ ∧
        M.seams = (fun s => lift '' s) '' Planar.standardSeams ∧
      N.toClass = b.1 ∧ N.curves = ∅ ∧
        N.seams = (fun s => lift '' (Planar.halfTwist '' s)) '' Planar.standardSeams ∧
      (planarMoveGraph eSurface).Adj a b ∧ (planarMoveGraph eSurface).Adj b a := by
  have h : (planarMoveGraph eSurface).Adj
      (⟨_, standardMarking, rfl, isStandard_standardMarking⟩ : StandardMarkingClass eSurface)
      ⟨_, braidedMarking, rfl, isStandard_braidedMarking⟩ := by
    simp only [planarMoveGraph]
    exact ⟨fun e => toClass_braidedMarking_ne (congrArg Subtype.val e),
      .inr ⟨_, _, rfl, rfl, .inr (.inl LegoGraphSanity.isBraidingMove_braided)⟩⟩
  refine ⟨_, _, standardMarking, braidedMarking, rfl, rfl, rfl, rfl, rfl, ?_, h, h.symm⟩
  exact Set.image_image _ _ _

/-- Example. Two markings of the pair of pants without curves, one with the standard seams and
the other its image under a homeomorphism fixing the boundary, are joined: their classes
differ. -/
theorem exists_adj_fixing_image :
    ∃ (a b : StandardMarkingClass eSurface) (M N : Marking eSurface),
      M.toClass = a.1 ∧ M.curves = ∅ ∧
        M.seams = (fun s => lift '' s) '' Planar.standardSeams ∧
      N.toClass = b.1 ∧
      (∃ k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants), Marking.IsImage k M N) ∧
      (planarMoveGraph eSurface).Adj a b := by
  obtain ⟨N, hN, hsN, -, hne, hk⟩ := TwistEdge.exists_twist_changing_class
  refine ⟨⟨_, standardMarking, rfl, isStandard_standardMarking⟩, ⟨_, N, rfl, hsN⟩,
    standardMarking, N, rfl, rfl, rfl, rfl, hk, ?_⟩
  simp only [planarMoveGraph]
  exact ⟨fun e => hne (congrArg Subtype.val e), .inl ⟨_, _, rfl, rfl, .inl hN⟩⟩

/-- Example. On the four-holed sphere two vertices are joined although no homeomorphism fixing the
boundary carries the curves of one onto those of the other. -/
theorem exists_adj_curves_ne :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (X : ESurface (𝓡∂ 2) S)
      (a b : StandardMarkingClass X) (M N : Marking X), M.toClass = a.1 ∧ N.toClass = b.1 ∧
        (∀ k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary S), (fun c => k '' c) '' M.curves ≠ N.curves) ∧
        (planarMoveGraph X).Adj a b := by
  obtain ⟨M, N, hM, hN, hf, hne, hk⟩ := FusionEdge.exists_fusion_changing_curves
  refine ⟨FusionWitness.Sphere4, _, _, inferInstance, inferInstance, FusionWitness.eSurface,
    (⟨_, M, rfl, hM⟩ : StandardMarkingClass FusionWitness.eSurface), ⟨_, N, rfl, hN⟩, M, N,
    rfl, rfl, hk, ?_⟩
  simp only [planarMoveGraph]
  exact ⟨fun e => hne (congrArg Subtype.val e), .inl ⟨_, _, rfl, rfl, .inr (.inr hf)⟩⟩

/-- Non-example. The class of seams around both holes of the pair of pants is no vertex. -/
theorem exists_marking_notMem_vertices :
    ∃ M : Marking eSurface, ∀ a : StandardMarkingClass eSurface, a.1 ≠ M.toClass :=
  LegoGraphSanity.exists_marking_notMem_standardMarkingClass

/-- Non-example. Different vertices need not be joined: on the four-holed sphere, standard and half
twisted seams in both pieces give two vertices which no single move joins. -/
theorem exists_ne_not_adj :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (X : ESurface (𝓡∂ 2) S)
      (a b : StandardMarkingClass X), a ≠ b ∧ ¬ (planarMoveGraph X).Adj a b := by
  obtain ⟨a, b, h⟩ := NonAdjacent.exists_not_adj
  exact ⟨_, _, _, _, _, _, a, b, h⟩

/-- Non-example. The S-move is absent: on the one-holed torus two vertices are joined in the Lego
graph and are not joined here. -/
theorem exists_legoGraph_adj_not_adj :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (X : ESurface (𝓡∂ 2) S)
      (a b : StandardMarkingClass X), (legoGraph X).Adj a b ∧ ¬ (planarMoveGraph X).Adj a b := by
  obtain ⟨a, b, h⟩ := SMoveNotPlanar.exists_legoGraph_adj_not_adj
  exact ⟨OneHoledTorus.Body, _, _, inferInstance, inferInstance, OneHoledTorus.eSurface, a, b, h⟩

end BordismPresentation.GenusZeroSanity
