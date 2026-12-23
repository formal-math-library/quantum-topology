/-
Tests for the space cellulated by plaquette curves.
-/
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreCharts
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.MiddleCharts
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.VertexChart
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCellulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualSpace
import Canon.CombinatorialMap.PlaquetteSystem.CellulatedSpace.Sanity
import Canon.LatticeConjectures.PlaquetteCurves.Sanity

/-!
# Tests for cellulated spaces

* On a plaquette system the changes of flags and the space are those of the plaquette system
  (`change_ofSystem`, `cellulatedSpace_ofSystem`), so the faces of the theta graph give the
  three-sphere (`nonempty_homeomorph_sphere`), with the corners identified as in that cellulation
  (`mk_corner_eq_iff`).
* For any plaquette curves the changes are involutions without fixed flags and the space is
  Hausdorff; for a cellulation it is `ℝ³` near every centre of a three-cell and near every vertex,
  also when the cells are not embedded (`exists_isOpenEmbedding_centre`,
  `exists_isOpenEmbedding_vertex`), and so everywhere (`exists_isOpenEmbedding_point`); the
  tetrahedra take signs that every gluing reverses (`exists_sign_change`).
* The first two vertices of the tetrahedra are the vertices and edges of the one-skeleton
  (`mk_vertex_edge_eq_iff`), the third are the two-cells and the last the three-cells
  (`natCard_twoCell_centres`, `natCard_threeCell_centres`); an inner point of a tetrahedron is on
  it alone (`mk_inner_eq_iff`).
* The resolved dual cellulation of every triangulated closed oriented three-manifold gives the
  manifold back (`exists_homeomorph_dual_triangulation`), and the change of the edge always ends
  at the next middle of an edge on the curve (`change_edge_next_middle`).
* The segments from the middle of an edge to the centre of a two-cell are one for each passage of
  the two-cell along the edge (`mk_passage_eq_iff`).
* Each passage along an edge gives four flags (`natCard_flag_bridge`), and on non-regular
  cellulations the changes follow the curves and the circle round an edge
  (`change_bridge`, `change_projective`), gluing the tetrahedra as in the subdivision of a
  closed manifold (`change_change`).
-/

namespace LatticeConjectures

open CombinatorialMapB

namespace CellulatedSpaceTest

open ThetaSphere DumbbellCurves Dumbbell SimplexGluing Function LatticeConjectures.Modular

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- The changes of a flag of a plaquette system are those defined there. -/
theorem change_ofSystem (S : Γ.PlaquetteSystem P) (i : Fin 4) (f : S.Flag) :
    (ofSystem S).change i f = S.change i f := by
  obtain ⟨⟨⟨d, c, top, k⟩, h⟩, side⟩ := f
  obtain rfl : c = false := h
  fin_cases i
  · rfl
  · have h := (ofSystem S).cornerStep_card_side (⟨⟨d, false, top, k⟩, rfl⟩, side)
    exact ((ofSystem S).otherEdge_eq_iterate_cornerStep _ h).trans (Eq.symm (dif_pos h))
  · cases side <;> rfl
  · rfl

/-- The space of a plaquette system is the space defined there. -/
theorem cellulatedSpace_ofSystem (S : Γ.PlaquetteSystem P) :
    (ofSystem S).cellulatedSpace = S.cellulatedSpace := by
  have h : (ofSystem S).change = S.change := funext fun i => funext (change_ofSystem S i)
  change TopCat.of (SimplexGluing.Space (ofSystem S).change) = _
  rw [h]
  rfl

/-- The space is the gluing of simplices along the changes of flags that its proofs use. -/
theorem cellulatedSpace_eq_gluing (L : PlaquetteCurves Γ P) :
    L.cellulatedSpace = TopCat.of (SimplexGluing.Space L.change) :=
  rfl

/-- There are finitely many tetrahedra, so the space is compact. -/
theorem compactSpace_cellulatedSpace (L : PlaquetteCurves Γ P) :
    CompactSpace L.cellulatedSpace :=
  Quot.compactSpace

/-- Without plaquettes there is no tetrahedron. -/
theorem isEmpty_cellulatedSpace (L : PlaquetteCurves Γ P) [IsEmpty P] :
    IsEmpty L.cellulatedSpace :=
  ⟨fun q => Quot.inductionOn (motive := fun _ => False) q fun a =>
    (L.cover a.1.1.1).exists.elim fun p _ => isEmptyElim p⟩

/-- The boundaries of the faces of the theta graph cellulate the three-sphere. -/
theorem nonempty_homeomorph_sphere :
    Nonempty ((ofSystem facialSystem).cellulatedSpace ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [cellulatedSpace_ofSystem]
  exact CombinatorialMapB.CellulatedSpaceTest.nonempty_homeomorph_sphere

/-- The corners numbered `i` of two tetrahedra of the theta cellulation are the same point
exactly when their flags have the same entry `i`. -/
theorem mk_corner_eq_iff (i : Fin 4) (f g : (ofSystem facialSystem).Flag) :
    (ofSystem facialSystem).toCellulatedSpace f (tetrahedronCorner i) =
        (ofSystem facialSystem).toCellulatedSpace g (tetrahedronCorner i) ↔
      flagEntry i (flagEquiv f) = flagEntry i (flagEquiv g) := by
  have h : (ofSystem facialSystem).change = facialSystem.change :=
    funext fun j => funext (change_ofSystem facialSystem j)
  refine Iff.trans ?_ (CombinatorialMapB.CellulatedSpaceTest.mk_corner_eq_iff i f g)
  change SimplexGluing.mk (ofSystem facialSystem).change _ _ =
      SimplexGluing.mk (ofSystem facialSystem).change _ _ ↔ _
  rw [h]
  rfl

/-- A tetrahedron shares the facet opposite to its vertex `i` with that of the changed flag. -/
theorem toCellulatedSpace_change (L : PlaquetteCurves Γ P) {f g : L.Flag} {i : Fin 4}
    (h : L.change i f = g) (t : stdSimplex ℝ (Fin 4)) (ht : (t : Fin 4 → ℝ) i = 0) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g t :=
  Quot.sound ⟨i, h.symm, rfl, ht⟩

/-- Where both sheets of an edge carry points, the last of one sheet is followed by the last of
the other and the first is preceded by the first, and their tetrahedra share facets. -/
theorem change_sheets :
    (ofSystem sheetsSystem).change 2 (⟨⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, rfl⟩, true) =
        (⟨⟨0, false, false, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, true) ∧
      (ofSystem sheetsSystem).change 2
          (⟨⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, rfl⟩, false) =
        (⟨⟨0, false, false, ⟨0, Nat.two_pos⟩⟩, rfl⟩, false) ∧
      ∀ t : stdSimplex ℝ (Fin 4), (t : Fin 4 → ℝ) 2 = 0 →
        (ofSystem sheetsSystem).toCellulatedSpace
            (⟨⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, rfl⟩, true) t =
          (ofSystem sheetsSystem).toCellulatedSpace
            (⟨⟨0, false, false, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, true) t :=
  ⟨rfl, rfl, toCellulatedSpace_change _ rfl⟩

/-- Two loops that pass a corner together keep their order there, and their tetrahedra share
facets. -/
theorem change_doubleLinked :
    (∀ (s : Bool) (i : Fin 2),
      (ofSystem doubleLinkedSystem).change 1 (⟨⟨0, false, true, i⟩, rfl⟩, s) =
        (⟨⟨1, false, false, i⟩, rfl⟩, s)) ∧
      ∀ (s : Bool) (i : Fin 2) (t : stdSimplex ℝ (Fin 4)), (t : Fin 4 → ℝ) 1 = 0 →
        (ofSystem doubleLinkedSystem).toCellulatedSpace (⟨⟨0, false, true, i⟩, rfl⟩, s) t =
          (ofSystem doubleLinkedSystem).toCellulatedSpace
            (⟨⟨1, false, false, i⟩, rfl⟩, s) t :=
  have h : ∀ (s : Bool) (i : Fin 2),
      (ofSystem doubleLinkedSystem).change 1 (⟨⟨0, false, true, i⟩, rfl⟩, s) =
        (⟨⟨1, false, false, i⟩, rfl⟩, s) := fun s i => (change_ofSystem _ _ _).trans
    (CombinatorialMapB.CellulatedSpaceTest.change_doubleLinkedSystem s i)
  ⟨h, fun s i => toCellulatedSpace_change _ (h s i)⟩

/-- Each of the five passages along edges of `bridge` gives a flag for each end and each side,
the two passages along the bridge included. -/
theorem natCard_flag_bridge : Nat.card bridge.Flag = 20 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- At the first vertex the flag along the curve goes from the bridge to the first loop, with the
other side; round the bridge the two passages follow each other, and the tetrahedra of one
passage are glued to those of the other. -/
theorem change_bridge :
    (∀ s, bridge.change 1 (⟨⟨2, false, true, ⟨0, Nat.two_pos⟩⟩, rfl⟩, s) =
        (⟨⟨1, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, !s)) ∧
      bridge.change 2 (⟨⟨2, false, true, ⟨0, Nat.two_pos⟩⟩, rfl⟩, true) =
        (⟨⟨2, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, false) ∧
      bridge.change 2 (⟨⟨2, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, true) =
        (⟨⟨2, false, true, ⟨0, Nat.two_pos⟩⟩, rfl⟩, false) ∧
      bridge.change 0 (⟨⟨2, false, true, ⟨0, Nat.two_pos⟩⟩, rfl⟩, true) =
        (⟨⟨3, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, false) ∧
      ∀ t : stdSimplex ℝ (Fin 4), (t : Fin 4 → ℝ) 2 = 0 →
        bridge.toCellulatedSpace (⟨⟨2, false, true, ⟨0, Nat.two_pos⟩⟩, rfl⟩, true) t =
          bridge.toCellulatedSpace
            (⟨⟨2, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, false) t := by
  refine ⟨?_, by rfl, by rfl, by rfl, toCellulatedSpace_change _ rfl⟩
  intro s
  refine (bridge.otherEdge_eq (k := 0) _ (fun j hj => absurd hj j.not_lt_zero) ?_).trans ?_
  all_goals revert s; decide +kernel

/-- Across two corners, down and up, a flag of `projective` comes back to the top sheet of the
same edge with the other side, and the two tetrahedra share a facet. -/
theorem change_projective (s : Bool) :
    projective.change 1 (⟨⟨4, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, s) =
        (⟨⟨5, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, !s) ∧
      ∀ t : stdSimplex ℝ (Fin 4), (t : Fin 4 → ℝ) 1 = 0 →
        projective.toCellulatedSpace
            (⟨⟨4, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, s) t =
          projective.toCellulatedSpace
            (⟨⟨5, false, true, ⟨1, Nat.one_lt_two⟩⟩, rfl⟩, !s) t := by
  refine and_iff_left_of_imp (fun h => toCellulatedSpace_change _ h) |>.2 ?_
  refine (projective.otherEdge_eq (k := 2) _ (fun j hj => ?_) ?_).trans ?_
  · revert s; interval_cases j <;> decide +kernel
  all_goals revert s; decide +kernel

/-- For any plaquette curves every facet is shared by exactly two different tetrahedra: the
changes are involutions without fixed flags, and an inner point of a facet is on those two
alone. -/
theorem change_change (L : PlaquetteCurves Γ P) (i : Fin 4) (f : L.Flag) :
    L.change i (L.change i f) = f ∧ L.change i f ≠ f ∧
      ∀ g t, (∀ j, (t : stdSimplex ℝ (Fin 4)).1 j = 0 ↔ j = i) →
        (L.toCellulatedSpace f t = L.toCellulatedSpace g t ↔ g = f ∨ g = L.change i f) := by
  refine ⟨L.involutive_change i f, L.change_ne i f, fun g t ht => ?_⟩
  refine ⟨fun h => ?_, ?_⟩
  · have hS := ((L.toCellulatedSpace_eq_iff f g t t).1 h).2
    have key : ∀ a b : L.Flag, changeSetoid L.change {j | (t : Fin 4 → ℝ) j = 0} a b →
        (a = f ∨ a = L.change i f ↔ b = f ∨ b = L.change i f) := fun a b hab =>
      Iff.of_eq <| changeSetoid_induction L.change (fun x => x = f ∨ x = L.change i f)
        (fun j hj x => by
          obtain rfl : j = i := (ht j).1 hj
          simp only [eq_iff_iff]
          constructor <;> rintro (e | e)
          · exact Or.inr (by rw [← e, L.involutive_change j x])
          · exact Or.inl ((L.involutive_change j).injective e)
          · exact Or.inr (congrArg _ e)
          · exact Or.inl (by rw [e, L.involutive_change j f])) hab
    exact (key f g hS).1 (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact toCellulatedSpace_change L rfl t ((ht i).2 rfl)

/-- The space is Hausdorff, and two points are glued only if they have the same coordinates. -/
theorem t2Space_cellulatedSpace (L : PlaquetteCurves Γ P) :
    T2Space L.cellulatedSpace ∧ ∀ f g t u,
      L.toCellulatedSpace f t = L.toCellulatedSpace g u → t = u :=
  ⟨inferInstance, fun f g t u h => ((L.toCellulatedSpace_eq_iff f g t u).1 h).1⟩

/-- Near the centre of every three-cell of a cellulation, regular or not, the space is `ℝ³`: a
point off the two-skeleton has an open neighbourhood homeomorphic to it. -/
theorem exists_isOpenEmbedding_centre [Fintype D] [Finite V] [Fintype E]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) (f : L.Flag)
    (t : stdSimplex ℝ (Fin 4)) (ht : 0 < (t : Fin 4 → ℝ) 3) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      Topology.IsOpenEmbedding b ∧ L.toCellulatedSpace f t ∈ Set.range b := by
  obtain ⟨b, hb, -, -, hmem⟩ := L.exists_centreCharts hL
  exact ⟨_, hb _, hmem f t ht⟩

/-- The space of a cellulation is a three-manifold: every point, on an edge or in a two-cell as
well, has an open neighbourhood homeomorphic to `ℝ³`. -/
theorem exists_isOpenEmbedding_point [Fintype D] [Finite V] [Fintype E]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) (y : L.cellulatedSpace) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      Topology.IsOpenEmbedding b ∧ y ∈ Set.range b :=
  L.exists_chart hL y

/-- The tetrahedra of any plaquette curves have orientations that agree across every facet: a
sign of the flags is reversed by all four changes. -/
theorem exists_sign_change [Fintype D] (L : PlaquetteCurves Γ P) :
    ∃ s : L.Flag → Bool, ∀ i f, s (L.change i f) = !s f :=
  ⟨L.flagSign, fun i f => L.flagSign_change i f⟩

/-- In particular this holds for the projective space, where a two-cell runs twice along an
edge. -/
theorem exists_isOpenEmbedding_projective (f : projective.Flag)
    (t : stdSimplex ℝ (Fin 4)) (ht : 0 < (t : Fin 4 → ℝ) 3) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → projective.cellulatedSpace,
      Topology.IsOpenEmbedding b ∧ projective.toCellulatedSpace f t ∈ Set.range b :=
  exists_isOpenEmbedding_centre projective PlaquetteCurvesTest.projective_isCellulation f t ht

/-- The walk along a curve from a flag always comes to the middle of an edge, the first one that it
reaches, and the change of the edge is the flag there, never the flag itself. -/
theorem change_edge_next_middle [Fintype D] (L : PlaquetteCurves Γ P) (f : L.Flag) :
    ∃ k, (∀ j, j < k → (L.next^[j + 1] f.1.1).2.1 = true) ∧
      (L.next^[k + 1] f.1.1).2.1 = false ∧
      (L.change 1 f).1.1 = L.chord (L.next^[k] f.1.1) ∧
      L.change 1 f ≠ f ∧ ∀ t : stdSimplex ℝ (Fin 4), (t : Fin 4 → ℝ) 1 = 0 →
        L.toCellulatedSpace f t = L.toCellulatedSpace (L.change 1 f) t := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  refine ⟨k, hk, hend, ?_, L.change_ne 1 f, toCellulatedSpace_change L rfl⟩
  change (L.otherEdge f).1.1 = _
  rw [L.otherEdge_eq f hk hend]

/-- Near every vertex of a cellulation the space is `ℝ³` as well, also where an edge ends twice at
one vertex. -/
theorem exists_isOpenEmbedding_vertex [Fintype D] [Finite V]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) (f : L.Flag)
    (t : stdSimplex ℝ (Fin 4)) (ht : 0 < (t : Fin 4 → ℝ) 0) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      Topology.IsOpenEmbedding b ∧ L.toCellulatedSpace f t ∈ Set.range b :=
  L.exists_vertexChart hL.1 f t ht

/-- In a cellulation, regular or not, the vertices and the edges of the cellulated space are
those of the one-skeleton: two tetrahedra have one first vertex exactly when their flags are at
one vertex of `Γ`, and one second vertex exactly when they are at one edge. -/
theorem mk_vertex_edge_eq_iff [Fintype D] (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (f g : L.Flag) :
    (L.toCellulatedSpace f (tetrahedronCorner 0) = L.toCellulatedSpace g (tetrahedronCorner 0) ↔
        Γ.vert f.1.1.1 = Γ.vert g.1.1.1) ∧
      (L.toCellulatedSpace f (tetrahedronCorner 1) = L.toCellulatedSpace g (tetrahedronCorner 1) ↔
        Γ.edge f.1.1.1 = Γ.edge g.1.1.1) := by
  have hzero : ∀ k : Fin 4, {j | (tetrahedronCorner k : Fin 4 → ℝ) j = 0} = {j | j ≠ k} :=
    fun k => Set.ext fun j =>
      ⟨fun hj e => one_ne_zero ((tetrahedronCorner_apply_self k).symm.trans (e ▸ hj)),
        tetrahedronCorner_apply_ne⟩
  have hend : ∀ x : L.Flag, (L.otherEnd x).1.1.1 = Γ.flip x.1.1.1 := by
    rintro ⟨⟨⟨d, c, t, k⟩, hc⟩, s⟩
    obtain rfl : c = false := hc
    rfl
  have hedge : ∀ x : L.Flag, Γ.vert (L.otherEdge x).1.1.1 = Γ.vert x.1.1.1 := by
    intro x
    obtain ⟨k, hk, hend⟩ := L.exists_next_middle x
    rw [L.otherEdge_eq x hk hend]
    have hy : ∀ n ≤ k, Γ.vert (L.chord (L.next^[n] x.1.1)).1 = Γ.vert x.1.1.1 := by
      intro n hn
      induction n with
      | zero => exact L.chord_vert _
      | succ n ih =>
        have h := hk n hn
        rw [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at h
        rw [iterate_succ_apply', L.chord_vert, ← ih (Nat.le_of_succ_le hn),
          PlaquetteCurves.next]
        generalize L.chord (L.next^[n] x.1.1) = y at h ⊢
        obtain ⟨d, c, t, i⟩ := y
        obtain rfl : c = true := h
        rfl
    exact hy k le_rfl
  constructor <;> rw [L.toCellulatedSpace_eq_iff, hzero]
  · refine ⟨fun h => changeSetoid_induction L.change (fun x => Γ.vert x.1.1.1)
      (fun j hj x => ?_) h.2, fun h => ⟨rfl, L.hasConnectedLinks hL.1 f g h⟩⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hedge x
    · exact congrArg Γ.vert (L.dart_change (i := 2) (Or.inl rfl) x)
    · exact congrArg Γ.vert (L.dart_change (i := 3) (Or.inr rfl) x)
  · refine ⟨fun h => changeSetoid_induction L.change (fun x => Γ.edge x.1.1.1)
      (fun j hj x => ?_) h.2, fun h => ⟨rfl, ?_⟩⟩
    · fin_cases j
      · exact ((Γ.edge_eq_iff _ _).2 (Or.inr (hend x))).symm
      · exact absurd rfl hj
      · exact congrArg Γ.edge (L.dart_change (i := 2) (Or.inl rfl) x)
      · exact congrArg Γ.edge (L.dart_change (i := 3) (Or.inr rfl) x)
    · have hmono : changeSetoid L.change {2, 3} ≤ changeSetoid L.change {j | j ≠ 1} :=
        changeSetoid_mono L.change (by rintro j (rfl | rfl) <;> decide)
      rcases (Γ.edge_eq_iff _ _).1 h with e | e
      · exact hmono (L.changeSetoid_of_dart_eq f g e.symm)
      · exact (changeSetoid L.change _).trans'
          (changeSetoid_change L.change (i := 0) (show (0 : Fin 4) ≠ 1 by decide) f)
          (hmono (L.changeSetoid_of_dart_eq (L.otherEnd f) g ((hend f).trans e.symm)))

/-- Each passage of a two-cell along an edge has a segment of its own from the middle of the edge
to the centre of the two-cell: inner points of two such segments are equal only at one passage. -/
theorem mk_passage_eq_iff (L : PlaquetteCurves Γ P) (f g : L.Flag)
    (t : stdSimplex ℝ (Fin 4)) (ht : ∀ j, (t : Fin 4 → ℝ) j = 0 ↔ j = 0 ∨ j = 3) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g t ↔
      g.1.1 = f.1.1 ∨ g.1.1 = joinPoint f.1.1 := by
  rw [L.toCellulatedSpace_eq_iff, show {i | (t : Fin 4 → ℝ) i = 0} = {0, 3} from Set.ext ht]
  have h₀ : ∀ x : L.Flag, (L.change 0 x).1.1 = joinPoint x.1.1 := by
    rintro ⟨⟨⟨d, c, top, k⟩, hc⟩, s⟩
    obtain rfl : c = false := hc
    rfl
  constructor
  · rintro ⟨-, h⟩
    refine (Iff.of_eq (changeSetoid_induction L.change
      (fun x => x.1.1 = f.1.1 ∨ x.1.1 = joinPoint f.1.1) ?_ h)).1 (Or.inl rfl)
    rintro j (rfl | rfl) x
    · rw [h₀]
      refine propext ⟨?_, ?_⟩ <;> rintro (e | e)
      · exact Or.inr (by rw [← e, joinPoint_joinPoint])
      · exact Or.inl (by rw [← joinPoint_joinPoint x.1.1, e, joinPoint_joinPoint])
      · exact Or.inr (congrArg _ e)
      · exact Or.inl (by rw [e, joinPoint_joinPoint])
    · rfl
  · have hside : ∀ x y : L.Flag, x.1.1 = y.1.1 → changeSetoid L.change {0, 3} x y := by
      rintro ⟨x, s⟩ ⟨y, s'⟩ e
      obtain rfl := Subtype.ext e
      obtain rfl | rfl : s' = s ∨ s' = !s := by cases s <;> cases s' <;> decide
      · exact (changeSetoid L.change _).refl' _
      · exact changeSetoid_change L.change (show (3 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) by simp) _
    rintro (e | e)
    · exact ⟨rfl, hside f g e.symm⟩
    · exact ⟨rfl, (changeSetoid L.change _).trans'
        (changeSetoid_change L.change (show (0 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) by simp) f)
        (hside _ g ((h₀ f).trans e.symm))⟩

/-- An inner point of a tetrahedron is on that tetrahedron alone. -/
theorem mk_inner_eq_iff (L : PlaquetteCurves Γ P) (f g : L.Flag) {t : stdSimplex ℝ (Fin 4)}
    (ht : ∀ j, (t : Fin 4 → ℝ) j ≠ 0) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g t ↔ f = g := by
  refine ⟨fun h => changeSetoid_induction L.change id (fun i hi => absurd hi (ht i))
    ((L.toCellulatedSpace_eq_iff f g t t).1 h).2, fun h => h ▸ rfl⟩

/-- The vertices of one kind are the classes of flags joined by the other three changes. -/
theorem natCard_range_corner (L : PlaquetteCurves Γ P) (k : Fin 4) :
    Nat.card (Set.range fun f => L.toCellulatedSpace f (tetrahedronCorner k)) =
      Nat.card (Quotient (changeSetoid L.change {j | j ≠ k})) := by
  have hzero : {j | (tetrahedronCorner k : Fin 4 → ℝ) j = 0} = {j | j ≠ k} :=
    Set.ext fun j => ⟨fun hj e => one_ne_zero ((tetrahedronCorner_apply_self k).symm.trans
      (e ▸ hj)), tetrahedronCorner_apply_ne⟩
  have h : ∀ f g, L.toCellulatedSpace f (tetrahedronCorner k) =
      L.toCellulatedSpace g (tetrahedronCorner k) ↔ changeSetoid L.change {j | j ≠ k} f g := by
    intro f g
    rw [L.toCellulatedSpace_eq_iff, hzero]
    exact and_iff_right rfl
  exact (Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun f => (⟨_, f, rfl⟩ : Set.range fun f => L.toCellulatedSpace f (tetrahedronCorner k)))
    fun a b hab => Subtype.ext ((h a b).2 hab))
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b e =>
      Quotient.sound ((h a b).1 (congrArg Subtype.val e)),
      fun ⟨_, f, hf⟩ => ⟨Quotient.mk _ f, Subtype.ext hf⟩⟩)).symm

/-- The third vertices of the tetrahedra are the two-cells: one for each plaquette, however often
its curve passes an edge. -/
theorem natCard_twoCell_centres [Fintype D] (L : PlaquetteCurves Γ P) :
    Nat.card (Set.range fun f => L.toCellulatedSpace f (tetrahedronCorner 2)) = Nat.card P := by
  rw [natCard_range_corner]
  let S : Set (Fin 4) := {j | j ≠ 2}
  have h0 : ∀ f : L.Flag, changeSetoid L.change S f (L.change 0 f) :=
    changeSetoid_change _ (by decide : (0 : Fin 4) ≠ 2)
  have h3 : ∀ x s s', changeSetoid L.change S (x, s) (x, s') := by
    intro x s s'
    rcases Bool.eq_or_eq_not s' s with rfl | rfl
    · exact (changeSetoid L.change S).refl' _
    · exact changeSetoid_change L.change (S := S) (i := 3) (by decide : (3 : Fin 4) ≠ 2) (x, s)
  have walk : ∀ n (f g : L.Flag), g.1.1 = L.next^[n] f.1.1 → changeSetoid L.change S f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f g hg
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨x, s⟩ := f
        obtain ⟨y, s'⟩ := g
        obtain rfl : y = x := Subtype.ext hg
        exact h3 _ _ _
      obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
      have hkn : k + 1 ≤ n := by
        by_contra h
        have h' := hk (n - 1) (by omega)
        rw [Nat.sub_add_cancel hn, ← hg, g.1.2] at h'
        exact Bool.false_ne_true h'
      have hx : (L.change 0 (L.change 1 f)).1.1 = L.next^[k + 1] f.1.1 := by
        rw [show L.change 1 f = L.otherEdge f from rfl, L.otherEdge_eq f hk hend,
          show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq]
        exact (iterate_succ_apply' L.next k f.1.1).symm
      refine (changeSetoid L.change S).trans' ((changeSetoid L.change S).trans'
        (changeSetoid_change L.change (S := S) (i := 1) (by decide : (1 : Fin 4) ≠ 2) f)
        (h0 _)) (ih (n - (k + 1)) (by omega) _ g ?_)
      rw [hx, ← iterate_add_apply, Nat.sub_add_cancel hkn]
      exact hg
  have hcurve : ∀ i ∈ S, ∀ f, pointCurve L (L.change i f).1.1 = pointCurve L f.1.1 := by
    intro i hi f
    have hjoin : ∀ x, pointCurve L (L.chord x) = pointCurve L x := fun x => pointCurve_chord x
    have hjp : ∀ x, pointCurve L (joinPoint x) = pointCurve L x := fun x => pointCurve_joinPoint x
    fin_cases i
    · change pointCurve L (L.otherEnd f).1.1 = _
      rw [L.otherEnd_eq]
      exact hjp _
    · change pointCurve L (L.otherEdge f).1.1 = _
      obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
      rw [L.otherEdge_eq f hk hend]
      refine (hjoin _).trans ?_
      clear hk hend
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', PlaquetteCurves.next, hjp, hjoin, ih]
    · exact absurd rfl hi
    · rfl
  have hstart : ∀ f : L.Flag, changeSetoid L.change S
      (⟨L.start (pointCurve L f.1.1), L.start_mid _⟩, true) f := by
    intro f
    rcases entersAt_pointCurve f.1.1 with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact walk n _ _ hn.symm
    · refine (changeSetoid L.change S).trans' (walk (n + 1) _ (L.change 0 f) ?_)
        ((changeSetoid L.change S).symm' (h0 f))
      rw [show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq, iterate_succ_apply',
        show L.next^[n] (L.start (pointCurve L f.1.1)) = L.chord f.1.1 from hn, PlaquetteCurves.next,
        L.chord_chord]
  exact Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun f => pointCurve L f.1.1) fun a b h =>
      changeSetoid_induction L.change (fun f => pointCurve L f.1.1) hcurve h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b e => Quotient.sound
      ((changeSetoid L.change S).trans' ((changeSetoid L.change S).symm' (hstart a))
        ((congrArg (fun p => changeSetoid L.change S
          (⟨L.start p, L.start_mid p⟩, true) b) e).mpr (hstart b))),
      fun p => ⟨Quotient.mk _ (⟨L.start p, L.start_mid p⟩, true),
        eq_pointCurve (Or.inl ⟨0, rfl⟩)⟩⟩)

/-- The last vertices of the tetrahedra of a cellulation are its three-cells: one for each piece
of the surface cut along the curves. -/
theorem natCard_threeCell_centres [Fintype D] [Finite V] [Fintype E] (L : PlaquetteCurves Γ P)
    (hL : L.IsCellulation) :
    Nat.card (Set.range fun f => L.toCellulatedSpace f (tetrahedronCorner 3)) =
      Nat.card (Quot L.AreAdjacent) := by
  rw [natCard_range_corner]
  have hlink := L.hasConnectedLinks hL.1
  have hmid := L.mid_ne_zero_of_hasPassage hL.1
  obtain ⟨e, he, -⟩ := PlaquetteCurves.exists_piece_map hlink hmid
  have h := PlaquetteCurves.card_flag_add_le_corners hlink hmid hL.2
  have h' := FlagSurface.sum_two_mul_card_corners_le (c := L.change) (ε := L.flagSign)
    Fin.castSucc PlaquetteCurves.image_castSucc_ne.2.2.2 (fun i => L.involutive_change _)
    (fun i => L.flagSign_change _)
  have : Finite (Quot L.AreAdjacent) := Finite.of_surjective _ Quot.mk_surjective
  exact le_antisymm (Nat.card_le_card_of_surjective e he) (by omega)

section DualTriangulation

open scoped Manifold

/-- The dual cellulation of any triangulation of a closed oriented three-manifold gives the
manifold back: two resolved vertices for each tetrahedron, a two-cell for each edge and a
three-cell for each vertex. -/
theorem exists_homeomorph_dual_triangulation {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (o : Manifold.Orientation (𝓡 3) Y) (τ : TriangulationB Y) (hτ : τ.IsOfClass (𝓡 3) 1) :
    ∃ (D V E F P : Type) (_ : Finite D) (_ : DecidableEq D) (Γ : CombinatorialMapB D V E F)
      (L : PlaquetteCurves Γ P),
      L.IsCellulation ∧ Nonempty (Y ≃ₜ L.cellulatedSpace) ∧
        Nat.card V = 2 * Nat.card (τ.Simplex 3) ∧ Nat.card P = Nat.card (τ.Simplex 1) ∧
        Nat.card (Quot L.AreAdjacent) = τ.numVertices := by
  classical
  obtain ⟨oτ, -⟩ := hτ.exists_orientation_isFundamental o (d := 2) finrank_euclideanSpace_fin
  obtain ⟨G, hG⟩ := exists_isGluingOf.{0} τ hτ o oτ
  let φ : Tet.{0} τ ≃ τ.Simplex 3 := Equiv.ulift.trans τ.ordTetrahedronEquiv
  have : Finite (Tet.{0} τ) := Finite.of_equiv _ φ.symm
  refine ⟨_, _, _, _, _, inferInstance, inferInstance, _, ofSystem G.dualSystem,
    hG.isCellulation_dualSystem hτ o, hG.nonempty_homeomorph_cellulatedSpace hτ, ?_, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_congr φ, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      mul_comm]
  · rw [Nat.card_congr (Equiv.ofBijective _ (IsGluingOf.plaquetteEdge_bijective hτ hG)),
      Nat.card_congr τ.ordEdgeEquiv]
  · exact natCard_pieces_eq_numVertices hG fun v χ hχ s₁ s₂ h₁ h₂ =>
      eq_of_eq_across_triangles hτ
        (⟨{v}, τ.complex.singleton_mem v, Finset.card_singleton v⟩ : τ.Simplex 0) χ
        (fun s s' i i' h hm => hχ s s' i i' h (Finset.singleton_subset_iff.1 hm)) s₁ s₂
        (Finset.singleton_subset_iff.2 h₁) (Finset.singleton_subset_iff.2 h₂)

end DualTriangulation

end CellulatedSpaceTest

end LatticeConjectures
