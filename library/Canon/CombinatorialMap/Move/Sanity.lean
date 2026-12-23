import Canon.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.CombinatorialMap.VertexErasureChord

/-!
# Tests for the moves between cell decompositions

The examples are maps of the sphere with few darts: four edges between two vertices become the
theta graph when one edge is erased, the theta graph becomes two edges between two vertices,
and these become a loop when a vertex is erased; the theta graph with an edge cut in two
becomes the theta graph again when the middle vertex is erased. The theta graph on the torus
and a single edge have no edge that can be erased, a loop is never erased, whether it is alone
at its vertex or not, and the theta graph has no vertex that can be erased.

The move M1 is wider than in Balsam and Kirillov in one way, with an example: the middle vertex
of a path is erased, with one face on both sides. A test gives the condition under which the two
faces at an erased vertex are different. When the two neighbours of the erased vertex are
different vertices, as on the path, the erasure is a composite of moves as in Balsam and
Kirillov; when they are one vertex it is the move of Kirillov, which makes a loop.

The general tests say what the cells of the new map are: erasing an edge keeps the vertices,
loses one edge and makes one face of two; erasing a vertex loses one vertex, makes one edge of
two and keeps the faces. So the Euler characteristic does not change. The new map is determined
by the old one and the erased dart.
-/

namespace CombinatorialMapB

namespace MoveTest

universe u

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-! ### Erasing an edge: examples -/

/-- Four edges between two vertices of the sphere, with the edge of the dart `3` erased, are
the theta graph: the dart after `2` at its vertex is now `0`. -/
theorem quadSphere_isEdgeErasure :
    quadSphere.IsEdgeErasure thetaSphere ![0, 1, 2, 4, 5, 6] 3 :=
  quadSphere_isEdgeErasure_thetaSphere

/-- The theta graph on the sphere with the edge of the dart `2` erased is the map of two edges
between two vertices. -/
theorem thetaSphere_isEdgeErasure :
    thetaSphere.IsEdgeErasure bigonSphere ![0, 1, 3, 4] 2 :=
  thetaSphere_isEdgeErasure_bigonSphere

/-- No loop of the figure eight on the sphere is erased, although each has two different faces
on its two sides and shares its vertex with another loop: a loop is not a regular edge. -/
theorem not_isEdgeErasure_figureEightSphere {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 4) (d : Fin 4) :
    ¬ figureEightSphere.IsEdgeErasure M' ι d :=
  fun h => h.vert_ne (Subsingleton.elim _ _)

/-- When the edge of the dart `2` of the theta graph is erased, the two faces `1` and `2` on
its two sides become the face `1` of the new map, and the face `0` stays the face `0`. -/
theorem thetaSphere_faceMap :
    thetaSphere_isEdgeErasure_bigonSphere.faceMap 0 = 0 ∧
      thetaSphere_isEdgeErasure_bigonSphere.faceMap 1 = 1 ∧
      thetaSphere_isEdgeErasure_bigonSphere.faceMap 2 = 1 :=
  ⟨thetaSphere_isEdgeErasure_bigonSphere.faceMap_face 0,
    thetaSphere_isEdgeErasure_bigonSphere.faceMap_face 1,
    thetaSphere_isEdgeErasure_bigonSphere.faceMap_face 2⟩

/-- The theta graph on the torus has a single face, which lies on both sides of every edge:
no edge of it can be erased. -/
theorem not_isEdgeErasure_thetaTorus {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 6) (d : Fin 6) :
    ¬ thetaTorus.IsEdgeErasure M' ι d :=
  fun h => h.face_ne (Subsingleton.elim _ _)

/-- A single edge on the sphere has the same face on both sides: it cannot be erased. -/
theorem not_isEdgeErasure_segmentSphere {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 2) (d : Fin 2) :
    ¬ segmentSphere.IsEdgeErasure M' ι d :=
  fun h => h.face_ne (Subsingleton.elim _ _)

/-- A loop on the sphere has two different faces on its two sides, but it is not erased: its
two ends are at one vertex. -/
theorem not_isEdgeErasure_loopSphere {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 2) (d : Fin 2) :
    ¬ loopSphere.IsEdgeErasure M' ι d :=
  fun h => h.vert_ne (Subsingleton.elim _ _)

/-- Erasing an edge of the theta graph on the sphere never gives two loops on two spheres,
whatever the naming of the darts: that map has four faces. -/
theorem not_isEdgeErasure_thetaSphere_twoLoopSpheres (ι : Fin 4 → Fin 6) (d : Fin 6) :
    ¬ thetaSphere.IsEdgeErasure twoLoopSpheres ι d := by
  intro h
  have h1 := h.card_face
  simp at h1

/-! ### Erasing an edge: the cells of the new map -/

/-- Erasing an edge keeps the number of vertices. -/
theorem card_vert_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) : Nat.card V' = Nat.card V :=
  h.card_vert

/-- Erasing an edge lowers the number of edges by one. -/
theorem card_edge_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) :
    Nat.card E' + 1 = Nat.card E :=
  h.card_edge

/-- Erasing an edge lowers the number of faces by one: the two faces at the edge become one. -/
theorem card_face_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) :
    Nat.card F' + 1 = Nat.card F :=
  h.card_face

/-- Erasing an edge does not change the Euler characteristic. -/
theorem euler_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) :
    (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' = Nat.card V - Nat.card E + Nat.card F :=
  h.card_sub_card_add_card

/-- Two darts of the new map lie at one vertex exactly when they do in the old map. -/
theorem vert_eq_iff_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) (x y : D') :
    M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y) :=
  h.vert_eq_iff x y

/-- Two darts of the new map lie on one face exactly when they did in the old map, or each of
them lay on one of the two faces at the erased edge. -/
theorem face_eq_iff_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) (x y : D') :
    M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) ∨
      ((M.face d = M.face (ι x) ∨ M.face (M.flip d) = M.face (ι x)) ∧
        (M.face d = M.face (ι y) ∨ M.face (M.flip d) = M.face (ι y))) :=
  h.face_eq_iff x y

/-- The edges of the new map are the edges of the old map other than the erased one. -/
theorem range_edgeMap_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) :
    Set.range h.edgeMap = {M.edge d}ᶜ :=
  h.range_edgeMap

/-- The new map is determined by the old map, the erased dart and the naming of the darts. -/
theorem rot_flip_eq_of_isEdgeErasure {V'' E'' F'' : Type u}
    {M'' : CombinatorialMapB D' V'' E'' F''} (h : M.IsEdgeErasure M' ι d)
    (h' : M.IsEdgeErasure M'' ι d) : M'.rot = M''.rot ∧ M'.flip = M''.flip :=
  ⟨h.rot_eq h', h.flip_eq h'⟩

/-- No vertex is erased with a regular edge between two different faces: each vertex of the old
map is the vertex of a dart of the new map. -/
theorem vert_surjective_of_isEdgeErasure (h : M.IsEdgeErasure M' ι d) :
    Function.Surjective fun x => M.vert (ι x) :=
  h.vert_surjective

/-! ### Erasing a vertex: examples -/

/-- The theta graph with the edge `2` cut in two by a vertex, with that vertex erased, is the
theta graph: the darts `2` and `5` are the two ends of one edge again. -/
theorem subdividedThetaSphere_isVertexErasure :
    subdividedThetaSphere.IsVertexErasure thetaSphere ![0, 1, 2, 3, 4, 5] 6 :=
  subdividedThetaSphere_isVertexErasure_thetaSphere

/-- Two edges between two vertices of the sphere, with one of the two vertices erased, are a
loop. -/
theorem bigonSphere_isVertexErasure : bigonSphere.IsVertexErasure loopSphere ![0, 1] 2 :=
  bigonSphere_isVertexErasure_loopSphere

/-- A path with three vertices on the sphere, with the middle vertex erased, is a single edge.
The path has one face, which lies on both sides of the erased vertex: the two faces at an
erased vertex need not be different. -/
theorem pathSphere_isVertexErasure :
    pathSphere.IsVertexErasure segmentSphere ![0, 3] 1 ∧
      pathSphere.face 1 = pathSphere.face (pathSphere.rot 1) :=
  ⟨IsVertexErasure.of_checks _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), Subsingleton.elim _ _⟩

/-- When the far ends of the two edges at the erased vertex lie at different vertices, the move
is a composite of moves as in Balsam and Kirillov, whether or not the two faces at the vertex are
different: a new edge is put in, the vertex is erased between two different faces, and the new
edge is erased. -/
theorem exists_composite_of_isVertexErasure (h : M.IsVertexErasure M' ι d)
    (hv : M.vert (M.flip d) ≠ M.vert (M.flip (M.rot d))) :
    ∃ (V₂ E₂ F₂ V₃ E₃ F₃ : Type u) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂)
      (M₃ : CombinatorialMapB (D' ⊕ Bool) V₃ E₃ F₃),
      M₂.IsEdgeErasure M Sum.inl (Sum.inr false) ∧
        M₂.IsVertexErasure M₃ (Sum.map ι id) (Sum.inl d) ∧
        M₂.face (Sum.inl d) ≠ M₂.face (M₂.rot (Sum.inl d)) ∧
        M₃.IsEdgeErasure M' Sum.inl (Sum.inr false) :=
  h.exists_composite hv

/-- The middle vertex of the path, with one face on both sides, has its neighbours at two
different vertices, so its erasure is such a composite. -/
theorem pathSphere_composite :
    ∃ (V₂ E₂ F₂ V₃ E₃ F₃ : Type) (M₂ : CombinatorialMapB (Fin 4 ⊕ Bool) V₂ E₂ F₂)
      (M₃ : CombinatorialMapB (Fin 2 ⊕ Bool) V₃ E₃ F₃),
      M₂.IsEdgeErasure pathSphere Sum.inl (Sum.inr false) ∧
        M₂.IsVertexErasure M₃ (Sum.map ![0, 3] id) (Sum.inl 1) ∧
        M₂.face (Sum.inl 1) ≠ M₂.face (M₂.rot (Sum.inl 1)) ∧
        M₃.IsEdgeErasure segmentSphere Sum.inl (Sum.inr false) :=
  pathSphere_isVertexErasure.1.exists_composite (by decide)

/-- When the middle vertex of the cut edge is erased, the two edges `2` and `3` at it become
the edge `2` of the theta graph, and the edges `0` and `1` stay. -/
theorem subdividedThetaSphere_edgeMap :
    subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap 0 = 0 ∧
      subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap 1 = 1 ∧
      subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap 2 = 2 ∧
      subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap 3 = 2 :=
  ⟨subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap_edge 0,
    subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap_edge 1,
    subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap_edge 2,
    subdividedThetaSphere_isVertexErasure_thetaSphere.edgeMap_edge 5⟩

/-- The two vertices of the theta graph have three darts each: no vertex of it can be
erased. -/
theorem not_isVertexErasure_thetaSphere {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 6) (d : Fin 6) :
    ¬ thetaSphere.IsVertexErasure M' ι d := by
  intro h
  have h1 : ∀ a : Fin 6, thetaSphere.rot (thetaSphere.rot a) ≠ a := by decide
  exact h1 d h.rot_rot

/-- The vertex of a loop on the sphere has two darts, but they are the two ends of the same
edge: the vertex cannot be erased. -/
theorem not_isVertexErasure_loopSphere {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 2) (d : Fin 2) :
    ¬ loopSphere.IsVertexErasure M' ι d := by
  intro h
  have h1 : ∀ a : Fin 2, loopSphere.rot a = loopSphere.flip a := by decide
  exact h.rot_ne_flip (h1 d)

/-- The two vertices of a single edge on the sphere have one dart each: neither can be
erased. -/
theorem not_isVertexErasure_segmentSphere {D' V' E' F' : Type} [Finite D']
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → Fin 2) (d : Fin 2) :
    ¬ segmentSphere.IsVertexErasure M' ι d := by
  intro h
  have h1 : ∀ a : Fin 2, segmentSphere.rot a = a := by decide
  exact h.rot_ne (h1 d)

/-! ### Erasing a vertex: the cells of the new map -/

/-- Erasing a vertex lowers the number of vertices by one. -/
theorem card_vert_of_isVertexErasure (h : M.IsVertexErasure M' ι d) :
    Nat.card V' + 1 = Nat.card V :=
  h.card_vert

/-- Erasing a vertex lowers the number of edges by one: the two edges at the vertex become
one. -/
theorem card_edge_of_isVertexErasure (h : M.IsVertexErasure M' ι d) :
    Nat.card E' + 1 = Nat.card E :=
  h.card_edge

/-- Erasing a vertex keeps the number of faces. -/
theorem card_face_of_isVertexErasure (h : M.IsVertexErasure M' ι d) :
    Nat.card F' = Nat.card F :=
  h.card_face

/-- Erasing a vertex does not change the Euler characteristic. -/
theorem euler_of_isVertexErasure (h : M.IsVertexErasure M' ι d) :
    (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' = Nat.card V - Nat.card E + Nat.card F :=
  h.card_sub_card_add_card

/-- The far ends of the two edges at the erased vertex are the two ends of one edge of the
new map, from either side. -/
theorem flip_apply_of_isVertexErasure (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip (M.rot d)) : ι (M'.flip x) = M.flip d :=
  h.flip_apply_flip_rot x hx

/-- Two darts of the new map are ends of one edge exactly when they are in the old map, or
each of them is an end of one of the two edges at the erased vertex. -/
theorem edge_eq_iff_of_isVertexErasure (h : M.IsVertexErasure M' ι d) (x y : D') :
    M'.edge x = M'.edge y ↔ M.edge (ι x) = M.edge (ι y) ∨
      ((M.edge d = M.edge (ι x) ∨ M.edge (M.rot d) = M.edge (ι x)) ∧
        (M.edge d = M.edge (ι y) ∨ M.edge (M.rot d) = M.edge (ι y))) :=
  h.edge_eq_iff x y

/-- Two darts of the new map lie on one face exactly when they do in the old map. -/
theorem face_eq_iff_of_isVertexErasure (h : M.IsVertexErasure M' ι d) (x y : D') :
    M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) :=
  h.face_eq_iff x y

/-- The two faces at the erased vertex are different exactly when the edge of the new map
made of the two edges at that vertex has two different faces on its two sides. With this
condition the move is the move M1 of Balsam and Kirillov, in which the 2-cells at the erased
vertex are distinct. -/
theorem face_ne_iff_of_isVertexErasure (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip d) :
    M'.face x ≠ M'.face (M'.flip x) ↔ M.face d ≠ M.face (M.rot d) := by
  have h1 : M.rot.symm d = M.rot d := by
    rw [Equiv.symm_apply_eq, h.rot_rot]
  rw [Ne, Ne, h.face_eq_iff, hx, h.flip_apply_flip x hx, M.face_flip_eq d, M.face_flip_eq (M.rot d),
    Equiv.symm_apply_apply, h1, eq_comm]

/-- The vertices of the new map are the vertices of the old map other than the erased one. -/
theorem range_vertMap_of_isVertexErasure (h : M.IsVertexErasure M' ι d) :
    Set.range h.vertMap = {M.vert d}ᶜ :=
  h.range_vertMap

/-- The new map is determined by the old map, the erased dart and the naming of the darts. -/
theorem rot_flip_eq_of_isVertexErasure {V'' E'' F'' : Type u}
    {M'' : CombinatorialMapB D' V'' E'' F''} (h : M.IsVertexErasure M' ι d)
    (h' : M.IsVertexErasure M'' ι d) : M'.rot = M''.rot ∧ M'.flip = M''.flip :=
  ⟨h.rot_eq h', h.flip_eq h'⟩

end MoveTest

end CombinatorialMapB
