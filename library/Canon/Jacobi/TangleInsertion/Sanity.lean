import Canon.Jacobi.TangleInsertion
import Canon.Jacobi.VertexAction.Sanity
import Canon.Jacobi.Insertion.Sanity
import Canon.Jacobi.Vogel.Sanity
import Canon.Jacobi.TangleSpace.Sanity
import Canon.Lemmas.Jacobi.InsertAssoc
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.Triangle
import Canon.Lemmas.Jacobi.VogelOpen
import Canon.Lemmas.Jacobi.SO3Weight

/-!
# Tests for the vertex action on diagrams on a skeleton and on the Mercedes-Benz diagram

Inserting the tripod at a trivalent vertex gives the diagram back, so the unit of `Λ` acts as the
identity. A diagram in which an edge joins two of its three legs is inserted as zero, and so is a
diagram with a part that would not be joined to the skeleton. The vertex action is the insertion
in the graph followed by putting the result on the skeleton, and so it is the same at two
trivalent vertices joined by a chain of edges: on a diagram with a connected graph it does not
depend on the vertex, and it is the action of `Λ` on the graphs with free legs followed by putting
the result on the skeleton. A product of two elements of `Λ` acts one factor after the other, the
six ways of attaching an element of `Λ` at a vertex differ by signs, and the class of a connected
graph acts on a diagram with a connected graph by taking the place of the vertex. The vertex
action adds degrees: an element of `Λ` made of diagrams with `2n + 1` trivalent vertices sends a
diagram of degree `m` to the part of degree `m + n`.

The Mercedes-Benz diagram `t₁` has one trivalent vertex and three legs on the Wilson loop, and
the unit of `Λ` sends it to itself. By the STU relation `t₁` is the difference of the two chord
diagrams with two chords; it has degree two, it does not vanish as a closed diagram, the same
graph with free legs vanishes as an open diagram, and `t₁` changes sign when two of its legs
exchange their places on the loop. The triangle acts on it by a diagram with three trivalent
vertices, of degree three, which is neither zero nor `t₁`. The separating statements use the
weight system of the Lie algebra of the cross product, which takes the value `6` on `t₁`.
-/

namespace Jacobi

namespace TangleInsertionSanity

open TangleDiagram SmallDiagram

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind}

/-! ### Insertion at a trivalent vertex -/

/-- The insertion map on the class of a diagram with three legs: the class of the diagram with
the vertex replaced, when that diagram is formed. -/
theorem insertAt_cls_of_linked (D : TangleDiagram S) (v : D.V) {W : Type} [Fintype W]
    [DecidableEq W] {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (hl : (D.graph.replaceVertex v E hE).LegLinked) :
    (D.insertAt k v (E.cls k) : TangleSpace k κ) =
      TangleSpace.of k κ (D.withGraph (D.graph.replaceVertex v E hE) hl) := by
  rw [insertAt, LinearMap.comp_apply, Diagram.insertAt_cls,
    Diagram.insertCls_of_legsOnVertices _ _ hE, TangleSpace.ofGraph_cls κ D _ hl]

/-- The class of a diagram in which an edge joins two of the three legs is inserted as zero. -/
theorem insertAt_cls_of_not_legsOnVertices (D : TangleDiagram S) (v : D.V) {W : Type}
    [Fintype W] [DecidableEq W] {E : Diagram W (Fin 3)} (hE : ¬ E.LegsOnVertices) :
    (D.insertAt k v (E.cls k) : TangleSpace k κ) = 0 := by
  rw [insertAt, LinearMap.comp_apply, Diagram.insertAt_cls,
    Diagram.insertCls_of_not_legsOnVertices _ _ hE, map_zero]

/-- The class of a diagram is inserted as zero when the result has a trivalent vertex that no
chain of edges joins to a leg. -/
theorem insertAt_cls_of_not_linked (D : TangleDiagram S) (v : D.V) {W : Type} [Fintype W]
    [DecidableEq W] {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (hl : ¬ (D.graph.replaceVertex v E hE).LegLinked) :
    (D.insertAt k v (E.cls k) : TangleSpace k κ) = 0 := by
  rw [insertAt, LinearMap.comp_apply, Diagram.insertAt_cls,
    Diagram.insertCls_of_legsOnVertices _ _ hE, TangleSpace.ofGraph_cls_of_not κ D _ hl]

/-- The diagram with a vertex replaced has the legs of the old diagram, at the same places. -/
theorem replaceVertex_legs (D : TangleDiagram S) (v : D.V) {W : Type} [Fintype W] [DecidableEq W]
    (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (hl : (D.graph.replaceVertex v E hE).LegLinked) (s : S) :
    (D.withGraph (D.graph.replaceVertex v E hE) hl).legs s = D.legs s :=
  rfl

/-- After the tripod is inserted at a vertex, every trivalent vertex is still joined to a leg. -/
theorem replaceVertex_tripod_linked (D : TangleDiagram S) (v : D.V) :
    (D.graph.replaceVertex v Diagram.tripod Diagram.tripod_legsOnVertices).LegLinked := by
  refine (Diagram.legLinked_relabel_iff (Diagram.tripodInsertEquiv v)).mp ?_
  rw [Diagram.replaceVertex_tripod]
  exact D.linked_leg

/-- Inserting the tripod at a trivalent vertex gives a diagram identified with the old one. -/
theorem iso_replaceVertex_tripod (κ : S → SiteKind) (D : TangleDiagram S) (v : D.V) :
    Iso κ (D.withGraph (D.graph.replaceVertex v Diagram.tripod Diagram.tripod_legsOnVertices)
      (replaceVertex_tripod_linked D v)) D :=
  ⟨Diagram.tripodInsertEquiv v, Equiv.refl _, (Diagram.replaceVertex_tripod D.graph v).symm,
    fun s => SiteKind.SameLegs.of_eq _ (List.map_id (D.legs s)).symm⟩

/-- Inserting the tripod at a trivalent vertex gives the class of the diagram back. -/
theorem insertAt_tripod (D : TangleDiagram S) (v : D.V) :
    (D.insertAt k v (Diagram.tripod.cls k) : TangleSpace k κ) = TangleSpace.of k κ D := by
  rw [insertAt_cls_of_linked D v Diagram.tripod_legsOnVertices (replaceVertex_tripod_linked D v)]
  exact (TangleSpace.of_iso (iso_replaceVertex_tripod κ D v)).symm

/-! ### The vertex action -/

/-- The vertex action of an element of `Λ` is the insertion of that element. -/
theorem vertexAct_apply (D : TangleDiagram S) (v : D.V) (u : Lambda) :
    (D.vertexAct v u : TangleSpace ℚ κ) = D.insertAt ℚ v (Lambda.val u) :=
  rfl

/-- The unit of `Λ`, the tripod, acts as the identity at every trivalent vertex. -/
theorem vertexAct_one (D : TangleDiagram S) (v : D.V) :
    (D.vertexAct v 1 : TangleSpace ℚ κ) = TangleSpace.of ℚ κ D := by
  rw [vertexAct_apply, Lambda.val_one, insertAt_tripod]

/-! ### The vertex action does not depend on the vertex -/

section Skeleton

/-- A diagram is put on its own skeleton as itself. -/
theorem ofGraph_graph (D : TangleDiagram S) :
    TangleSpace.ofGraph κ D (D.graph.cls k) = TangleSpace.of k κ D := by
  rw [TangleSpace.ofGraph_cls κ D D.graph D.linked_leg]
  rfl

/-- The vertex action is the same at two trivalent vertices that a chain of edges joins. -/
theorem vertexAct_eq_of_linked (D : TangleDiagram S) {v w : D.V}
    (h : D.graph.Linked (Sum.inl v) (Sum.inl w)) (u : Lambda) :
    (D.vertexAct v u : TangleSpace ℚ κ) = D.vertexAct w u := by
  rw [vertexAct_apply, vertexAct_apply, insertAt, insertAt, LinearMap.comp_apply,
    LinearMap.comp_apply,
    Diagram.insertAt_eq_of_linked (Lambda.val u)
      (fun i j hij => by
        rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap hij, Units.neg_smul, one_smul])
      D.graph h]

/-- On a diagram with a connected graph the vertex action does not depend on the trivalent vertex
at which the element of `Λ` is inserted. -/
theorem vertexAct_eq_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) (v w : D.V)
    (u : Lambda) : (D.vertexAct v u : TangleSpace ℚ κ) = D.vertexAct w u :=
  vertexAct_eq_of_linked D (hD.2 _ _) u

/-- The vertex action is compatible with the product of `Λ`: to act by `x * y` at a trivalent
vertex, put a connected graph that represents `y` in place of the vertex and act by `x` at any
trivalent vertex of that graph. -/
theorem vertexAct_mul (D : TangleDiagram S) (v : D.V) (x y : Lambda) {W : Type} [Fintype W]
    [DecidableEq W] (E : Diagram W (Fin 3)) (hE : E.Connected)
    (hy : Lambda.val y = E.cls ℚ)
    (hl : (D.graph.replaceVertex v E hE.legsOnVertices).LegLinked)
    (w : W) :
    (D.vertexAct v (x * y) : TangleSpace ℚ κ) =
      (D.withGraph (D.graph.replaceVertex v E hE.legsOnVertices) hl).vertexAct (Sum.inl w) x := by
  have h : ((D.withGraph (D.graph.replaceVertex v E hE.legsOnVertices) hl).vertexAct (Sum.inl w) x : TangleSpace ℚ κ) =
      TangleSpace.ofGraph κ D ((D.graph.replaceVertex v E hE.legsOnVertices).insertAt ℚ (Sum.inl w)
        (Lambda.val x)) :=
    rfl
  rw [h, vertexAct_apply, insertAt, LinearMap.comp_apply, VogelSanity.val_mul_eq_insertAt x y E hE hy w,
    Diagram.insertAt_replaceVertex, LinearMap.comp_apply]

end Skeleton

/-! ### The vertex action and the action on graphs with free legs -/

/-- On a diagram with a connected graph the vertex action is the action of `Λ` on the class of the
graph among the graphs with free legs, followed by putting the result on the skeleton: the two
vertex actions agree. -/
theorem vertexAct_eq_ofGraph_act (D : TangleDiagram S) (hD : D.graph.Connected) (v : D.V)
    (u : Lambda) :
    (D.vertexAct v u : TangleSpace ℚ κ) =
      TangleSpace.ofGraph κ D (Lambda.act D.L u (D.graph.cls ℚ)) := by
  rw [vertexAct_apply, insertAt, LinearMap.comp_apply,
    VertexActionSanity.act_cls_eq_insertAt u D.graph hD v]

/-- An element of `Λ` changes sign when two of its legs are exchanged, so the six ways of
attaching it at a trivalent vertex differ by the signs of the permutations. -/
theorem insertAt_relabelLegs_val (D : TangleDiagram S) (v : D.V) (σ : Equiv.Perm (Fin 3))
    (u : Lambda) :
    (D.insertAt ℚ v (Space.relabelLegs ℚ σ (Lambda.val u)) : TangleSpace ℚ κ) =
      Equiv.Perm.sign σ • D.vertexAct v u := by
  rw [Lambda.relabelLegs_val, map_zsmul_unit, vertexAct_apply]

/-- In a diagram with a connected graph, a connected graph put in place of a trivalent vertex
leaves every trivalent vertex joined to a leg. -/
theorem replaceVertex_linked_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) (v : D.V)
    {W : Type} [Fintype W] [DecidableEq W] {E : Diagram W (Fin 3)} (hE : E.Connected) :
    (D.graph.replaceVertex v E hE.legsOnVertices).LegLinked := by
  intro u
  obtain ⟨l, -⟩ := D.linked_leg v
  exact ⟨l, (hD.replaceVertex v hE).2 _ _⟩

/-- On a diagram with a connected graph an element of `Λ` that is the class of a connected graph
acts by taking the place of the vertex: the value is the class of a diagram, and the zero values
of the insertion are not met. -/
theorem vertexAct_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) (v : D.V)
    (y : Lambda) {W : Type} [Fintype W] [DecidableEq W] (E : Diagram W (Fin 3))
    (hE : E.Connected) (hy : Lambda.val y = E.cls ℚ) :
    (D.vertexAct v y : TangleSpace ℚ κ) =
      TangleSpace.of ℚ κ (D.withGraph (D.graph.replaceVertex v E hE.legsOnVertices)
        (replaceVertex_linked_of_connected D hD v hE)) := by
  rw [vertexAct_apply, hy, insertAt_cls_of_linked D v hE.legsOnVertices
    (replaceVertex_linked_of_connected D hD v hE)]

/-! ### The Mercedes-Benz diagram -/

/-- The vertex action on the Mercedes-Benz diagram is the vertex action at its only trivalent
vertex, with values in the space of closed diagrams. -/
theorem mercedesAct_apply (u : Lambda) :
    mercedesAct u = (mercedesDiagram.vertexAct (0 : Fin 1) u : ClosedSpace ℚ) :=
  rfl

/-- The unit of `Λ` acts on the Mercedes-Benz diagram as the identity. -/
theorem vertexAct_mercedes_one :
    (mercedesDiagram.vertexAct (0 : Fin 1) 1 : ClosedSpace ℚ) =
      TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) mercedesDiagram :=
  vertexAct_one mercedesDiagram (0 : Fin 1)

/-- The unit of `Λ` goes to the Mercedes-Benz diagram `t₁`: the class of the diagram with one
trivalent vertex and three legs on the Wilson loop. -/
theorem mercedesAct_one :
    mercedesAct 1 = TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) mercedesDiagram :=
  vertexAct_mercedes_one

/-- The Mercedes-Benz diagram has one trivalent vertex and three legs, so it has degree two. -/
theorem mercedesAct_one_mem_degreePart :
    mercedesAct 1 ∈ TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.circle) 2 :=
  Submodule.subset_span ⟨mercedesDiagram, by decide, mercedesAct_one⟩

/-- The Mercedes-Benz diagram is the tripod of the small test diagrams. -/
theorem tripod_iso_mercedesDiagram (κ : Unit → SiteKind) : Iso κ tripod mercedesDiagram := by
  refine Iso.of_pair (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl _) (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, i⟩ | l <;> rfl
  · exact SiteKind.SameLegs.of_eq _ rfl

theorem tripodEdge_surjective : Function.Surjective tripodEdge := by
  decide

theorem tripodEdge_eq_iff : ∀ x y : HalfEdge (Fin 1) (Fin 3),
    tripodEdge x = tripodEdge y ↔ y = x ∨ y = Diagram.tripod.pair x := by
  decide

/-- The integral state sum on the Wilson loop of the Mercedes-Benz diagram, for the alternating
tensor on three colours. -/
theorem so3Sum_mercedesDiagram : mercedesDiagram.so3Sum (fun _ => so3Loop ℤ) = 6 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ mercedesDiagram tripodEdge tripodEdge_surjective
    tripodEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The weight system of the Lie algebra of the cross product takes the value `6` on the
Mercedes-Benz diagram. -/
theorem so3Closed_mercedesAct_one : so3Closed ℚ (mercedesAct 1) = 6 := by
  rw [mercedesAct_one, so3Closed_of_intCast, so3Sum_mercedesDiagram]
  norm_num

/-- The Mercedes-Benz diagram is not zero in the space of closed diagrams: the vertex action on
it is not the zero map. -/
theorem mercedesAct_one_ne_zero : mercedesAct 1 ≠ 0 := by
  intro h
  have h1 := congrArg (so3Closed ℚ) h
  rw [so3Closed_mercedesAct_one, map_zero] at h1
  norm_num at h1

/-- The Mercedes-Benz diagram with the legs `1` and `2` exchanged on the loop is identified with
the diagram with the cyclic order at its vertex reversed. -/
theorem permLegs_iso_swapSlots :
    Iso (fun _ : Unit => SiteKind.circle)
      (mercedesDiagram.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
      (mercedesDiagram.swapSlots (0 : Fin 1) 1 2) := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases v; fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 3), 1, 2]
      (([(0 : Fin 3), 1, 2].map (Equiv.swap (1 : Fin 3) 2)).map (Equiv.swap (1 : Fin 3) 2))
    exact ⟨0, by decide⟩

/-- Exchanging two legs of the Mercedes-Benz diagram on the Wilson loop changes its sign. -/
theorem of_permLegs_eq_neg_mercedesAct_one :
    (TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle)
        (mercedesDiagram.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) : ClosedSpace ℚ) =
      - mercedesAct 1 := by
  rw [mercedesAct_one,
    ← TangleSpace.of_swapSlots mercedesDiagram (0 : Fin 1) (i := 1) (j := 2) (by decide)]
  exact (TangleSpace.of_iso permLegs_iso_swapSlots).symm

/-- The place of the legs matters: with free legs instead of legs on the Wilson loop, the unit of
`Λ` sends the same diagram to its class as an open diagram, which is zero. -/
theorem vertexAct_mercedes_one_openSpace :
    (mercedesDiagram.vertexAct (0 : Fin 1) 1 : OpenSpace ℚ) =
        TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) mercedesDiagram ∧
      TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) mercedesDiagram = (0 : OpenSpace ℚ) := by
  refine ⟨vertexAct_one mercedesDiagram (0 : Fin 1), ?_⟩
  rw [TangleSpace.of_iso (tripod_iso_mercedesDiagram (fun _ : Unit => SiteKind.asterisk))]
  exact TangleSpaceTest.openSpace_tripod_eq_zero

/-- The graph of two chords side by side with the legs `1` and `2` merged. -/
def fuseGraph : Diagram (Option Empty) {l : Fin 4 // l ≠ 2} :=
  (parallelChords.fuse (1 : Fin 4) (2 : Fin 4) (by decide : (1 : Fin 4) ≠ 2)).graph

/-- The new vertex of the merged diagram is the vertex of the Mercedes-Benz diagram. -/
def fuseVertexEquiv : Option Empty ≃ Fin 1 where
  toFun _ := 0
  invFun _ := none
  left_inv x := by
    rcases x with _ | e
    · rfl
    · exact e.elim
  right_inv _ := Subsingleton.elim _ _

/-- The legs of the merged diagram as the legs of the Mercedes-Benz diagram: the new leg `1` is
the leg `0`, the leg `3` is the leg `1` and the leg `0` is the leg `2`. -/
def fuseLegEquiv : {l : Fin 4 // l ≠ 2} ≃ Fin 3 where
  toFun l := ![2, 0, 0, 1] l.1
  invFun i :=
    (![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩] : Fin 3 → {l : Fin 4 // l ≠ 2}) i
  left_inv := by decide
  right_inv := by decide

theorem fuseGraph_pair : ∀ x : HalfEdge (Option Empty) {l : Fin 4 // l ≠ 2},
    Diagram.tripod.pair (TangleDiagram.halfEdgeEquiv fuseVertexEquiv fuseLegEquiv x) =
      TangleDiagram.halfEdgeEquiv fuseVertexEquiv fuseLegEquiv (fuseGraph.pair x) := by
  decide

/-- Two chords side by side with two neighbouring legs of different chords merged form the
Mercedes-Benz diagram. -/
theorem fuse_iso_mercedesDiagram :
    Iso (fun _ : Unit => SiteKind.circle)
      (parallelChords.fuse (1 : Fin 4) (2 : Fin 4) (by decide : (1 : Fin 4) ≠ 2))
      mercedesDiagram := by
  refine Iso.of_pair fuseVertexEquiv fuseLegEquiv fuseGraph_pair (fun s => ?_)
  change List.IsRotated [(0 : Fin 3), 1, 2] [(2 : Fin 3), 0, 1]
  exact ⟨2, by decide⟩

/-- Two chords side by side with the legs `1` and `2` exchanged on the loop are two crossing
chords. -/
theorem permLegs_iso_crossedChords :
    Iso (fun _ : Unit => SiteKind.circle)
      (parallelChords.permLegs (Equiv.swap (1 : Fin 4) (2 : Fin 4))) crossedChords := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 4) (2 : Fin 4), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 4), 1, 2, 3]
      (([(0 : Fin 4), 1, 2, 3].map (Equiv.swap (1 : Fin 4) 2)).map (Equiv.swap (1 : Fin 4) 2))
    exact ⟨0, by decide⟩

/-- By the STU relation the Mercedes-Benz diagram is the difference of the two chord diagrams
with two chords: the chords side by side minus the crossing chords. -/
theorem mercedesAct_one_eq_sub :
    mercedesAct 1 =
      TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) parallelChords
        - TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) crossedChords := by
  rw [mercedesAct_one, TangleSpace.of_iso fuse_iso_mercedesDiagram,
    TangleSpace.of_iso permLegs_iso_crossedChords]
  exact TangleSpace.of_stu (k := ℚ) (κ := fun _ : Unit => SiteKind.circle) parallelChords
    (s := ()) (l₁ := [(0 : Fin 4)]) (l₂ := [(3 : Fin 4)]) (p := (1 : Fin 4)) (q := (2 : Fin 4))
    (by decide : (1 : Fin 4) ≠ 2) (Or.inr rfl) rfl

/-! ### Insertions in the Mercedes-Benz diagram -/

/-- A diagram in which an edge joins two of its three legs is inserted in the Mercedes-Benz
diagram as zero. -/
theorem insertAt_mercedes_lollipopStrut :
    (mercedesDiagram.insertAt ℚ (0 : Fin 1) (InsertionSanity.lollipopStrut.cls ℚ) :
      ClosedSpace ℚ) = (0 : ClosedSpace ℚ) :=
  insertAt_cls_of_not_legsOnVertices mercedesDiagram (0 : Fin 1)
    InsertionSanity.not_legsOnVertices_lollipopStrut

/-- Every leg of the tripod next to the theta graph is on the vertex of the tripod. -/
theorem tripodTheta_legsOnVertices : VogelSanity.tripodTheta.LegsOnVertices :=
  fun l => ⟨(0, l), rfl⟩

/-- In the Mercedes-Benz diagram with a tripod next to a theta graph in place of its vertex, no
chain of edges joins the vertices of the theta graph to a leg. -/
theorem replaceVertex_tripodTheta_not_linked :
    ¬ ∀ u : Fin 3 ⊕ {u : Fin 1 // u ≠ 0}, ∃ l : Fin 3,
      (Diagram.tripod.replaceVertex 0 VogelSanity.tripodTheta tripodTheta_legsOnVertices).Linked
        (Sum.inl u) (Sum.inr l) := by
  intro h
  obtain ⟨l, hl⟩ := h (Sum.inl 1)
  have step : ∀ x : HalfEdge (Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) (Fin 3),
      (Diagram.vertexOf x = Sum.inl (Sum.inl 1) ∨ Diagram.vertexOf x = Sum.inl (Sum.inl 2)) →
      (Diagram.vertexOf ((Diagram.tripod.replaceVertex 0 VogelSanity.tripodTheta
          tripodTheta_legsOnVertices).pair x) = Sum.inl (Sum.inl 1) ∨
        Diagram.vertexOf ((Diagram.tripod.replaceVertex 0 VogelSanity.tripodTheta
          tripodTheta_legsOnVertices).pair x) = Sum.inl (Sum.inl 2)) := by
    decide
  have key : ∀ a b, (Diagram.tripod.replaceVertex 0 VogelSanity.tripodTheta
      tripodTheta_legsOnVertices).Linked a b →
      (a = Sum.inl (Sum.inl 1) ∨ a = Sum.inl (Sum.inl 2)) →
      (b = Sum.inl (Sum.inl 1) ∨ b = Sum.inl (Sum.inl 2)) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih =>
      intro ha
      obtain ⟨x, rfl, rfl⟩ := hbc
      exact step x (ih ha)
  have h2 := key _ _ hl (Or.inl rfl)
  simp at h2

/-- A diagram is inserted as zero when a part of it would not be joined to the skeleton: the
tripod next to a theta graph is inserted in the Mercedes-Benz diagram as zero. -/
theorem insertAt_mercedes_tripodTheta :
    (mercedesDiagram.insertAt ℚ (0 : Fin 1) (VogelSanity.tripodTheta.cls ℚ) :
      ClosedSpace ℚ) = (0 : ClosedSpace ℚ) :=
  insertAt_cls_of_not_linked mercedesDiagram (0 : Fin 1) tripodTheta_legsOnVertices
    replaceVertex_tripodTheta_not_linked

/-- The graph of the Mercedes-Benz diagram with the triangle in place of its vertex. -/
def triangleGraph : Diagram (Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) (Fin 3) :=
  Diagram.tripod.replaceVertex 0 Diagram.triangle Diagram.triangle_legsOnVertices

/-- The edges of that graph, as a colouring of its half-edges: the edge of the leg `l` is `l`. -/
def triangleGraphEdge : HalfEdge (Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) (Fin 3) → Fin 6
  | Sum.inl (Sum.inl w, i) => ![![0, 3, 5], ![1, 4, 3], ![2, 5, 4]] w i
  | Sum.inl (Sum.inr _, _) => 0
  | Sum.inr l => ![0, 1, 2] l

theorem triangleGraphEdge_surjective : Function.Surjective triangleGraphEdge := by
  decide

theorem triangleGraphEdge_eq_iff : ∀ x y : HalfEdge (Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) (Fin 3),
    triangleGraphEdge x = triangleGraphEdge y ↔ y = x ∨ y = triangleGraph.pair x := by
  decide

/-- In the Mercedes-Benz diagram with the triangle in place of its vertex, the vertex `w` of the
triangle is joined by an edge to the leg `w`. -/
theorem triangleGraph_pair (w : Fin 3) :
    triangleGraph.pair (Sum.inl (Sum.inl w, 0)) = Sum.inr w := by
  revert w
  decide

theorem triangleGraph_linked (u : Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) :
    ∃ l : Fin 3, triangleGraph.Linked (Sum.inl u) (Sum.inr l) := by
  rcases u with w | u
  · exact ⟨w, Relation.ReflTransGen.single
      ⟨Sum.inl (Sum.inl w, 0), rfl, by rw [triangleGraph_pair]; rfl⟩⟩
  · exact absurd (Subsingleton.elim _ _) u.2

/-- The Mercedes-Benz diagram with the triangle in place of its vertex: a triangle whose three
vertices are joined to three points of the Wilson loop. -/
def mercedesTriangle : TangleDiagram Unit :=
  mercedesDiagram.withGraph triangleGraph triangleGraph_linked

/-- The triangle acts on the Mercedes-Benz diagram by taking the place of its vertex. -/
theorem mercedesAct_triangle :
    mercedesAct VertexActionSanity.triangleElement =
      TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) mercedesTriangle :=
  insertAt_cls_of_linked mercedesDiagram (0 : Fin 1) Diagram.triangle_legsOnVertices
    triangleGraph_linked

/-- The triangle has three trivalent vertices, so it raises the degree of the Mercedes-Benz
diagram from two to three: an element with `2n + 1` trivalent vertices raises the degree by
`n`. -/
theorem mercedesAct_triangle_mem_degreePart :
    mercedesAct VertexActionSanity.triangleElement ∈
      TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.circle) 3 :=
  Submodule.subset_span ⟨mercedesTriangle, by decide, mercedesAct_triangle⟩

/-- The product of `Λ` acts on the Mercedes-Benz diagram one factor after the other: the product
of an element with the triangle acts as that element acts on the Mercedes-Benz diagram with the
triangle in place of its vertex, at a vertex of the triangle. -/
theorem mercedesAct_mul_triangle (x : Lambda) (w : Fin 3) :
    mercedesAct (x * VertexActionSanity.triangleElement) =
      mercedesTriangle.vertexAct (Sum.inl w) x :=
  vertexAct_mul mercedesDiagram (0 : Fin 1) x VertexActionSanity.triangleElement
    Diagram.triangle Diagram.triangle_connected VertexActionSanity.val_triangleElement
    triangleGraph_linked w

/-- In the Mercedes-Benz diagram with the triangle in place of its vertex, the vertex `w` of the
triangle is joined by an edge to the vertex `w + 1`. -/
theorem triangleGraph_pair_succ (w : Fin 3) :
    triangleGraph.pair (Sum.inl (Sum.inl w, 1)) = Sum.inl (Sum.inl (w + 1), 2) := by
  revert w
  decide

/-- Any two of the three trivalent vertices of that diagram are joined by a chain of edges. -/
theorem triangleGraph_linked_vertices (v w : Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) :
    triangleGraph.Linked (Sum.inl v) (Sum.inl w) := by
  have h1 : ∀ a : Fin 3, triangleGraph.Linked (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl (a + 1))) :=
    fun a => Relation.ReflTransGen.single
      ⟨Sum.inl (Sum.inl a, 1), rfl, by rw [triangleGraph_pair_succ]; rfl⟩
  have key : ∀ a : Fin 3, triangleGraph.Linked (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl a)) := by
    intro a
    fin_cases a
    · exact Diagram.Linked.refl _ _
    · exact h1 0
    · exact (h1 0).trans (h1 1)
  rcases v with a | u
  · rcases w with b | u
    · exact (key a).symm.trans (key b)
    · exact absurd (Subsingleton.elim _ _) u.2
  · exact absurd (Subsingleton.elim _ _) u.2

/-- An element of `Λ` acts on the Mercedes-Benz diagram with the triangle in place of its vertex
in the same way at each of its three trivalent vertices. -/
theorem vertexAct_mercedesTriangle_eq (v w : Fin 3 ⊕ {u : Fin 1 // u ≠ 0}) (u : Lambda) :
    (mercedesTriangle.vertexAct v u : ClosedSpace ℚ) = mercedesTriangle.vertexAct w u :=
  vertexAct_eq_of_linked mercedesTriangle (triangleGraph_linked_vertices v w) u

/-- The integral state sum on the Wilson loop of the Mercedes-Benz diagram with the triangle in
place of its vertex. -/
theorem so3Sum_mercedesTriangle : mercedesTriangle.so3Sum (fun _ => so3Loop ℤ) = -6 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ mercedesTriangle triangleGraphEdge
    triangleGraphEdge_surjective triangleGraphEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide +kernel

/-- The weight system of the Lie algebra of the cross product takes the value `-6` on the
Mercedes-Benz diagram acted on by the triangle. -/
theorem so3Closed_mercedesAct_triangle :
    so3Closed ℚ (mercedesAct VertexActionSanity.triangleElement) = -6 := by
  rw [mercedesAct_triangle, so3Closed_of_intCast, so3Sum_mercedesTriangle]
  norm_num

/-- The triangle does not act on the Mercedes-Benz diagram as zero. -/
theorem mercedesAct_triangle_ne_zero : mercedesAct VertexActionSanity.triangleElement ≠ 0 := by
  intro h
  have h1 := congrArg (so3Closed ℚ) h
  rw [so3Closed_mercedesAct_triangle, map_zero] at h1
  norm_num at h1

/-- The triangle does not act on the Mercedes-Benz diagram as the unit does. -/
theorem mercedesAct_triangle_ne :
    mercedesAct VertexActionSanity.triangleElement ≠ mercedesAct 1 := by
  intro h
  have h1 := congrArg (so3Closed ℚ) h
  rw [so3Closed_mercedesAct_triangle, so3Closed_mercedesAct_one] at h1
  norm_num at h1

/-! ### The vertex action and the degree -/

/-- Replacing a trivalent vertex by a diagram with `2 n + 1` trivalent vertices raises the degree
by `n`: one vertex is removed, `2 n + 1` are added, and the legs are kept. -/
theorem degree_replaceVertex (D : TangleDiagram S) (v : D.V) {W : Type} [Fintype W] [DecidableEq W]
    (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (hl : (D.graph.replaceVertex v E hE).LegLinked)
    {n : ℕ} (hW : Fintype.card W = 2 * n + 1) :
    (D.withGraph (D.graph.replaceVertex v E hE) hl).degree = D.degree + n := by
  have h1 : Fintype.card {u : D.V // u ≠ v} = Fintype.card D.V - 1 := Set.card_ne_eq v
  have h2 : 0 < Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h3 : Fintype.card (W ⊕ {u : D.V // u ≠ v}) = 2 * n + Fintype.card D.V := by
    rw [Fintype.card_sum, hW, h1]
    omega
  change (Fintype.card (W ⊕ {u : D.V // u ≠ v}) + Fintype.card D.L) / 2 =
    (Fintype.card D.V + Fintype.card D.L) / 2 + n
  rw [h3]
  omega

/-- The insertion map sends the class of a diagram with three legs and `2 n + 1` trivalent
vertices into the part of degree `n` more than the degree of the diagram into which it is
inserted. -/
theorem insertAt_cls_mem_degreePart (D : TangleDiagram S) (v : D.V) {W : Type} [Fintype W]
    [DecidableEq W] (E : Diagram W (Fin 3)) {n : ℕ} (hW : Fintype.card W = 2 * n + 1) :
    (D.insertAt k v (E.cls k) : TangleSpace k κ) ∈
      TangleSpace.degreePart k κ (D.degree + n) := by
  classical
  by_cases hE : E.LegsOnVertices
  · by_cases hl : (D.graph.replaceVertex v E hE).LegLinked
    · rw [insertAt_cls_of_linked D v hE hl]
      exact Submodule.subset_span ⟨_, degree_replaceVertex D v E hE hl hW, rfl⟩
    · rw [insertAt_cls_of_not_linked D v hE hl]
      exact Submodule.zero_mem _
  · rw [insertAt_cls_of_not_legsOnVertices D v hE]
    exact Submodule.zero_mem _

/-- **The vertex action adds degrees.** An element of `Λ` that is a combination of classes of
diagrams with `2 n + 1` trivalent vertices (the elements of degree `n` of `Λ`: the tripod has
`n = 0`, the triangle `n = 1`) acts at a trivalent vertex of a diagram of degree `m` on a
skeleton by an element of degree `m + n`. -/
theorem vertexAct_mem_degreePart (D : TangleDiagram S) (v : D.V) (n : ℕ) (u : Lambda)
    (hu : Lambda.val u ∈
      Submodule.span ℚ {x | ∃ E : Diagram (Fin (2 * n + 1)) (Fin 3), x = E.cls ℚ}) :
    (D.vertexAct v u : TangleSpace ℚ κ) ∈ TangleSpace.degreePart ℚ κ (D.degree + n) := by
  have key : Submodule.span ℚ {x | ∃ E : Diagram (Fin (2 * n + 1)) (Fin 3), x = E.cls ℚ} ≤
      (TangleSpace.degreePart ℚ κ (D.degree + n)).comap (D.insertAt ℚ v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, rfl⟩
    exact insertAt_cls_mem_degreePart D v E (Fintype.card_fin _)
  exact key hu

/-- The Mercedes-Benz diagram, with one trivalent vertex and three legs, has degree two. -/
theorem degree_mercedesDiagram : mercedesDiagram.degree = 2 := by
  decide

/-- An element of degree `n` of `Λ` acts on the Mercedes-Benz diagram, which has degree two, by
a closed diagram of degree `n + 2`. -/
theorem mercedesAct_mem_degreePart (n : ℕ) (u : Lambda)
    (hu : Lambda.val u ∈
      Submodule.span ℚ {x | ∃ E : Diagram (Fin (2 * n + 1)) (Fin 3), x = E.cls ℚ}) :
    mercedesAct u ∈ TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.circle) (n + 2) := by
  have h := vertexAct_mem_degreePart (κ := fun _ : Unit => SiteKind.circle) mercedesDiagram
    (0 : Fin 1) n u hu
  rwa [degree_mercedesDiagram, add_comm] at h

end TangleInsertionSanity

end Jacobi
