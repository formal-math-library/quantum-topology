import Canon.KhovanovRozansky.ClosedGraph
import Canon.KhovanovRozansky.TensorPowerGrading.Sanity
import Canon.Lemmas.KhovanovRozansky.ClosedGraphDegreeDimension
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.MatrixFactorization.Koszul.Sanity
import Canon.Lemmas.KhovanovRozansky.ResolutionCohomology
import Canon.Lemmas.KhovanovRozansky.PlanarMarks
import Canon.Lemmas.HeegaardFloer.FiniteClosure

/-!
# Tests for closed marked graphs and their cohomology

Examples of closed graphs: the circle with one mark, the circle with two marks, loops without
marks, the graph with one wide edge and two thin loops, and the graph with two wide edges that
comes from the closure of the braid `σ₁σ₂`.  A graph with boundary points is not a closed graph,
and a closed graph with a single mark and no wide edge is the circle with loops without marks.

The faces of the examples are counted: the circle has two, the graph with one wide edge three,
the graph of the braid closure four, as Euler's formula asks of a planar graph.  The wide edge
whose two leaving edges return to it on the opposite sides has a single face; it lies on a
torus, not in the plane, and although at each of its marks one piece ends and one starts, no
closed graph has its pieces.  Two wide edges joined by four thin edges form a closed graph when
the edges run side by side and none when they cross.  Planarity does not depend on the names
of the marks.

The parity and the number of circles are computed on the examples.  The cohomology of the empty
graph is the ground field, the cohomology of the circle with one mark is that of the circle
without marks: `A⟨1⟩`, and the factorization of two circles without marks has the cohomology of
`A⟨1⟩ ⊗ A⟨1⟩`.

For `n = 2` the cohomology of the graphs with wide edges is computed: its total dimension is `2`
for the graph with one wide edge and for the graph of the braid closure, the factorization of the
graph with one wide edge has no cohomology in the parity other than `p(Γ)`, and the circle with
two marks has cohomology of the total dimension of that of the circle with one mark.  For `n = 1`
the factorization of a graph with a wide edge has no cohomology at all.  For `n = 3` the graph
with one wide edge has the graded dimension `[3][2]`, in the degrees `-3`, `-1`, `1`, `3`.
-/

namespace KhovanovRozansky

namespace ClosedGraph

open MatrixFactorization

/-! ### Planar and non-planar pieces -/

section planar

open PointedHeegaardDiagram.Examples

/-- Value. The circle with one mark has two faces, the two sides of its mark, and is planar. -/
theorem isPlanar_circle :
    Nat.card (Quot (AlongFace ([] : List (Fin 4 → Unit)) [((), ())])) = 2 ∧
      IsPlanar ([] : List (Fin 4 → Unit)) [((), ())] := by
  unfold IsPlanar
  rw [natCard_quot _ 2 (by decide +kernel), natCard_quot _ 1 (by decide +kernel)]
  decide +kernel

/-- Value. The circle with two marks has two faces and is planar. -/
theorem isPlanar_circleTwoMarks :
    Nat.card (Quot (AlongFace ([] : List (Fin 4 → Bool)) [(true, false), (false, true)])) = 2 ∧
      IsPlanar ([] : List (Fin 4 → Bool)) [(true, false), (false, true)] := by
  unfold IsPlanar
  rw [natCard_quot _ 4 (by decide +kernel), natCard_quot _ 2 (by decide +kernel)]
  decide +kernel

/-- Value. Two circles with one mark each have four faces, two for each circle, and are
planar: the faces are counted on each connected piece. -/
theorem isPlanar_twoCircles :
    Nat.card (Quot (AlongFace ([] : List (Fin 4 → Bool)) [(true, true), (false, false)])) = 4 ∧
      Nat.card (Quot (OnPiece ([] : List (Fin 4 → Bool)) [(true, true), (false, false)])) = 2 ∧
        IsPlanar ([] : List (Fin 4 → Bool)) [(true, true), (false, false)] := by
  unfold IsPlanar
  rw [natCard_quot _ 4 (by decide +kernel), natCard_quot _ 2 (by decide +kernel)]
  decide +kernel

/-- Value. The wide edge whose two leaving edges return to it on the same side, the edge
through the mark `true` on the left and the edge through the mark `false` on the right, has
three faces: the inside of the left loop, the inside of the right loop and the outside.  It is
planar. -/
theorem isPlanar_theta :
    Nat.card (Quot (AlongFace [![true, false, false, true]] ([] : List (Bool × Bool)))) = 3 ∧
      IsPlanar [![true, false, false, true]] ([] : List (Bool × Bool)) := by
  unfold IsPlanar
  rw [natCard_quot _ 4 (by decide +kernel), natCard_quot _ 2 (by decide +kernel)]
  decide +kernel

/-- Non-example. The wide edge whose two leaving edges return to it on the opposite sides has
one face only: it is drawn on a torus and not in the plane. -/
theorem not_isPlanar_twistedTheta :
    Nat.card (Quot (AlongFace [![true, false, true, false]] ([] : List (Bool × Bool)))) = 1 ∧
      ¬ IsPlanar [![true, false, true, false]] ([] : List (Bool × Bool)) := by
  unfold IsPlanar
  rw [natCard_quot _ 4 (by decide +kernel), natCard_quot _ 2 (by decide +kernel)]
  decide +kernel

/-- Value. The two wide edges of the closure of the braid `σ₁σ₂` with their four thin edges
have four faces, and are planar. -/
theorem isPlanar_braidGraph :
    Nat.card (Quot (AlongFace [![0, 1, 2, 0], ![2, 3, 3, 1]] ([] : List (Fin 4 × Fin 4)))) = 4 ∧
      IsPlanar [![0, 1, 2, 0], ![2, 3, 3, 1]] ([] : List (Fin 4 × Fin 4)) := by
  unfold IsPlanar
  rw [natCard_quot _ 8 (by decide +kernel), natCard_quot _ 4 (by decide +kernel)]
  decide +kernel

/-- Example and non-example. Two wide edges joined by four thin edges, two in each direction:
when the edges that leave one wide edge on the left and on the right enter the other on the left
and on the right, the graph is planar; when they cross, entering on the right and on the left,
it is not. -/
theorem isPlanar_parallel_and_not_isPlanar_crossed :
    IsPlanar [![0, 1, 2, 3], ![3, 2, 1, 0]] ([] : List (Fin 4 × Fin 4)) ∧
      ¬ IsPlanar [![0, 1, 2, 3], ![2, 3, 0, 1]] ([] : List (Fin 4 × Fin 4)) := by
  unfold IsPlanar
  rw [natCard_quot _ 8 (by decide +kernel), natCard_quot _ 4 (by decide +kernel),
    natCard_quot _ 8 (by decide +kernel), natCard_quot _ 4 (by decide +kernel)]
  decide +kernel

/-- Value. A circle with two wide edges on it, each of which joins it to a small loop on its right,
has four faces and is planar: the left side of the circle, the insides of the two loops, and the
rest of its right side.  Along this last face lie the two edges that leave each wide edge and the
two that enter it. -/
theorem isPlanar_loopsOnRight :
    Nat.card (Quot (AlongFace [![0, 1, 1, 2], ![2, 3, 3, 0]] ([] : List (Fin 4 × Fin 4)))) = 4 ∧
      IsPlanar [![0, 1, 1, 2], ![2, 3, 3, 0]] ([] : List (Fin 4 × Fin 4)) := by
  unfold IsPlanar
  rw [natCard_quot _ 8 (by decide +kernel), natCard_quot _ 4 (by decide +kernel)]
  decide +kernel

/-- Value. The graph without marks is planar: it has no face that a mark sees. -/
theorem isPlanar_nil : IsPlanar ([] : List (Fin 4 → Empty)) [] := by
  unfold IsPlanar
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  rfl

end planar

/-- The oriented circle with one mark: one arc, from the mark to itself. -/
def circle : ClosedGraph Unit :=
  ClosedGraph.mk (wide := []) (arcs := [((), ())]) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide) (isPlanar := isPlanar_circle.2)

/-- The oriented circle with two marks: two arcs, each from one mark to the other. -/
def circleTwoMarks : ClosedGraph Bool :=
  ClosedGraph.mk (wide := []) (arcs := [(true, false), (false, true)]) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide)
    (isPlanar := isPlanar_circleTwoMarks.2)

/-- The graph with one wide edge whose two leaving edges return to it on the same side: the edge
through the mark `true` on the left, the edge through the mark `false` on the right. -/
def theta : ClosedGraph Bool :=
  ClosedGraph.mk (wide := [![true, false, false, true]]) (arcs := []) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide) (isPlanar := isPlanar_theta.2)

/-- The graph that consists of `k` loops without marks. -/
def unmarkedLoops (k : ℕ) : ClosedGraph Empty :=
  ClosedGraph.mk (wide := []) (arcs := []) (loops := k)
    (nodup_headMarks := List.nodup_nil) (mem_headMarks := fun m => m.elim)
    (nodup_tailMarks := List.nodup_nil) (mem_tailMarks := fun m => m.elim)
    (isPlanar := isPlanar_nil)

/-- The graph obtained from the closure of the braid `σ₁σ₂` on three strands by putting a wide
edge in place of each of its two crossings.  The marks `0` and `3` lie on the outer strands, which
leave and enter the same wide edge; the marks `1` and `2` lie on the two edges that join the wide
edges. -/
def braidGraph : ClosedGraph (Fin 4) :=
  ClosedGraph.mk (wide := [![0, 1, 2, 0], ![2, 3, 3, 1]]) (arcs := []) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide)
    (isPlanar := isPlanar_braidGraph.2)

variable {M : Type}

/-- Property. In a closed graph the marks at which pieces end are the marks at which pieces
start. -/
theorem headMarks_perm_tailMarks (Γ : ClosedGraph M) :
    (headMarks Γ.wide Γ.arcs).Perm (tailMarks Γ.wide Γ.arcs) :=
  (List.perm_ext_iff_of_nodup Γ.nodup_headMarks Γ.nodup_tailMarks).2
    fun m => ⟨fun _ => Γ.mem_tailMarks m, fun _ => Γ.mem_headMarks m⟩

/-- Property. A closed graph has two marks for each wide edge and one for each arc. -/
theorem natCard_marks (Γ : ClosedGraph M) : Nat.card M = 2 * Γ.wide.length + Γ.arcs.length := by
  classical
  let hfin : Fintype M := ⟨(headMarks Γ.wide Γ.arcs).toFinset, fun m =>
    List.mem_toFinset.2 (Γ.mem_headMarks m)⟩
  have h1 : Fintype.card M = (headMarks Γ.wide Γ.arcs).length :=
    List.toFinset_card_of_nodup Γ.nodup_headMarks
  rw [Nat.card_eq_fintype_card, h1, headMarks, List.length_append, List.length_map,
    List.length_flatMap]
  simp [mul_comm]

/-- Property. A closed graph is determined by its wide edges, its arcs and the number of its
loops without marks. -/
theorem ext_of_pieces (Γ Γ' : ClosedGraph M) (hw : Γ.wide = Γ'.wide) (ha : Γ.arcs = Γ'.arcs)
    (hl : Γ.loops = Γ'.loops) : Γ = Γ' := by
  obtain ⟨⟨w, a, l⟩, h⟩ := Γ
  obtain ⟨⟨w', a', l'⟩, h'⟩ := Γ'
  change w = w' at hw
  change a = a' at ha
  change l = l' at hl
  subst hw ha hl
  rfl

/-- Example. The circle with one mark is a closed graph. -/
theorem exists_circle : ∃ Γ : ClosedGraph Unit, Γ.wide = [] ∧ Γ.arcs = [((), ())] ∧ Γ.loops = 0 :=
  ⟨circle, rfl, rfl, rfl⟩

/-- Example. The wide edge whose two leaving edges return to it on the same side, with no
further marks, is a closed graph. -/
theorem exists_theta :
    ∃ Γ : ClosedGraph Bool, Γ.wide = [![true, false, false, true]] ∧ Γ.arcs = [] ∧ Γ.loops = 0 :=
  ⟨theta, rfl, rfl, rfl⟩

/-- Example. Two circles with one mark each are the pieces of a closed graph: planarity is asked
of every connected piece. -/
theorem exists_twoCircles :
    (∃ Γ : ClosedGraph Bool, Γ.wide = [] ∧ Γ.arcs = [(true, true), (false, false)]) :=
  ⟨ClosedGraph.mk (wide := []) (arcs := [(true, true), (false, false)]) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide)
    (isPlanar := isPlanar_twoCircles.2.2), rfl, rfl⟩

/-- Example. Two wide edges joined by four thin edges side by side are the pieces of a closed
graph: a wide edge joins all four edges at it to one another. -/
theorem exists_parallel :
    (∃ Γ : ClosedGraph (Fin 4), Γ.wide = [![0, 1, 2, 3], ![3, 2, 1, 0]] ∧ Γ.arcs = []) :=
  ⟨ClosedGraph.mk (wide := [![0, 1, 2, 3], ![3, 2, 1, 0]]) (arcs := []) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide)
    (isPlanar := isPlanar_parallel_and_not_isPlanar_crossed.1), rfl, rfl⟩

/-- Example. A circle with two wide edges on it, each of which joins it to a small loop on its
right, is a closed graph. -/
theorem exists_loopsOnRight :
    ∃ Γ : ClosedGraph (Fin 4), Γ.wide = [![0, 1, 1, 2], ![2, 3, 3, 0]] ∧ Γ.arcs = [] :=
  ⟨ClosedGraph.mk (wide := [![0, 1, 1, 2], ![2, 3, 3, 0]]) (arcs := []) (loops := 0)
    (nodup_headMarks := by decide) (mem_headMarks := by decide)
    (nodup_tailMarks := by decide) (mem_tailMarks := by decide)
    (isPlanar := isPlanar_loopsOnRight.2), rfl, rfl⟩

/-- Non-example. At each mark of the wide edge whose two leaving edges return to it on the
opposite sides one piece ends and one piece starts, but no closed graph has these pieces: they
are not those of a graph in the plane. -/
theorem not_exists_twistedTheta :
    (headMarks [![true, false, true, false]] ([] : List (Bool × Bool))).Nodup ∧
      (∀ m, m ∈ headMarks [![true, false, true, false]] ([] : List (Bool × Bool))) ∧
      (tailMarks [![true, false, true, false]] ([] : List (Bool × Bool))).Nodup ∧
      (∀ m, m ∈ tailMarks [![true, false, true, false]] ([] : List (Bool × Bool))) ∧
      ¬ ∃ Γ : ClosedGraph Bool, Γ.wide = [![true, false, true, false]] ∧ Γ.arcs = [] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.isPlanar
  rw [hw, ha] at h
  exact not_isPlanar_twistedTheta.2 h

/-- Non-example. Two wide edges joined by four thin edges that cross are the pieces of no closed
graph. -/
theorem not_exists_crossed :
    ¬ ∃ Γ : ClosedGraph (Fin 4), Γ.wide = [![0, 1, 2, 3], ![2, 3, 0, 1]] ∧ Γ.arcs = [] := by
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.isPlanar
  rw [hw, ha] at h
  exact isPlanar_parallel_and_not_isPlanar_crossed.2 h

/-- Property. Planarity does not depend on the names of the marks: the wide edges and arcs of a
closed graph, renamed by a bijection of the marks, are again those of a closed graph, with the
same number of loops without marks. -/
theorem exists_map_equiv {M' : Type} (Γ : ClosedGraph M) (e : M ≃ M') :
    ∃ Γ' : ClosedGraph M', Γ'.wide = Γ.wide.map (fun t => e ∘ t) ∧
      Γ'.arcs = Γ.arcs.map (Prod.map e e) ∧ Γ'.loops = Γ.loops := by
  have hfin : Finite M := Finite.of_surjective
    (fun i : Fin (headMarks Γ.wide Γ.arcs).length => (headMarks Γ.wide Γ.arcs)[i])
    fun m => (List.mem_iff_get.1 (Γ.mem_headMarks m)).imp fun _ h => h
  have hfin' : Finite M' := Finite.of_equiv M e
  have hh : headMarks (Γ.wide.map fun t => e ∘ t) (Γ.arcs.map (Prod.map e e))
      = (headMarks Γ.wide Γ.arcs).map e := by
    simp [headMarks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  have ht : tailMarks (Γ.wide.map fun t => e ∘ t) (Γ.arcs.map (Prod.map e e))
      = (tailMarks Γ.wide Γ.arcs).map e := by
    simp [tailMarks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  refine ⟨ClosedGraph.mk (Γ.wide.map fun t => e ∘ t) (Γ.arcs.map (Prod.map e e)) Γ.loops ?_ ?_ ?_
    ?_ ((isPlanar_map_iff e.injective _ _).2 Γ.isPlanar), rfl, rfl, rfl⟩
  · rw [hh]
    exact Γ.nodup_headMarks.map e.injective
  · intro m
    rw [hh]
    exact List.mem_map.2 ⟨e.symm m, Γ.mem_headMarks _, e.apply_symm_apply m⟩
  · rw [ht]
    exact Γ.nodup_tailMarks.map e.injective
  · intro m
    rw [ht]
    exact List.mem_map.2 ⟨e.symm m, Γ.mem_tailMarks _, e.apply_symm_apply m⟩

/-- Non-example. An arc between two different marks has boundary points: it is not a closed
graph. -/
theorem not_exists_open_arc : ¬ ∃ Γ : ClosedGraph Bool, Γ.wide = [] ∧ Γ.arcs = [(true, false)] := by
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.mem_headMarks false
  rw [hw, ha] at h
  revert h
  decide

/-- Non-example. Two arcs that end at the same mark do not form a closed graph. -/
theorem not_exists_two_heads :
    ¬ ∃ Γ : ClosedGraph Unit, Γ.wide = [] ∧ Γ.arcs = [((), ()), ((), ())] := by
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.nodup_headMarks
  rw [hw, ha] at h
  revert h
  decide

/-- Non-example. A wide edge whose four ends carry four different marks, without arcs joining
them, has boundary points. -/
theorem not_exists_open_wide :
    ¬ ∃ Γ : ClosedGraph (Fin 4), Γ.wide = [![0, 1, 2, 3]] ∧ Γ.arcs = [] := by
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.mem_headMarks 2
  rw [hw, ha] at h
  revert h
  decide

/-- Non-example and value. A closed graph with a single mark and no wide edge has exactly one
arc, from the mark to itself: two arcs at the one mark would end at the same mark.  So it is the
circle with some loops without marks added, and its parity is one more than their number. -/
theorem arcs_and_parity_of_unit (Γ : ClosedGraph Unit) (hw : Γ.wide = []) :
    Γ.arcs = [((), ())] ∧ Γ.parity = 1 + Γ.loops := by
  have h := natCard_marks Γ
  rw [hw, Nat.card_unique] at h
  have hlen : Γ.arcs.length = 1 := by simpa using h.symm
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
    rw [hx]
  · have hq : Nat.card (Quot Γ.Follows) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk _ ()⟩⟩
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b => rfl
    rw [parity, hq]

/-- A quotient in which every element is related to a given one has one element. -/
theorem natCard_quot_eq_one {α : Type} (r : α → α → Prop) (a₀ : α)
    (h : ∀ a, Relation.EqvGen r a₀ a) : Nat.card (Quot r) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk r a₀⟩⟩
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact (Quot.eqvGen_sound (h a)).symm.trans (Quot.eqvGen_sound (h b))

/-- A quotient by a relation that only relates equal elements has as many elements as the
type. -/
theorem natCard_quot_of_imp_eq {α : Type} (r : α → α → Prop) (h : ∀ a b, r a b → a = b) :
    Nat.card (Quot r) = Nat.card α :=
  Nat.card_congr
    { toFun := Quot.lift id h
      invFun := Quot.mk r
      left_inv := fun x => Quot.inductionOn x fun _ => rfl
      right_inv := fun _ => rfl }

/-- A quotient whose classes are separated by a surjective function has as many elements as the
target of the function. -/
theorem natCard_quot_eq_of_surjective {α β : Type} (r : α → α → Prop) (f : α → β)
    (hf : Function.Surjective f) (h₁ : ∀ a b, r a b → f a = f b)
    (h₂ : ∀ a b, f a = f b → Relation.EqvGen r a b) : Nat.card (Quot r) = Nat.card β :=
  Nat.card_congr (Equiv.ofBijective (Quot.lift f h₁) ⟨fun x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact fun h => Quot.eqvGen_sound (h₂ a b h),
    fun b => (hf b).elim fun a ha => ⟨Quot.mk r a, ha⟩⟩)

/-- Value. The circle with one mark has parity one. -/
theorem parity_circle : circle.parity = 1 := by
  have h : Nat.card (Quot circle.Follows) = 1 :=
    natCard_quot_eq_one _ () fun _ => Relation.EqvGen.refl _
  rw [parity, h]
  rfl

/-- Value. Replacing the wide edge of the graph `theta` by two arcs gives two circles. -/
theorem parity_theta : theta.parity = 2 := by
  have h : Nat.card (Quot theta.Follows) = 2 := by
    rw [natCard_quot_of_imp_eq, Nat.card_eq_fintype_card, Fintype.card_bool]
    intro a b hab
    revert hab
    revert a b
    simp [Follows, theta]
  rw [parity, h]
  rfl

/-- Value. The parity of a union of loops without marks is their number. -/
theorem parity_unmarkedLoops (k : ℕ) : (unmarkedLoops k).parity = k := by
  have h : Nat.card (Quot (unmarkedLoops k).Follows) = 0 := by
    have : IsEmpty (Quot (unmarkedLoops k).Follows) := ⟨fun x => Quot.inductionOn x Empty.elim⟩
    exact Nat.card_of_isEmpty
  rw [parity, h, zero_add]
  rfl

/-- Value. The circle with one mark is one circle. -/
theorem numCirclesDeletingWideEdges_circle : circle.numCirclesDeletingWideEdges = 1 := by
  have h : Nat.card (Quot circle.Joined) = 1 :=
    natCard_quot_eq_one _ () fun _ => Relation.EqvGen.refl _
  rw [numCirclesDeletingWideEdges, h]
  rfl

/-- Value. Removing the wide edge of the graph `theta` leaves one circle. -/
theorem numCirclesDeletingWideEdges_theta : theta.numCirclesDeletingWideEdges = 1 := by
  have h : Nat.card (Quot theta.Joined) = 1 := by
    refine natCard_quot_eq_one _ true fun a => ?_
    cases a
    · exact Relation.EqvGen.rel _ _ (by simp [Joined, theta])
    · exact Relation.EqvGen.refl _
  rw [numCirclesDeletingWideEdges, h]
  rfl

/-- Value. A union of loops without marks has as many circles as loops. -/
theorem numCirclesDeletingWideEdges_unmarkedLoops (k : ℕ) :
    (unmarkedLoops k).numCirclesDeletingWideEdges = k := by
  have h : Nat.card (Quot (unmarkedLoops k).Joined) = 0 := by
    have : IsEmpty (Quot (unmarkedLoops k).Joined) := ⟨fun x => Quot.inductionOn x Empty.elim⟩
    exact Nat.card_of_isEmpty
  rw [numCirclesDeletingWideEdges, h, zero_add]
  rfl

/-- Value. In the graph of the closure of the braid `σ₁σ₂` with both crossings made wide,
replacing the wide edges by arcs gives three circles, one along each strand of the braid. -/
theorem parity_eq_three_of_wide (Γ : ClosedGraph (Fin 4))
    (hw : Γ.wide = [![0, 1, 2, 0], ![2, 3, 3, 1]]) (ha : Γ.arcs = []) (hl : Γ.loops = 0) :
    Γ.parity = 3 := by
  have h : Nat.card (Quot Γ.Follows) = Nat.card (Fin 3) := by
    refine natCard_quot_eq_of_surjective _ ![0, 1, 1, 2] (by decide) ?_ ?_
    · simp only [Follows, hw, ha]
      decide
    · intro a b hab
      have h : a = b ∨ Γ.Follows a b ∨ Γ.Follows b a := by
        simp only [Follows, hw, ha]
        revert a b
        decide
      rcases h with rfl | h | h
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ h
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
  rw [parity, h, hl]
  simp

/-- Value. In the graph of the closure of the braid `σ₁σ₂` with both crossings made wide,
removing the wide edges leaves a single circle. -/
theorem numCirclesDeletingWideEdges_eq_one_of_wide (Γ : ClosedGraph (Fin 4))
    (hw : Γ.wide = [![0, 1, 2, 0], ![2, 3, 3, 1]]) (ha : Γ.arcs = []) (hl : Γ.loops = 0) :
    Γ.numCirclesDeletingWideEdges = 1 := by
  have h01 : Γ.Joined 0 1 := by
    simp only [Joined, hw, ha]
    decide
  have h20 : Γ.Joined 2 0 := by
    simp only [Joined, hw, ha]
    decide
  have h23 : Γ.Joined 2 3 := by
    simp only [Joined, hw, ha]
    decide
  have h : Nat.card (Quot Γ.Joined) = 1 := by
    refine natCard_quot_eq_one _ 0 fun a => ?_
    fin_cases a
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h01
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h20)
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h20))
        (Relation.EqvGen.rel _ _ h23)
  rw [numCirclesDeletingWideEdges, h, hl]

/-- Value. The graph `braidGraph` has parity three. -/
theorem parity_braidGraph : braidGraph.parity = 3 :=
  parity_eq_three_of_wide braidGraph rfl rfl rfl

/-- Value. The graph `braidGraph` without its wide edges is one circle. -/
theorem numCirclesDeletingWideEdges_braidGraph : braidGraph.numCirclesDeletingWideEdges = 1 :=
  numCirclesDeletingWideEdges_eq_one_of_wide braidGraph rfl rfl rfl

/-- Example. Two wide edges joined by four thin edges that run side by side are one connected
piece, yet removing the wide edges leaves two circles: one through the two thin edges that run
from the first wide edge to the second, and one through the two that run back. -/
theorem numCirclesDeletingWideEdges_parallel :
    ∃ Γ : ClosedGraph (Fin 4), Γ.loops = 0 ∧ Nat.card (Quot (OnPiece Γ.wide Γ.arcs)) = 1 ∧
      Γ.numCirclesDeletingWideEdges = 2 := by
  obtain ⟨Γ, hw, ha, hl⟩ : ∃ Γ : ClosedGraph (Fin 4),
      Γ.wide = [![0, 1, 2, 3], ![3, 2, 1, 0]] ∧ Γ.arcs = [] ∧ Γ.loops = 0 :=
    ⟨ClosedGraph.mk [![0, 1, 2, 3], ![3, 2, 1, 0]] [] 0 (by decide) (by decide) (by decide)
      (by decide) isPlanar_parallel_and_not_isPlanar_crossed.1, rfl, rfl, rfl⟩
  refine ⟨Γ, hl, ?_, ?_⟩
  · rw [hw, ha]
    exact natCard_quot_eq_one _ 0 fun a =>
      Relation.EqvGen.rel _ _ (Or.inr ⟨![0, 1, 2, 3], List.mem_cons_self, 0, a,
        rfl, by fin_cases a <;> rfl⟩)
  · have h : Nat.card (Quot Γ.Joined) = Nat.card (Fin 2) := by
      refine natCard_quot_eq_of_surjective _ ![0, 0, 1, 1] (by decide) ?_ ?_
      · simp only [Joined, hw, ha]
        decide
      · intro a b hab
        have h : a = b ∨ Γ.Joined a b := by
          simp only [Joined, hw, ha]
          revert a b
          decide
        rcases h with rfl | h
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ h
    rw [numCirclesDeletingWideEdges, h, hl]
    simp

open PointedHeegaardDiagram.Examples in
/-- Example. In the graph of the closure of the braid `σ₁³` with its three crossings made wide,
replacing the wide edges by arcs gives one circle along each of the two strands, and removing them
gives three circles, one between each wide edge and the next. -/
theorem exists_threeInARow :
    ∃ Γ : ClosedGraph (Fin 6), Γ.wide = [![0, 1, 3, 2], ![2, 3, 5, 4], ![4, 5, 1, 0]] ∧
      Γ.arcs = [] ∧ Γ.loops = 0 ∧ Γ.parity = 2 ∧ Γ.numCirclesDeletingWideEdges = 3 := by
  have hp : IsPlanar [![0, 1, 3, 2], ![2, 3, 5, 4], ![4, 5, 1, 0]] ([] : List (Fin 6 × Fin 6)) := by
    unfold IsPlanar
    rw [natCard_quot _ 2 (by decide +kernel), natCard_quot _ 2 (by decide +kernel)]
    decide +kernel
  obtain ⟨Γ, hw, ha, hl⟩ : ∃ Γ : ClosedGraph (Fin 6),
      Γ.wide = [![0, 1, 3, 2], ![2, 3, 5, 4], ![4, 5, 1, 0]] ∧ Γ.arcs = [] ∧ Γ.loops = 0 :=
    ⟨ClosedGraph.mk [![0, 1, 3, 2], ![2, 3, 5, 4], ![4, 5, 1, 0]] [] 0 (by decide) (by decide)
      (by decide) (by decide) hp, rfl, rfl, rfl⟩
  refine ⟨Γ, hw, ha, hl, ?_, ?_⟩
  · unfold parity Follows
    rw [hw, ha, hl, natCard_quot _ 2 (by decide +kernel)]
    decide +kernel
  · unfold numCirclesDeletingWideEdges Joined
    rw [hw, ha, hl, natCard_quot _ 2 (by decide +kernel)]
    decide +kernel

open PointedHeegaardDiagram.Examples in
/-- Example. Marks do not cut a circle: the circle with two marks, whose pieces are two arcs, counts
as one circle, in the parity as in the number of circles left without the wide edges. -/
theorem exists_circleTwoMarks :
    ∃ Γ : ClosedGraph Bool, Γ.wide = [] ∧ Γ.arcs = [(true, false), (false, true)] ∧
      Γ.loops = 0 ∧ Γ.parity = 1 ∧ Γ.numCirclesDeletingWideEdges = 1 := by
  obtain ⟨Γ, hw, ha, hl⟩ : ∃ Γ : ClosedGraph Bool,
      Γ.wide = [] ∧ Γ.arcs = [(true, false), (false, true)] ∧ Γ.loops = 0 :=
    ⟨circleTwoMarks, rfl, rfl, rfl⟩
  refine ⟨Γ, hw, ha, hl, ?_, ?_⟩
  · unfold parity Follows
    rw [hw, ha, hl, natCard_quot _ 2 (by decide +kernel)]
    decide +kernel
  · unfold numCirclesDeletingWideEdges Joined
    rw [hw, ha, hl, natCard_quot _ 2 (by decide +kernel)]
    decide +kernel

/-- The polynomial `π` at two equal arguments. -/
theorem arcPoly_self (n : ℕ) (x : MvPolynomial Unit ℚ) :
    arcPoly n x x = MvPolynomial.C ((n : ℚ) + 1) * x ^ n := by
  unfold arcPoly
  have h : ∀ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k) = x ^ n := by
    intro k hk
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp

/-- The factorization of an arc has an even basis element `g₀` of degree `0` and an odd one `g₁`
of degree `1 - n`, and no others; the differential takes `g₀` to `π g₁` and `g₁` to
`(xᵢ - xⱼ) g₀`. -/
theorem arcFactorization_form {ι : Type} (n : ℕ) (i j : ι) :
    ∃ g₀ g₁ : (arcFactorizationB n i j).Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧ g₀ ≠ g₁ ∧
      (arcFactorizationB n i j).parity g₁ = 1 ∧ (arcFactorizationB n i j).deg g₁ = 1 - n ∧
      (arcFactorizationB n i j).d ((arcFactorizationB n i j).basis g₀)
        = arcPoly n (MvPolynomial.X i : MvPolynomial ι ℚ) (MvPolynomial.X j)
          • (arcFactorizationB n i j).basis g₁ ∧
      (arcFactorizationB n i j).d ((arcFactorizationB n i j).basis g₁)
        = (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ι ℚ)
          • (arcFactorizationB n i j).basis g₀ := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := koszul_form n
    (arcPoly n (MvPolynomial.X i : MvPolynomial ι ℚ) (MvPolynomial.X j))
    (MvPolynomial.X i - MvPolynomial.X j) (2 * n)
    (hasDegree_arcPoly n (HasDegree.X i) (HasDegree.X j))
    (((HasDegree.X i).sub (HasDegree.X j)).congr (by ring))
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  exact ⟨g₀, g₁, hall, hne, hp1, hd1.trans (by ring), h0, h1⟩

/-- The unit of the tensor product of factorizations has a single basis element, of parity `0`
and degree `0`, killed by the differential. -/
theorem unit_form (ι : Type) (n : ℕ) :
    ∃ u : (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)).Gen,
      (∀ v, v = u) ∧
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)).parity u = 0 ∧
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)).deg u = 0 ∧
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)).d
        ((GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)).basis u) = 0 :=
  ⟨(), fun _ => rfl, rfl, rfl, rfl⟩

/-- Value. The factorization of the circle with one mark has the cohomology of `A⟨1⟩`: it is
one-dimensional in parity `1` and the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finrank_cohomology_factorization_circle (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((circle.factorization n).cohomology ε j)
      = if ε = 1 ∧ ∃ i : ℕ, i < n ∧ j = 2 * i + 1 - n then 1 else 0 := by
  obtain ⟨g₀, g₁, hall, hne, hp1, hd1, h0, h1⟩ := arcFactorization_form n () ()
  obtain ⟨u, hu, hpu, hdu, hu0⟩ := unit_form Unit n
  rw [arcPoly_self] at h0
  have h1' : (arcFactorizationB n () ()).d ((arcFactorizationB n () ()).basis g₁)
      = (0 : MvPolynomial Unit ℚ) • (arcFactorizationB n () ()).basis g₁ :=
    h1.trans (by simp)
  have hT0 := GradedFactorization.tensor_d_basis_of_d_basis _ _ g₀ g₁ u _ h0 hu0
  have hT1 := GradedFactorization.tensor_d_basis_of_d_basis _ _ g₁ g₁ u 0 h1' hu0
  rw [zero_smul] at hT1
  have key := GradedFactorization.finrank_cohomology_restrict_of_two
    ((tensorList n (circle.pieces n)).ofEq
      ((circle.sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm))
    (Function.injective_of_subsingleton _) (g₀, u) (g₁, u)
    (fun h => hne (congrArg Prod.fst h))
    (by
      rintro ⟨g, v⟩
      rw [hu v]
      rcases hall g with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl)
    ((n : ℚ) + 1) (by positivity) n hT0 hT1 ε j
  unfold factorization
  rw [key]
  refine if_congr (and_congr ?_ (exists_congr fun i => and_congr Iff.rfl ?_)) rfl rfl
  · show (arcFactorizationB n () ()).parity g₁
      + (GradedFactorization.zeroDifferential Unit n Unit (fun _ => 0) (fun _ => 0)).parity u = ε
      ↔ ε = 1
    rw [hp1, hpu, add_zero]
    exact eq_comm
  · show j = (arcFactorizationB n () ()).deg g₁
      + (GradedFactorization.zeroDifferential Unit n Unit (fun _ => 0) (fun _ => 0)).deg u + 2 * i
      ↔ j = 2 * i + 1 - n
    rw [hd1, hdu, add_zero]
    constructor <;> intro h <;> rw [h] <;> ring

/-- Value. The cohomology of the circle with one mark is that of `A⟨1⟩`: one-dimensional in the
degrees `1 - n, 3 - n, …, n - 1`, and zero in the other degrees. -/
theorem finrank_cohomology_circle (n : ℕ) (j : ℤ) :
    Module.finrank ℚ (circle.cohomology n j)
      = if ∃ i : ℕ, i < n ∧ j = 2 * i + 1 - n then 1 else 0 := by
  refine (finrank_cohomology_factorization_circle n (circle.parity : ZMod 2) j).trans
    (if_congr ?_ rfl rfl)
  rw [parity_circle]
  simp

/-- Property. A closed graph has finitely many marks. -/
theorem finite_marks {M : Type} (Γ : ClosedGraph M) : Finite M :=
  Finite.of_surjective
    (fun i : Fin (headMarks Γ.wide Γ.arcs).length => (headMarks Γ.wide Γ.arcs)[i])
    fun m => (List.mem_iff_get.1 (Γ.mem_headMarks m)).imp fun _ h => h

/-- Property. A closed graph without marks consists of loops without marks. -/
theorem eq_unmarkedLoops (Γ : ClosedGraph Empty) : Γ = unmarkedLoops Γ.loops := by
  refine ext_of_pieces _ _ ?_ ?_ rfl
  · exact List.eq_nil_iff_forall_not_mem.2 fun t _ => (t 0).elim
  · exact List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim

/-- Value. The factorization of the empty graph is the ground field in parity `0` and degree
`0`. -/
theorem finrank_cohomology_factorization_of_loops_eq_zero (Γ : ClosedGraph Empty)
    (hl : Γ.loops = 0) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((Γ.factorization n).cohomology ε j) = if ε = 0 ∧ j = 0 then 1 else 0 := by
  have hΓ := eq_unmarkedLoops Γ
  rw [hl] at hΓ
  subst hΓ
  have hfin : Finite ((tensorList n ((unmarkedLoops 0).pieces n)).ofEq
      (((unmarkedLoops 0).sum_pieces n).trans
        (map_zero (MvPolynomial.rename Empty.elim)).symm)).Gen :=
    inferInstanceAs (Finite Unit)
  refine (GradedFactorization.finrank_cohomology_restrict_of_d_eq_zero Empty.elim
    (Function.injective_of_subsingleton _)
    ((tensorList n ((unmarkedLoops 0).pieces n)).ofEq
      (((unmarkedLoops 0).sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm))
    (fun g => rfl) ε j).trans ?_
  show Nat.card {g : Unit // (0 : ZMod 2) = ε ∧ (0 : ℤ) = j} = _
  classical
  rw [GradedFactorization.natCard_subtype_eq_ite _ fun a b _ _ => Subsingleton.elim a b]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨g, hp, hd⟩
    exact ⟨hp.symm, hd.symm⟩
  · rintro ⟨hp, hd⟩
    exact ⟨(), hp.symm, hd.symm⟩

/-- Value. The factorization of a loop without marks is `A⟨1⟩`: its cohomology is
one-dimensional in parity `1` and the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise, like
that of the circle with one mark. -/
theorem finrank_cohomology_factorization_of_loops_eq_one (Γ : ClosedGraph Empty)
    (hl : Γ.loops = 1) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((Γ.factorization n).cohomology ε j)
      = if ε = 1 ∧ ∃ i : ℕ, i < n ∧ j = 2 * i + 1 - n then 1 else 0 := by
  have hΓ := eq_unmarkedLoops Γ
  rw [hl] at hΓ
  subst hΓ
  have hd : ∀ g : Fin n × Unit,
      ((circleFactorizationB n).tensor
        (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0))).d
        (((circleFactorizationB n).tensor
          (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0))).basis g)
        = 0 := by
    rintro ⟨i, u⟩
    exact (GradedFactorization.tensor_d_basis_of_d_basis (circleFactorizationB n)
      (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0)) i i u 0
      (zero_smul _ _).symm rfl).trans (zero_smul _ _)
  have hfin : Finite ((tensorList n ((unmarkedLoops 1).pieces n)).ofEq
      (((unmarkedLoops 1).sum_pieces n).trans
        (map_zero (MvPolynomial.rename Empty.elim)).symm)).Gen :=
    inferInstanceAs (Finite (Fin n × Unit))
  unfold factorization
  rw [GradedFactorization.finrank_cohomology_restrict_of_d_eq_zero Empty.elim
    (Function.injective_of_subsingleton _)
    ((tensorList n ((unmarkedLoops 1).pieces n)).ofEq
      (((unmarkedLoops 1).sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm))
    (fun g => hd g) ε j]
  show Nat.card {g : Fin n × Unit // (1 : ZMod 2) + 0 = ε ∧ (2 * (g.1 : ℤ) + 1 - n) + 0 = j} = _
  classical
  rw [GradedFactorization.natCard_subtype_eq_ite]
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨⟨i, u⟩, hp, hd⟩
      exact ⟨by rw [← hp, add_zero], i, i.2, by rw [← hd, add_zero]⟩
    · rintro ⟨hp, i, hi, hj⟩
      exact ⟨(⟨i, hi⟩, ()), by rw [hp, add_zero], by rw [hj, add_zero]⟩
  · rintro ⟨i, u⟩ ⟨i', u'⟩ ⟨-, h⟩ ⟨-, h'⟩
    have e : (i : ℤ) = i' := by
      have h1 : 2 * (i : ℤ) + 1 - n + 0 = j := h
      have h2 : 2 * (i' : ℤ) + 1 - n + 0 = j := h'
      omega
    have e' : i = i' := Fin.ext (by exact_mod_cast e)
    rw [e']

/-- Value. The factorization of two loops without marks is `A⟨1⟩ ⊗ A⟨1⟩`: its cohomology lies in
parity `0`, and its dimension in degree `j` is the number of pairs `i, i' < n` with
`(2i + 1 - n) + (2i' + 1 - n) = j`. -/
theorem finrank_cohomology_factorization_of_loops_eq_two (Γ : ClosedGraph Empty)
    (hl : Γ.loops = 2) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((Γ.factorization n).cohomology ε j)
      = if ε = 0 then
          Nat.card {p : Fin n × Fin n // (2 * (p.1 : ℤ) + 1 - n) + (2 * (p.2 : ℤ) + 1 - n) = j}
        else 0 := by
  have hΓ := eq_unmarkedLoops Γ
  rw [hl] at hΓ
  subst hΓ
  have hd : ∀ g : Fin n × Fin n × Unit,
      ((circleFactorizationB n).tensor ((circleFactorizationB n).tensor
        (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0)))).d
        (((circleFactorizationB n).tensor ((circleFactorizationB n).tensor
          (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0)))).basis g)
        = 0 := by
    rintro ⟨i, i', u⟩
    have h₁ := GradedFactorization.tensor_d_basis_of_d_basis (circleFactorizationB n)
      (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0)) i' i' u 0
      (zero_smul _ _).symm rfl
    rw [zero_smul] at h₁
    exact (GradedFactorization.tensor_d_basis_of_d_basis (circleFactorizationB n)
      ((circleFactorizationB n).tensor
        (GradedFactorization.zeroDifferential Empty n Unit (fun _ => 0) (fun _ => 0))) i i (i', u) 0
      (zero_smul _ _).symm h₁).trans (zero_smul _ _)
  have hfin : Finite ((tensorList n ((unmarkedLoops 2).pieces n)).ofEq
      (((unmarkedLoops 2).sum_pieces n).trans
        (map_zero (MvPolynomial.rename Empty.elim)).symm)).Gen :=
    inferInstanceAs (Finite (Fin n × Fin n × Unit))
  unfold factorization
  rw [GradedFactorization.finrank_cohomology_restrict_of_d_eq_zero Empty.elim
    (Function.injective_of_subsingleton _)
    ((tensorList n ((unmarkedLoops 2).pieces n)).ofEq
      (((unmarkedLoops 2).sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm))
    (fun g => hd g) ε j]
  show Nat.card {g : Fin n × Fin n × Unit // (1 : ZMod 2) + (1 + 0) = ε ∧
    (2 * (g.1 : ℤ) + 1 - n) + ((2 * (g.2.1 : ℤ) + 1 - n) + 0) = j} = _
  have h2 : (1 : ZMod 2) + (1 + 0) = 0 := by decide
  rw [h2]
  split_ifs with hε
  · subst hε
    refine Nat.card_congr ⟨fun g => ⟨(g.1.1, g.1.2.1), by have := g.2.2; simpa using this⟩,
      fun p => ⟨(p.1.1, p.1.2, ()), rfl, by have := p.2; simpa using this⟩, ?_, ?_⟩
    · rintro ⟨⟨i, i', u⟩, h⟩
      rfl
    · rintro ⟨⟨i, i'⟩, h⟩
      rfl
  · have : IsEmpty {g : Fin n × Fin n × Unit // (0 : ZMod 2) = ε ∧
        (2 * (g.1 : ℤ) + 1 - n) + ((2 * (g.2.1 : ℤ) + 1 - n) + 0) = j} :=
      ⟨fun g => hε g.2.1.symm⟩
    exact Nat.card_of_isEmpty

/-- Value. The cohomology of the empty graph is the ground field in degree `0`. -/
theorem finrank_cohomology_of_loops_eq_zero (Γ : ClosedGraph Empty) (hl : Γ.loops = 0) (n : ℕ)
    (j : ℤ) : Module.finrank ℚ (Γ.cohomology n j) = if j = 0 then 1 else 0 := by
  refine (finrank_cohomology_factorization_of_loops_eq_zero Γ hl n (Γ.parity : ZMod 2) j).trans
    (if_congr ?_ rfl rfl)
  have hΓ := eq_unmarkedLoops Γ
  rw [hl] at hΓ
  rw [hΓ, parity_unmarkedLoops]
  simp

/-- Value. The cohomology of a loop without marks is that of `A⟨1⟩`: one-dimensional in the
degrees `1 - n, 3 - n, …, n - 1`, and zero in the other degrees. -/
theorem finrank_cohomology_of_loops_eq_one (Γ : ClosedGraph Empty) (hl : Γ.loops = 1) (n : ℕ)
    (j : ℤ) :
    Module.finrank ℚ (Γ.cohomology n j)
      = if ∃ i : ℕ, i < n ∧ j = 2 * i + 1 - n then 1 else 0 := by
  refine (finrank_cohomology_factorization_of_loops_eq_one Γ hl n (Γ.parity : ZMod 2) j).trans
    (if_congr ?_ rfl rfl)
  have hΓ := eq_unmarkedLoops Γ
  rw [hl] at hΓ
  rw [hΓ, parity_unmarkedLoops]
  simp

section nEqualsTwo

open scoped TensorProduct DirectSum

/-- Value. For `n = 2` the cohomology of the graph `theta`, a wide edge whose two leaving edges
return to it on the same side, has total dimension `2`: one circle is left when the wide edge is
deleted, and `H(Γ)` is one copy of `ℚ[X]/(X²)`. -/
theorem finrank_cohomology_theta : Module.finrank ℚ (⨁ j : ℤ, theta.cohomology 2 j) = 2 := by
  have hp : ((theta.wide.length + theta.numCirclesDeletingWideEdges : ℕ) : ZMod 2)
      = (theta.parity : ZMod 2) := by
    rw [numCirclesDeletingWideEdges_theta, parity_theta]
    rfl
  obtain ⟨e⟩ := theta.nonempty_cohomology_linearEquiv rfl hp
  rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2,
    numCirclesDeletingWideEdges_theta]
  rfl

/-- Value. For `n = 2` the cohomology of the graph of the closure of the braid `σ₁σ₂` with both
crossings made wide has total dimension `2`: one circle is left when the two wide edges are
deleted. -/
theorem finrank_cohomology_braidGraph :
    Module.finrank ℚ (⨁ j : ℤ, braidGraph.cohomology 2 j) = 2 := by
  have hp : ((braidGraph.wide.length + braidGraph.numCirclesDeletingWideEdges : ℕ) : ZMod 2)
      = (braidGraph.parity : ZMod 2) := by
    rw [numCirclesDeletingWideEdges_braidGraph, parity_braidGraph]
    rfl
  obtain ⟨e⟩ := braidGraph.nonempty_cohomology_linearEquiv rfl hp
  rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2,
    numCirclesDeletingWideEdges_braidGraph]
  rfl

/-- Value. For `n = 2` the cohomology of the graph `theta` is one line in each of the degrees
`-1` and `1` and zero in every other degree: the graded dimension is `[2][1] = q⁻¹ + q`. -/
theorem finrank_cohomology_theta_degree (j : ℤ) :
    Module.finrank ℚ (theta.cohomology 2 j) = if j = -1 ∨ j = 1 then 1 else 0 := by
  have hp : ((theta.wide.length + theta.numCirclesDeletingWideEdges : ℕ) : ZMod 2)
      = (theta.parity : ZMod 2) := by
    rw [numCirclesDeletingWideEdges_theta, parity_theta]
    rfl
  rw [theta.finrank_cohomology_two rfl hp j, numCirclesDeletingWideEdges_theta,
    CohomologyRing.finrank_tensorPowerHomogeneousSubmodule_one]
  simp only [Fin.exists_fin_two, Fin.val_zero, Fin.val_one]
  norm_num

/-- Value. For `n = 2` the cohomology of the graph of the braid closure with both crossings made
wide is one line in each of the degrees `-1` and `1` and zero in every other degree. -/
theorem finrank_cohomology_braidGraph_degree (j : ℤ) :
    Module.finrank ℚ (braidGraph.cohomology 2 j) = if j = -1 ∨ j = 1 then 1 else 0 := by
  have hp : ((braidGraph.wide.length + braidGraph.numCirclesDeletingWideEdges : ℕ) : ZMod 2)
      = (braidGraph.parity : ZMod 2) := by
    rw [numCirclesDeletingWideEdges_braidGraph, parity_braidGraph]
    rfl
  rw [braidGraph.finrank_cohomology_two rfl hp j, numCirclesDeletingWideEdges_braidGraph,
    CohomologyRing.finrank_tensorPowerHomogeneousSubmodule_one]
  simp only [Fin.exists_fin_two, Fin.val_zero, Fin.val_one]
  norm_num

/-- Value. For `n = 2` the factorization of the graph `theta` has its cohomology, of total
dimension `2`, in the parity `0`, the parity `p(Γ)` of its two circles, and none in the parity
`1`. -/
theorem finrank_cohomology_factorization_theta :
    Module.finrank ℚ (⨁ j : ℤ, (theta.factorization 2).cohomology 0 j) = 2 ∧
      ∀ j : ℤ, Subsingleton ((theta.factorization 2).cohomology 1 j) := by
  have h0 : ((theta.wide.length + theta.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = 0 := by
    rw [numCirclesDeletingWideEdges_theta]
    rfl
  refine ⟨?_, fun j => theta.subsingleton_cohomology_of_ne rfl ?_ j⟩
  · obtain ⟨e⟩ := theta.nonempty_directSum_cohomology_linearEquiv rfl
    rw [h0] at e
    rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2,
      numCirclesDeletingWideEdges_theta]
    rfl
  · rw [h0]
    decide

/-- Value. The circle with two marks is one circle. -/
theorem numCirclesDeletingWideEdges_circleTwoMarks :
    circleTwoMarks.numCirclesDeletingWideEdges = 1 := by
  have hJ : circleTwoMarks.Joined false true := by
    unfold ClosedGraph.Joined
    decide
  have h : Nat.card (Quot circleTwoMarks.Joined) = 1 := by
    refine natCard_quot_eq_one _ false fun m => ?_
    cases m
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hJ
  rw [numCirclesDeletingWideEdges, h]
  rfl

/-- Property. The cohomology of the factorization does not depend on the marks: for `n = 2` the
factorization of the circle with two marks has, like that of the circle with one mark, cohomology
of total dimension `2` in the parity `1` and none in the parity `0`. -/
theorem finrank_cohomology_factorization_circleTwoMarks :
    Module.finrank ℚ (⨁ j : ℤ, (circleTwoMarks.factorization 2).cohomology 1 j) = 2 ∧
      ∀ j : ℤ, Subsingleton ((circleTwoMarks.factorization 2).cohomology 0 j) := by
  have h1 : ((circleTwoMarks.wide.length + circleTwoMarks.numCirclesDeletingWideEdges : ℕ) :
      ZMod 2) = 1 := by
    rw [numCirclesDeletingWideEdges_circleTwoMarks]
    rfl
  refine ⟨?_, fun j => circleTwoMarks.subsingleton_cohomology_of_ne rfl ?_ j⟩
  · obtain ⟨e⟩ := circleTwoMarks.nonempty_directSum_cohomology_linearEquiv rfl
    rw [h1] at e
    rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2,
      numCirclesDeletingWideEdges_circleTwoMarks]
    rfl
  · rw [h1]
    decide

end nEqualsTwo

section nEqualsOne

open RingTheory.Sequence

/-- A factorization over the polynomial ring without variables whose cohomology is cyclic for the
unit ideal has no cohomology. -/
theorem subsingleton_cohomology_of_isCyclicCohomology_top {ι κ : Type} [IsEmpty κ] {f : κ → ι}
    {hf : Function.Injective f} {n : ℕ} {w : MvPolynomial κ ℚ}
    {X : GradedFactorization ι n (MvPolynomial.rename f w)} {I : Ideal (MvPolynomial ι ℚ)}
    {g : X.Gen} (hX : GradedFactorization.IsCyclicCohomology X I g) (hI : I = ⊤) (ε : ZMod 2)
    (j : ℤ) : Subsingleton ((X.restrict f hf).cohomology ε j) := by
  refine ⟨fun a b => ?_⟩
  have key : ∀ c : (X.restrict f hf).cohomology ε j, c = 0 := by
    intro c
    obtain ⟨x, hx, hd, rfl⟩ := GradedFactorization.exists_closedClass_eq c
    rw [GradedFactorization.closedClass_eq_zero_iff]
    refine hX.2.1 x hd ?_
    rw [hI]
    exact Submodule.mem_top
  rw [key a, key b]

/-- Property. For `n = 1` the factorization of a closed graph with a wide edge, and without loops
that carry no mark, has no cohomology in any parity and degree: the polynomial `u₂` of a wide
edge is then the constant `-2`, so the factorization of the wide edge is contractible. -/
theorem subsingleton_cohomology_factorization_one_of_wide (Γ : ClosedGraph M) (hl : Γ.loops = 0)
    (hw : Γ.wide ≠ []) (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((Γ.factorization 1).cohomology ε j) := by
  have hunit : IsUnit (-2 : MvPolynomial M ℚ) := by
    have h : IsUnit (MvPolynomial.C (-2 : ℚ) : MvPolynomial M ℚ) :=
      (isUnit_iff_ne_zero.2 (by norm_num)).map MvPolynomial.C
    have e : (MvPolynomial.C (-2 : ℚ) : MvPolynomial M ℚ) = -2 := by
      rw [map_neg, map_ofNat]
    rwa [e] at h
  have key : ∀ (l : List (Σ w : MvPolynomial M ℚ, GradedFactorization M 1 w))
      (h0 : (l.map Sigma.fst).sum = MvPolynomial.rename Empty.elim 0),
      l = graphPieces 1 Γ.wide Γ.arcs →
      Subsingleton ((((tensorList 1 l).ofEq h0).restrict Empty.elim
        (Function.injective_of_subsingleton _)).cohomology ε j) := by
    rintro l h0 rfl
    obtain ⟨emb, hK, -⟩ := exists_isKoszulOver_tensorList 1 Γ.wide Γ.arcs
      (fun _ => true) (fun _ => true) fun _ => true
    obtain ⟨t, wide', hwide⟩ := List.exists_cons_of_ne_nil hw
    -- the pairs of the first wide edge come first
    have hkp : ∃ p₁ b rest, koszulPairs 1 Γ.wide Γ.arcs (fun _ => true) (fun _ => true)
        (fun _ => true) = p₁ :: (wideEdgeU₂ 1 (MvPolynomial.X (t 0)) (MvPolynomial.X (t 1))
          (MvPolynomial.X (t 2)) (MvPolynomial.X (t 3)), b, true) :: rest := by
      rw [hwide]
      exact ⟨_, _, _, rfl⟩
    obtain ⟨p₁, b, rest₀, hkp⟩ := hkp
    -- the pair with `u₂ = -2` is moved to the front
    have hperm : ∃ l', (koszulPairs 1 Γ.wide Γ.arcs (fun _ => true) (fun _ => true)
        fun _ => true).Perm l' ∧ ∃ rest, l'.map Kos.chosen = (-2 : MvPolynomial M ℚ) :: rest := by
      rw [hkp]
      refine ⟨_, List.Perm.swap _ _ _, (p₁ :: rest₀).map Kos.chosen, ?_⟩
      rw [List.map_cons]
      congr 1
      exact wideEdgeU₂_one _ _ _ _
    obtain ⟨l', hp, rest, hl'⟩ := hperm
    have hreg : IsWeaklyRegular (MvPolynomial M ℚ) (l'.map Kos.chosen) := by
      rw [hl']
      refine isWeaklyRegular_of_forall_mul_mem _ fun n hn m hm => ?_
      cases n with
      | zero =>
        rw [List.take_zero, Ideal.ofList_nil] at hm ⊢
        have h2 : (-2 : MvPolynomial M ℚ) * m = 0 := hm
        exact (hunit.mul_right_eq_zero.1 h2 : m = 0)
      | succ n =>
        have htop : Ideal.ofList (((-2 : MvPolynomial M ℚ) :: rest).take (n + 1)) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _
            (Ideal.subset_span (by rw [List.take_succ_cons]; exact List.mem_cons_self)) hunit
        rw [htop]
        exact Submodule.mem_top
    have hC := GradedFactorization.IsKoszulOver.isCyclicCohomology
      (F := (tensorList 1 (graphPieces 1 Γ.wide Γ.arcs)).ofEq h0) hK (map_zero _) ()
      (fun _ => rfl) ⟨l', hp, hreg⟩
    refine subsingleton_cohomology_of_isCyclicCohomology_top hC ?_ ε j
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ?_) hunit
    have hmem : (-2 : MvPolynomial M ℚ) ∈ l'.map Kos.chosen := by
      rw [hl']
      exact List.mem_cons_self
    exact (hp.map Kos.chosen).mem_iff.2 hmem
  exact key _ _ (Γ.pieces_eq_graphPieces 1 hl)

end nEqualsOne

section nEqualsThree

open MvPolynomial GradedFactorization RingTheory.Sequence

namespace ThetaThree

/-- The polynomial ring on the two marks of `theta`. -/
abbrev PB : Type := MvPolynomial Bool ℚ

/-- The variable at the mark `true`, on the left edge. -/
noncomputable abbrev xa : PB := X true

/-- The variable at the mark `false`, on the right edge. -/
noncomputable abbrev xb : PB := X false


/-- For `n = 3` the polynomial `g` is `s⁴ - 4 t s² + 2 t²`. -/
theorem powerSumPoly_three {A : Type*} [CommRing A] (s t : A) :
    powerSumPoly 3 s t = s ^ 4 - 4 * t * s ^ 2 + 2 * t ^ 2 := by
  unfold powerSumPoly
  rw [show (3 : ℕ) + 1 = 2 + 2 from rfl, Polynomial.dickson_add_two,
    show (2 : ℕ) + 1 = 1 + 2 from rfl, Polynomial.dickson_add_two, Polynomial.dickson_two,
    Polynomial.dickson_one]
  simp
  ring

/-- The polynomial `u₂` at the marks of `theta` for `n = 3`. -/
theorem wideEdgeU₂_three_theta :
    wideEdgeU₂ 3 xa xb xb xa = -4 * (xa ^ 2 + xa * xb + xb ^ 2) := by
  have hf : powerSumPoly 3 (Polynomial.C (xb + xa)) (Polynomial.X : Polynomial PB)
      = Polynomial.C ((xb + xa) ^ 4) - Polynomial.C (4 * (xb + xa) ^ 2) * Polynomial.X
        + Polynomial.C 2 * Polynomial.X ^ 2 := by
    rw [powerSumPoly_three, ← Polynomial.C_pow, ← Polynomial.C_pow, Polynomial.C_mul,
      Polynomial.C_ofNat, Polynomial.C_ofNat]
    ring
  unfold wideEdgeU₂
  rw [hf, evalSubFactor_val,
    Polynomial.sum_over_range' _ (by simp) 3 (by
      have : (Polynomial.C ((xb + xa) ^ 4) - Polynomial.C (4 * (xb + xa) ^ 2) * Polynomial.X
          + Polynomial.C 2 * Polynomial.X ^ 2 : Polynomial PB).natDegree ≤ 2 := by
        compute_degree
      omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  simp [Polynomial.powSubPowFactor]
  ring

/-- The polynomial `u₁` at the marks of `theta` for `n = 3`. -/
theorem wideEdgeU₁_three_theta :
    wideEdgeU₁ 3 xa xb xb xa = 4 * ((xa + xb) * (xa ^ 2 + xb ^ 2)) := by
  have hf : powerSumPoly 3 (Polynomial.X : Polynomial PB) (Polynomial.C (xa * xb))
      = Polynomial.X ^ 4 - Polynomial.C (4 * (xa * xb)) * Polynomial.X ^ 2
        + Polynomial.C (2 * (xa * xb) ^ 2) := by
    rw [powerSumPoly_three]
    simp only [map_mul, map_pow, map_ofNat]
  unfold wideEdgeU₁
  rw [hf, evalSubFactor_val,
    Polynomial.sum_over_range' _ (by simp) 5 (by
      have : (Polynomial.X ^ 4 - Polynomial.C (4 * (xa * xb)) * Polynomial.X ^ 2
          + Polynomial.C (2 * (xa * xb) ^ 2) : Polynomial PB).natDegree ≤ 4 := by
        compute_degree
      omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  simp [Polynomial.powSubPowFactor]
  ring

/-- The ideal of the wide edge of `theta` for `n = 3`. -/
noncomputable abbrev thetaIdeal : Ideal PB :=
  Ideal.span {xa ^ 2 + xa * xb + xb ^ 2, xb ^ 3}

/-- The chosen elements of the wide edge of `theta` span the ideal of `a² + ab + b²` and `b³`. -/
theorem ofList_theta :
    Ideal.ofList ((koszulPairs 3 theta.wide theta.arcs (fun _ => true) (fun _ => true)
      fun _ => true).map Kos.chosen) = thetaIdeal := by
  show Ideal.ofList [wideEdgeU₁ 3 xa xb xb xa, wideEdgeU₂ 3 xa xb xb xa] = thetaIdeal
  rw [wideEdgeU₁_three_theta, wideEdgeU₂_three_theta]
  have e1 : (4 : PB) * ((xa + xb) * (xa ^ 2 + xb ^ 2))
      = 4 * xa * (xa ^ 2 + xa * xb + xb ^ 2) + 4 * xb ^ 3 := by ring
  have h4 : IsUnit (4 : PB) := by
    have := (isUnit_iff_ne_zero.2 (four_ne_zero (α := ℚ))).map (MvPolynomial.C (σ := Bool))
    rwa [map_ofNat] at this
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [e1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    · rw [List.mem_singleton] at hp
      rw [hp]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
  · have hq : xa ^ 2 + xa * xb + xb ^ 2 ∈ Ideal.ofList
        [4 * ((xa + xb) * (xa ^ 2 + xb ^ 2)), -4 * (xa ^ 2 + xa * xb + xb ^ 2)] :=
      (Ideal.unit_mul_mem_iff_mem _ h4.neg).1
        (Ideal.subset_span (List.mem_cons_of_mem _ List.mem_cons_self))
    rintro p (rfl | rfl)
    · exact hq
    · refine (Ideal.unit_mul_mem_iff_mem _ h4).1 ?_
      rw [← sub_eq_iff_eq_add'.2 e1]
      exact Ideal.sub_mem _ (Ideal.subset_span List.mem_cons_self) (Ideal.mul_mem_left _ _ hq)

/-- For `n = 3` the cohomology of `theta` is cyclic, with generator in parity `0` and degree
`-3`. -/
theorem exists_isCyclicCohomology_theta :
    ∃ g : (tensorList 3 (theta.pieces 3)).Gen,
      IsCyclicCohomology ((tensorList 3 (theta.pieces 3)).ofEq
          ((theta.sum_pieces 3).trans (map_zero (MvPolynomial.rename Empty.elim)).symm))
            thetaIdeal g ∧
      (tensorList 3 (theta.pieces 3)).parity g = 0 ∧
      (tensorList 3 (theta.pieces 3)).deg g = -3 := by
  have key : ∀ (l : List (Σ w : PB, GradedFactorization Bool 3 w))
      (h0 : (l.map Sigma.fst).sum = MvPolynomial.rename Empty.elim 0),
      l = graphPieces 3 theta.wide theta.arcs →
      ∃ g : (tensorList 3 l).Gen, IsCyclicCohomology ((tensorList 3 l).ofEq h0) thetaIdeal g ∧
        (tensorList 3 l).parity g = 0 ∧ (tensorList 3 l).deg g = -3 := by
    rintro l h0 rfl
    obtain ⟨emb, hK, hpar, hdeg⟩ := exists_isKoszulOver_tensorList 3 theta.wide theta.arcs
      (fun _ => true) (fun _ => true) fun _ => true
    refine ⟨emb (), ?_, hpar.trans rfl, hdeg.trans ?_⟩
    · rw [← ofList_theta]
      refine IsKoszulOver.isCyclicCohomology
        (F := (tensorList 3 (graphPieces 3 theta.wide theta.arcs)).ofEq h0) hK (map_zero _) ()
        (fun _ => rfl) ⟨_, List.Perm.swap _ _ _, ?_⟩
      show IsWeaklyRegular PB [wideEdgeU₂ 3 xa xb xb xa, wideEdgeU₁ 3 xa xb xb xa]
      rw [wideEdgeU₁_three_theta, wideEdgeU₂_three_theta]
      refine isWeaklyRegular_of_forall_mul_mem _ fun k hk m hm => ?_
      have hq0 : xa ^ 2 + xa * xb + xb ^ 2 ≠ 0 := fun h => by
        simpa using congrArg (MvPolynomial.eval fun i => if i then (1 : ℚ) else 0) h
      match k, hk with
      | 0, _ =>
        simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot] at hm ⊢
        have hm' : (-4 : PB) * (xa ^ 2 + xa * xb + xb ^ 2) * m = 0 := hm
        exact (mul_eq_zero.1 hm').resolve_left (mul_ne_zero (by norm_num) hq0)
      | 1, _ =>
        simp only [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton,
          Ideal.mem_span_singleton] at hm ⊢
        have h4 : IsUnit (-4 : PB) := by
          have := (isUnit_iff_ne_zero.2 (neg_ne_zero.2 (four_ne_zero (α := ℚ)))).map
            (MvPolynomial.C (σ := Bool))
          rwa [map_neg, map_ofNat] at this
        have hm' : -4 * (xa ^ 2 + xa * xb + xb ^ 2) ∣
            4 * ((xa + xb) * (xa ^ 2 + xb ^ 2)) * m := hm
        rw [h4.mul_left_dvd] at hm' ⊢
        obtain ⟨c, hc⟩ := hm'
        -- modulo the quadric the cubic is a multiple of `b³`
        have h1 : (4 : PB) * xb ^ 3 * m
            = (xa ^ 2 + xa * xb + xb ^ 2) * (c - 4 * xa * m) := by
          linear_combination hc
        have hp : Prime xb := MvPolynomial.X_prime
        have hnd : ¬ xb ∣ xa ^ 2 + xa * xb + xb ^ 2 := by
          rintro ⟨e, he⟩
          simpa using congrArg (MvPolynomial.eval fun i => if i then (1 : ℚ) else 0) he
        obtain ⟨e, he⟩ : xb ^ 3 ∣ c - 4 * xa * m :=
          hp.pow_dvd_of_dvd_mul_left 3 hnd ⟨4 * m, by rw [← h1]; ring⟩
        refine (IsUnit.dvd_mul_left (u := (4 : PB)) ?_).1 ⟨e, ?_⟩
        · simpa using h4.neg
        · refine mul_left_cancel₀ (pow_ne_zero 3 (MvPolynomial.X_ne_zero (R := ℚ) false)) ?_
          rw [he] at h1
          linear_combination h1
    · rfl
  exact key _ _ (theta.pieces_eq_graphPieces 3 rfl)

/-- The monomials `1, a, b, a², b², a²b`. -/
noncomputable abbrev mons : Fin 6 → PB :=
  ![1, xa, xb, xa ^ 2, xb ^ 2, xa ^ 2 * xb]

/-- Every polynomial is, modulo `a² + ab + b²` and `b³`, a combination of the six monomials. -/
theorem exists_reduce_theta (p : PB) : ∃ (w : Fin 6 → ℚ) (u v : PB),
    p = ∑ i, C (w i) * mons i + u * (xa ^ 2 + xa * xb + xb ^ 2) + v * xb ^ 3 := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨![r, 0, 0, 0, 0, 0], 0, 0, by simp [Fin.sum_univ_six]⟩
  | add p q hp hq =>
    obtain ⟨w, u, v, rfl⟩ := hp
    obtain ⟨w', u', v', rfl⟩ := hq
    exact ⟨w + w', u + u', v + v', by simp [Fin.sum_univ_six]; ring⟩
  | mul_X p z hp =>
    obtain ⟨w, u, v, rfl⟩ := hp
    cases z
    · exact ⟨![0, 0, w 0, -w 1, w 2 - w 1, w 3], u * xb + C (w 1) + C (w 5) * xb ^ 2,
        v * xb + C (w 4) + C (w 5) * (-xa - xb), by simp [Fin.sum_univ_six]; ring⟩
    · exact ⟨![0, w 0, 0, w 1 - w 2, -w 2, -w 4],
        u * xa + C (w 2) + C (w 3) * (xa - xb) + C (w 4) * xb + C (w 5) * (xa * xb - xb ^ 2),
        v * xa + C (w 3) - C (w 4) + C (w 5) * xb, by simp [Fin.sum_univ_six]; ring⟩

/-- The exponent vector of `aⁱ bᵏ`. -/
noncomputable abbrev expo (i k : ℕ) : Bool →₀ ℕ :=
  Finsupp.single true i + Finsupp.single false k

/-- The coefficient of `aⁱ bᵏ`. -/
theorem coeff_X_pow_mul_X_pow (i k i' k' : ℕ) :
    coeff (expo i k) (xa ^ i' * xb ^ k') = if i' = i ∧ k' = k then 1 else 0 := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, monomial_mul, one_mul,
    coeff_monomial]
  refine if_congr ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩ rfl rfl
  · simpa using DFunLike.congr_fun h true
  · simpa using DFunLike.congr_fun h false

/-- Six functionals that vanish on the ideal, one for each monomial and in its degree. -/
theorem exists_functionals_theta :
    ∃ ψ : PB →ₗ[ℚ] (Fin 6 → ℚ),
      (∀ u, ψ (u * (xa ^ 2 + xa * xb + xb ^ 2)) = 0) ∧ (∀ v, ψ (v * xb ^ 3) = 0) ∧
      (∀ i, ψ (mons i) = Pi.single i 1) ∧
      ∀ (d : ℤ) (p : PB), HasDegree p d →
        ∀ i, (![0, 2, 2, 4, 4, 6] i : ℤ) ≠ d → ψ p i = 0 := by
  let c : ℕ → ℕ → PB →ₗ[ℚ] ℚ := fun i k => MvPolynomial.lcoeff ℚ (expo i k)
  have hc : ∀ i k i' k', c i k (xa ^ i' * xb ^ k') = if i' = i ∧ k' = k then 1 else 0 :=
    coeff_X_pow_mul_X_pow
  let ψ : PB →ₗ[ℚ] (Fin 6 → ℚ) := LinearMap.pi
    ![c 0 0, c 1 0, c 0 1, c 2 0 - c 1 1, c 0 2 - c 1 1, c 2 1 - c 1 2]
  have hex : ∀ v : Bool →₀ ℕ, v = expo (v true) (v false) := fun v => by
    ext b; cases b <;> simp
  have hkill : ∀ u : PB, ψ (u * (xa ^ 2 + xa * xb + xb ^ 2)) = 0 ∧ ψ (u * xb ^ 3) = 0 := by
    intro u
    induction u using MvPolynomial.induction_on' with
    | monomial v r =>
      have e : monomial v r = r • (xa ^ v true * xb ^ v false) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, monomial_mul, one_mul,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact congrArg (fun v => monomial v r) (hex v)
      rw [e, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul]
      have e1 : xa ^ v true * xb ^ v false * (xa ^ 2 + xa * xb + xb ^ 2)
          = xa ^ (v true + 2) * xb ^ v false + xa ^ (v true + 1) * xb ^ (v false + 1)
            + xa ^ v true * xb ^ (v false + 2) := by ring
      have e2 : xa ^ v true * xb ^ v false * xb ^ 3 = xa ^ v true * xb ^ (v false + 3) := by ring
      rw [e1, e2]
      constructor <;> refine smul_eq_zero_of_right r (funext fun i => ?_) <;>
        fin_cases i <;> simp [ψ, hc]
    | add p q hp hq =>
      rw [add_mul, add_mul, map_add, map_add, hp.1, hp.2, hq.1, hq.2]
      simp
  refine ⟨ψ, fun u => (hkill u).1, fun v => (hkill v).2, fun i => ?_, fun d p hp i hi => ?_⟩
  · have e : ∀ i, mons i = xa ^ (![0, 1, 0, 2, 0, 2] i) * xb ^ (![0, 0, 1, 0, 2, 1] i) := by
      intro i; fin_cases i <;> simp
    rw [e]
    funext k
    have h0 : ∀ i k, c i k 1 = if 0 = i ∧ 0 = k then 1 else 0 := fun i k => by
      simpa using hc i k 0 0
    have ha : ∀ i k j, c i k (xa ^ j) = if j = i ∧ 0 = k then 1 else 0 := fun i k j => by
      simpa using hc i k j 0
    have hb : ∀ i k j, c i k (xb ^ j) = if 0 = i ∧ j = k then 1 else 0 := fun i k j => by
      simpa using hc i k 0 j
    have ha₁ : ∀ i k, c i k xa = if 1 = i ∧ 0 = k then 1 else 0 := fun i k => by
      simpa using ha i k 1
    have hb₁ : ∀ i k, c i k xb = if 0 = i ∧ 1 = k then 1 else 0 := fun i k => by
      simpa using hb i k 1
    have hab : ∀ i k, c i k (xa ^ 2 * xb) = if 2 = i ∧ 1 = k then 1 else 0 := fun i k => by
      simpa using hc i k 2 1
    fin_cases i <;> fin_cases k <;> simp [ψ, h0, ha, hb, ha₁, hb₁, hab]
  · have hv : ∀ k l, (2 * (k + l : ℕ) : ℤ) ≠ d → c k l p = 0 := by
      intro k l hkl
      by_contra h
      exact hkl (by simpa [map_add, Finsupp.degree_single] using
        (hasDegree_iff p d).1 hp (expo k l) h)
    fin_cases i <;> simp at hi <;> simp [ψ]
    · exact hv 0 0 (by simpa using hi)
    · exact hv 1 0 (by simpa using hi)
    · exact hv 0 1 (by simpa using hi)
    · rw [hv 2 0 (by simpa using hi), hv 1 1 (by simpa using hi), sub_zero]
    · rw [hv 0 2 (by simpa using hi), hv 1 1 (by simpa using hi), sub_zero]
    · rw [hv 2 1 (by simpa using hi), hv 1 2 (by simpa using hi), sub_zero]

/-- Coordinates in the quotient, each in the degree of its monomial. -/
theorem exists_coordinates_theta :
    ∃ φ : (PB ⧸ thetaIdeal) ≃ₗ[ℚ] (Fin 6 → ℚ), ∀ (d : ℤ) (p : PB), HasDegree p d →
      ∀ i, (![0, 2, 2, 4, 4, 6] i : ℤ) ≠ d → φ (Ideal.Quotient.mk thetaIdeal p) i = 0 := by
  obtain ⟨ψ, hq, hb, hm, hd⟩ := exists_functionals_theta
  have hJ : ∀ p ∈ thetaIdeal, ψ p = 0 := fun p hp => by
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hp
    rw [map_add, hq, hb, add_zero]
  let Ψ : (PB ⧸ thetaIdeal) →ₗ[ℚ] (Fin 6 → ℚ) :=
    Submodule.liftQ ((thetaIdeal).restrictScalars ℚ) ψ fun p hp => hJ p hp
  have hw : ∀ w : Fin 6 → ℚ, ψ (∑ i, C (w i) * mons i) = w := fun w => by
    simp [← smul_eq_C_mul, hm, ← Pi.single_smul', Finset.univ_sum_single]
  refine ⟨LinearEquiv.ofBijective Ψ ⟨?_, fun w => ⟨Ideal.Quotient.mk thetaIdeal _, hw w⟩⟩,
    fun d p hp i hi => hd d p hp i hi⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨w, u, v, rfl⟩ := exists_reduce_theta p
  have h : ψ (∑ i, C (w i) * mons i + u * (xa ^ 2 + xa * xb + xb ^ 2) + v * xb ^ 3) = 0 := hx
  rw [map_add, map_add, hq, hb, add_zero, add_zero, hw] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, h]
  simpa using Ideal.add_mem _ ((thetaIdeal).mul_mem_left u (Ideal.subset_span (Or.inl rfl)))
    ((thetaIdeal).mul_mem_left v (Ideal.subset_span (Or.inr rfl)))

end ThetaThree

open ThetaThree in
set_option maxRecDepth 10000 in
/-- Value. For `n = 3` the graded dimension of the cohomology of `theta` is
`[3][2] = q⁻³ + 2 q⁻¹ + 2 q + q³`: one line in each of the degrees `-3` and `3`, two in each of
the degrees `-1` and `1`, and zero in every other degree. -/
theorem finrank_cohomology_theta_three (j : ℤ) :
    Module.finrank ℚ (theta.cohomology 3 j) =
      if j = -3 ∨ j = 3 then 1 else if j = -1 ∨ j = 1 then 2 else 0 := by
  classical
  obtain ⟨g, hg, hpar, hdeg⟩ := exists_isCyclicCohomology_theta
  obtain ⟨φ, hφ⟩ := exists_coordinates_theta
  have hT : ∀ t ∈ ({xa ^ 2 + xa * xb + xb ^ 2, xb ^ 3} : Set PB), ∃ k, HasDegree t k := by
    rintro t (rfl | rfl)
    · refine ⟨2 + 2, ?_⟩
      rw [pow_two, pow_two]
      exact (((HasDegree.X true).mul (HasDegree.X true)).add
        ((HasDegree.X true).mul (HasDegree.X false))).add
          ((HasDegree.X false).mul (HasDegree.X false))
    · rw [pow_three]
      exact ⟨_, (HasDegree.X false).mul ((HasDegree.X false).mul (HasDegree.X false))⟩
  have hp : (theta.parity : ZMod 2) = 0 := by rw [parity_theta]; rfl
  let d : Fin 6 → ℤ := ![0, 2, 2, 4, 4, 6]
  let Θ := LinearMap.funLeft ℚ ℚ (Subtype.val : {i // d i = j + 3} → Fin 6) ∘ₗ φ.toLinearMap ∘ₗ
      hg.cyclicCoefficient (f := Empty.elim) (hf := Function.injective_of_subsingleton _) j
  have hd : j - (tensorList 3 (theta.pieces 3)).deg g = j + 3 := by rw [hdeg]; ring
  have hinj : Function.Injective Θ := by
    intro x y h
    apply hg.cyclicCoefficient_injective j
    apply φ.injective
    funext i
    by_cases hi : d i = j + 3
    · exact congrFun h ⟨i, hi⟩
    · obtain ⟨p, hp, e⟩ := hg.exists_hasDegree_cyclicCoefficient j x
      obtain ⟨q, hq, e'⟩ := hg.exists_hasDegree_cyclicCoefficient j y
      rw [e, e', hφ _ p (hd ▸ hp) i hi, hφ _ q (hd ▸ hq) i hi]
  have hsurj : Function.Surjective Θ := by
    intro w
    obtain ⟨x, hx⟩ := φ.surjective fun i => if hi : d i = j + 3 then w ⟨i, hi⟩ else 0
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hg.exists_cyclicCoefficient_eq (f := Empty.elim)
      (hf := Function.injective_of_subsingleton _) hT rfl j
      (p := degreeComponent (j - (tensorList 3 (theta.pieces 3)).deg g) p)
      (hasDegree_degreeComponent _ p)
    refine ⟨c, funext fun i => ?_⟩
    show φ (hg.cyclicCoefficient j c) i.1 = w i
    rw [hc, hd]
    have e : p = ∑ k ∈ p.support, monomial k (coeff k p) := p.as_sum
    have hrest : φ (Ideal.Quotient.mk thetaIdeal (p - degreeComponent (j + 3) p)) i.1 = 0 := by
      rw [(p - degreeComponent (j + 3) p).as_sum, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k hk => ?_
      refine hφ (2 * (k.degree : ℤ)) _ ((hasDegree_iff _ _).2 fun v hv => ?_) _ fun hki => ?_
      · rw [coeff_monomial] at hv
        split_ifs at hv with h
        · rw [h]
        · exact absurd rfl hv
      · refine MvPolynomial.mem_support_iff.1 hk ?_
        have h : 2 * (k.degree : ℤ) = j + 3 := hki ▸ i.2
        simp [degreeComponent, MvPolynomial.coeff_weightedHomogeneousComponent,
          MatrixFactorization.weight_two, h]
    rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at hrest
    rw [← hrest, hx]
    exact dif_pos i.2
  have e := (LinearEquiv.ofBijective Θ ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at e
  have hcard : ∀ ε : ZMod 2,
      ((tensorList 3 (theta.pieces 3)).ofEq
        ((theta.sum_pieces 3).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).parity g
          = ε →
      Module.finrank ℚ ((((tensorList 3 (theta.pieces 3)).ofEq
        ((theta.sum_pieces 3).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).restrict
          Empty.elim (Function.injective_of_subsingleton _)).cohomology ε j) =
        Fintype.card {i // d i = j + 3} := by
    rintro ε rfl
    exact e
  show Module.finrank ℚ ((theta.factorization 3).cohomology (theta.parity : ZMod 2) j) = _
  unfold factorization
  rw [hp]
  have hc0 := hcard 0 hpar
  refine hc0.trans ?_
  rw [Fintype.card_subtype]
  by_cases h : j = -3 ∨ j = -1 ∨ j = 1 ∨ j = 3
  · rcases h with rfl | rfl | rfl | rfl <;> decide
  · simp only [not_or] at h
    rw [if_neg (by tauto), if_neg (by tauto), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;> simp [d] <;> omega

end nEqualsThree

end ClosedGraph

end KhovanovRozansky
