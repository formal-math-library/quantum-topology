/-
Tests of the theta graph.
-/
import Canon.Jacobi.LoopPart
import Canon.Jacobi.MarkedOpenDiagram.Sanity
import Canon.Jacobi.Operations
import Canon.FurtherTheorems.LoopExpansion

/-!
# Tests of the theta graph

* Without legs it is the plane theta graph of the library, two vertices joined by three edges.
* It is a connected trivalent graph with two loops, and every edge joins the two vertices.  The
  dumbbell also has two loops, but two of its edges are loops at a vertex.
* The three marks lie on the same side: a leg summed over the three edges at a vertex is zero, so
  the marks `x ^ 2, 1, 1`, the marks `x, x, 1` and the marks `x, 1, x` add up to zero.  This is
  the rule `x₁ + x₂ + x₃ = 0` of the source for the variables of the three edges.
* The theta graph marked by `x, x, 1` is not zero, and it is minus the theta graph with the same
  cyclic order of the edges at both vertices.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

namespace ThetaGraphTest

open Jacobi MarkedOpenDiagram PowerSeries TangleDiagram

/-! ### The graph -/

/-- **Without legs** the marked theta graph is the plane theta graph. -/
theorem attachGraph_zero : ∀ (f : Fin 3 → PowerSeries ℚ) (v : Fin 2) (i : Fin 3),
    ∃ w j, Diagram.theta.pair (Sum.inl (v, i)) = Sum.inl (w, j) ∧
      ((thetaGraph f).attachGraph fun _ => 0).pair (Sum.inl (Sum.inl v, i)) =
        Sum.inl (Sum.inl w, j) := by
  intro f v i
  refine ⟨v + 1, -i, rfl, ?_⟩
  fin_cases v <;> fin_cases i <;> rfl

/-- **Two loops**: the theta graph is a connected trivalent graph with two loops. -/
theorem isLoopGraph_two : ∀ f : Fin 3 → PowerSeries ℚ, (thetaGraph f).IsLoopGraph 2 := by
  intro f
  refine ⟨⟨⟨Sum.inl (Sum.inl (0 : Fin 2))⟩, ?_⟩, rfl⟩
  have hadj : ∀ x, ((thetaGraph f).attachGraph fun _ => 1).Linked (Diagram.vertexOf x)
      (Diagram.vertexOf (((thetaGraph f).attachGraph fun _ => 1).pair x)) :=
    fun x => Relation.ReflTransGen.single ⟨x, rfl, rfl⟩
  have hmid : ∀ e : Fin 3, ((thetaGraph f).attachGraph fun _ => 1).Linked
      (Sum.inl (Sum.inl (0 : Fin 2))) (Sum.inl (Sum.inr ⟨e, 0⟩)) :=
    fun e => hadj (Sum.inl (Sum.inl (0 : Fin 2), e))
  have hroot : ∀ a, ((thetaGraph f).attachGraph fun _ => 1).Linked
      (Sum.inl (Sum.inl (0 : Fin 2))) a := by
    rintro (((v : Fin 2) | ⟨e, i⟩) | ⟨e, i⟩)
    · fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hmid 0).trans (hadj (Sum.inl (Sum.inr ⟨(0 : Fin 3), 0⟩, 1)))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hmid e
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hmid e).trans (hadj (Sum.inl (Sum.inr ⟨e, 0⟩, 0)))
  exact fun a b => (Diagram.Linked.symm (hroot a)).trans (hroot b)

/-- The dumbbell marked by the series `f`: a loop at each of two vertices, the edges `0` and `1`,
and the edge `2` between the vertices. -/
abbrev dumbbell (f : Fin 3 → PowerSeries ℚ) : MarkedOpenDiagram ℚ where
  V := Fin 2
  E := Fin 3
  glue := Sum.elim (fun x => Sum.inr (![![(0, 0), (0, 1), (2, 0)], ![(1, 0), (1, 1), (2, 1)]] x.1 x.2))
    fun y => Sum.inl (![![(0, 0), (0, 1)], ![(1, 0), (1, 1)], ![(0, 2), (1, 2)]] y.1 y.2)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := f

/-- The dumbbell has two loops as well. -/
theorem isLoopGraph_dumbbell : ∀ f : Fin 3 → PowerSeries ℚ, (dumbbell f).IsLoopGraph 2 := by
  intro f
  refine ⟨⟨⟨Sum.inl (Sum.inl 0)⟩, ?_⟩, rfl⟩
  have hadj : ∀ x, ((dumbbell f).attachGraph fun _ => 1).Linked (Diagram.vertexOf x)
      (Diagram.vertexOf (((dumbbell f).attachGraph fun _ => 1).pair x)) :=
    fun x => Relation.ReflTransGen.single ⟨x, rfl, rfl⟩
  have hbar := hadj (Sum.inl (Sum.inl 0, 2))
  have hend := hbar.trans (hadj (Sum.inl (Sum.inr ⟨2, 0⟩, 1)))
  have hmid : ∀ e : Fin 3, ((dumbbell f).attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0))
      (Sum.inl (Sum.inr ⟨e, 0⟩)) := by
    intro e
    fin_cases e
    · exact hadj (Sum.inl (Sum.inl 0, 0))
    · exact hend.trans (hadj (Sum.inl (Sum.inl 1, 0)))
    · exact hbar
  have hroot : ∀ a, ((dumbbell f).attachGraph fun _ => 1).Linked (Sum.inl (Sum.inl 0)) a := by
    rintro ((v | ⟨e, i⟩) | ⟨e, i⟩)
    · fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact hend
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hmid e
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hmid e).trans (hadj (Sum.inl (Sum.inr ⟨e, 0⟩, 0)))
  exact fun a b => (Diagram.Linked.symm (hroot a)).trans (hroot b)

/-- An edge of the graph is a loop when both its ends are at one vertex. -/
def IsLoop (M : MarkedOpenDiagram ℚ) (e : M.E) : Prop :=
  ∃ v i j, M.glue (Sum.inr (e, 0)) = Sum.inl (v, i) ∧ M.glue (Sum.inr (e, 1)) = Sum.inl (v, j)

/-- **No edge is a loop**: every edge of the theta graph joins the two vertices. -/
theorem not_isLoop : ∀ (f : Fin 3 → PowerSeries ℚ) (e : Fin 3), ¬ IsLoop (thetaGraph f) e := by
  rintro f e ⟨v, i, j, h₀, h₁⟩
  have h₀ : (0 : Fin 2) = v := congrArg Prod.fst (Sum.inl_injective h₀)
  have h₁ : (1 : Fin 2) = v := congrArg Prod.fst (Sum.inl_injective h₁)
  exact absurd (h₀.trans h₁.symm) (by decide)

/-- Non-example: the dumbbell has a loop. -/
theorem isLoop_dumbbell (f : Fin 3 → PowerSeries ℚ) : IsLoop (dumbbell f) (0 : Fin 3) :=
  ⟨0, 0, 1, rfl, rfl⟩

/-! ### Open diagrams given by a graph -/

section Classes

variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

/-- The open diagram with the graph `G`. -/
abbrev openOf (G : Diagram V L) (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) :
    TangleDiagram Unit where
  V := V
  L := L
  graph := G
  legs := fun _ => Finset.univ.toList
  legs_nodup := fun _ => Finset.nodup_toList _
  legs_disjoint := fun s t hst => absurd (Subsingleton.elim s t) hst
  legs_cover := fun l => ⟨(), Finset.mem_toList.mpr (Finset.mem_univ l)⟩
  linked_leg := h

open Classical in
/-- The class of the graph `G` in the space of open diagrams, zero when a component has no leg. -/
def cls (G : Diagram V L) : OpenSpace ℚ :=
  if h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) then TangleSpace.of ℚ _ (openOf G h) else 0

/-- The class of a graph is that of the open diagram when every vertex is joined to a leg. -/
theorem cls_eq {G : Diagram V L} (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) :
    cls G = TangleSpace.of ℚ _ (openOf G h) :=
  dif_pos h

/-- The relation AS: exchanging two half-edges at a vertex changes the sign. -/
theorem cls_conj_swap {G : Diagram V L} (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) (v : V)
    {i j : Fin 3} (hij : i ≠ j) :
    (∀ u, ∃ l, (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked (Sum.inl u)
      (Sum.inr l)) ∧ cls (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = -cls G := by
  have h' : ∀ u, ∃ l, (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked (Sum.inl u)
    (Sum.inr l) := ((openOf G h).swapSlots v i j).linked_leg
  refine ⟨h', ?_⟩
  rw [cls_eq h, cls_eq h']
  exact TangleSpace.of_swapSlots (openOf G h) v hij

/-- The relation IHX at the edge that joins slot `0` of `v` to slot `0` of `w`. -/
theorem cls_ihx {G : Diagram V L} (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l)) {v w : V}
    (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    (∀ j ≠ 0, ∀ u, ∃ l, (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Linked
      (Sum.inl u) (Sum.inr l)) ∧
    cls G = cls (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
      cls (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  have h' : ∀ j ≠ 0, ∀ u, ∃ l, (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Linked
    (Sum.inl u) (Sum.inr l) := fun j hj => ((openOf G h).ihxSwap v w j hG hj).linked_leg
  refine ⟨h', ?_⟩
  rw [cls_eq h, cls_eq (h' 1 (by decide)), cls_eq (h' 2 (by decide))]
  exact TangleSpace.of_ihx (openOf G h) hG hvw

/-- Graphs that differ by a renaming of the vertices and legs have the same class. -/
theorem cls_map {V' L' : Type} [Fintype V'] [Fintype L'] [DecidableEq V'] [DecidableEq L']
    {G : Diagram V L} {G' : Diagram V' L'} (h : ∀ v, ∃ l, G.Linked (Sum.inl v) (Sum.inr l))
    (h' : ∀ v, ∃ l, G'.Linked (Sum.inl v) (Sum.inr l)) (f : V ≃ V') (g : L ≃ L')
    (hp : ∀ x, G'.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (G.pair x)) : cls G' = cls G := by
  rw [cls_eq h, cls_eq h']
  refine TangleSpace.of_iso (Iso.of_pair (D := openOf G h) (E := openOf G' h') f g hp fun s => ?_)
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    ((Finset.nodup_toList _).map g.injective)).2 fun l => ?_
  simpa using ⟨g.symm l, g.apply_symm_apply l⟩

omit [Fintype V] [Fintype L]

/-- The pairing `p` in which the half-edge in slot `i` of `v` and the one in slot `j` of `w` have
exchanged their partners. -/
abbrev ex (v w : V) (i j : Fin 3) (p : HalfEdge V L → HalfEdge V L) (x : HalfEdge V L) :
    HalfEdge V L :=
  Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)) (p (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)) x))

/-- The pairing of a graph in which two half-edges have exchanged their partners. -/
theorem conj_swap_pair (G : Diagram V L) (v w : V) (i j : Fin 3) :
    ⇑(G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).pair = ex v w i j G.pair := by
  ext1 x
  rw [Diagram.map_pair, Equiv.symm_swap]

end Classes

/-! ### Legs -/

/-- The gluing of the theta graph. -/
abbrev glueTheta : (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) :=
  Sum.elim (fun x => Sum.inr (if x.1 = 0 then x.2 else -x.2, x.1))
    fun y => Sum.inl (y.2, if y.2 = 0 then y.1 else -y.1)

/-- The theta graph with `n e` legs on each edge `e`. -/
abbrev graph (n : Fin 3 → ℕ) :
    Diagram (Fin 2 ⊕ Σ e : Fin 3, Fin (n e)) (Σ e : Fin 3, Fin (n e)) :=
  (thetaGraph fun _ => (0 : PowerSeries ℚ)).attachGraph n

/-- The pairing of the theta graph with legs. -/
theorem graph_pair (n : Fin 3 → ℕ) : ⇑(graph n).pair = attachFun glueTheta n := rfl

/-- The theta graph with a leg on the edge `0` is an open diagram. -/
theorem hasLegs (f : Fin 3 → PowerSeries ℚ) {n : Fin 3 → ℕ} (hn : 0 < n 0) :
    (thetaGraph f).HasLegs n := by
  have hleg : ∀ p : Σ e : Fin 3, Fin (n e),
      ((thetaGraph f).attachGraph n).Linked (Sum.inl (Sum.inr p)) (Sum.inr p) :=
    fun p => Relation.ReflTransGen.single ⟨Sum.inl (Sum.inr p, 0), rfl, rfl⟩
  refine ⟨fun e h => absurd h Sum.inl_ne_inr, ?_⟩
  rintro ((v : Fin 2) | p)
  · fin_cases v
    · refine ⟨⟨(0 : Fin 3), ⟨0, hn⟩⟩, Relation.ReflTransGen.head
        ⟨Sum.inl (Sum.inl (0 : Fin 2), 0), rfl, ?_⟩ (hleg _)⟩
      exact congrArg _ ((attachFun_slot (M := thetaGraph f) (e := (0 : Fin 3)) (i := 0) rfl).trans
        (dif_pos hn))
    · refine ⟨⟨(0 : Fin 3), ⟨n 0 - 1, by omega⟩⟩, Relation.ReflTransGen.head
        ⟨Sum.inl (Sum.inl (1 : Fin 2), 0), rfl, ?_⟩ (hleg _)⟩
      exact congrArg _ ((attachFun_slot (M := thetaGraph f) (e := (0 : Fin 3)) (i := 1)
        (by decide : glueTheta (Sum.inl (1, 0)) = Sum.inr (0, 1))).trans (dif_pos hn))
  · exact ⟨p, hleg p⟩

/-- The theta graph with legs, the edge `0` having one, as an open diagram. -/
theorem term_eq (f : Fin 3 → PowerSeries ℚ) (n : Fin 3 → ℕ) (hn : 0 < n 0) :
    (thetaGraph f).term n = cls (graph n) :=
  (dif_pos (hasLegs f hn)).trans (cls_eq (G := graph n) (hasLegs f hn).2).symm

/-! ### A leg summed over the edges at a vertex -/

/-- Two legs on the edge `0`. -/
abbrev n₀ : Fin 3 → ℕ := ![2, 0, 0]

/-- A leg on the edge `0` and one on the edge `1`. -/
abbrev n₁ : Fin 3 → ℕ := ![1, 1, 0]

/-- A leg on the edge `0` and one on the edge `2`. -/
abbrev n₂ : Fin 3 → ℕ := ![1, 0, 1]

/-- The vertices of the theta graph whose first leg has passed from the edge `0` to the edge `1`.
The vertex at that leg and the vertex `0` change places. -/
def vertices₁ : (Fin 2 ⊕ Σ e : Fin 3, Fin (n₀ e)) ≃ Fin 2 ⊕ Σ e : Fin 3, Fin (n₁ e) where
  toFun
    | Sum.inl v => if v = 0 then Sum.inr ⟨1, (0 : Fin 1)⟩ else Sum.inl 1
    | Sum.inr x => if x.2.1 = 0 then Sum.inl 0 else Sum.inr ⟨0, (0 : Fin 1)⟩
  invFun
    | Sum.inl v => if v = 0 then Sum.inr ⟨0, (0 : Fin 2)⟩ else Sum.inl 1
    | Sum.inr x => if x.1 = 1 then Sum.inl 0 else Sum.inr ⟨0, (1 : Fin 2)⟩
  left_inv := by decide
  right_inv := by decide

/-- The legs of the theta graph whose first leg has passed from the edge `0` to the edge `1`. -/
def legs₁ : (Σ e : Fin 3, Fin (n₀ e)) ≃ Σ e : Fin 3, Fin (n₁ e) where
  toFun x := if x.2.1 = 0 then ⟨1, (0 : Fin 1)⟩ else ⟨0, (0 : Fin 1)⟩
  invFun x := if x.1 = 1 then ⟨0, (0 : Fin 2)⟩ else ⟨0, (1 : Fin 2)⟩
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the theta graph whose first leg has passed from the edge `0` to the edge
`2`. -/
def vertices₂ : (Fin 2 ⊕ Σ e : Fin 3, Fin (n₀ e)) ≃ Fin 2 ⊕ Σ e : Fin 3, Fin (n₂ e) where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr x => if x.2.1 = 0 then Sum.inr ⟨2, (0 : Fin 1)⟩ else Sum.inr ⟨0, (0 : Fin 1)⟩
  invFun
    | Sum.inl v => Sum.inl v
    | Sum.inr x => if x.1 = 2 then Sum.inr ⟨0, (0 : Fin 2)⟩ else Sum.inr ⟨0, (1 : Fin 2)⟩
  left_inv := by decide
  right_inv := by decide

/-- The legs of the theta graph whose first leg has passed from the edge `0` to the edge `2`. -/
def legs₂ : (Σ e : Fin 3, Fin (n₀ e)) ≃ Σ e : Fin 3, Fin (n₂ e) where
  toFun x := if x.2.1 = 0 then ⟨2, (0 : Fin 1)⟩ else ⟨0, (0 : Fin 1)⟩
  invFun x := if x.1 = 2 then ⟨0, (0 : Fin 2)⟩ else ⟨0, (1 : Fin 2)⟩
  left_inv := by decide
  right_inv := by decide

/-- The vertex at the first of two legs on the edge `0`. -/
abbrev w : Fin 2 ⊕ Σ e : Fin 3, Fin (n₀ e) := Sum.inr ⟨0, (0 : Fin 2)⟩

/-- The vertex at the leg on the edge `1`. -/
abbrev u₁ : Fin 2 ⊕ Σ e : Fin 3, Fin (n₁ e) := Sum.inr ⟨1, (0 : Fin 1)⟩

/-- The vertex at the leg on the edge `2`. -/
abbrev u₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (n₂ e) := Sum.inr ⟨2, (0 : Fin 1)⟩

/-- The first term of IHX at the edge between the vertex `0` and the vertex `w` has the leg on the
edge `1`. -/
theorem pair₁ : ∀ x : HalfEdge (Fin 2 ⊕ Σ e, Fin (n₀ e)) (Σ e, Fin (n₀ e)),
    ex (Sum.inl 0) (Sum.inl 0) 1 2 (ex (Sum.inl 0) (Sum.inl 0) 0 1 (ex u₁ u₁ 0 2
      (attachFun glueTheta n₁))) (halfEdgeEquiv vertices₁ legs₁ x) =
    halfEdgeEquiv vertices₁ legs₁ (ex (Sum.inl 0) w 2 1 (ex w w 1 2 (ex w w 0 2
      (attachFun glueTheta n₀))) x) := by
  decide

/-- The second term of IHX at the edge between the vertex `0` and the vertex `w` has the leg on the
edge `2`. -/
theorem pair₂ : ∀ x : HalfEdge (Fin 2 ⊕ Σ e, Fin (n₀ e)) (Σ e, Fin (n₀ e)),
    ex u₂ u₂ 1 2 (ex u₂ u₂ 0 2 (ex (Sum.inl 0) (Sum.inl 0) 0 2
      (attachFun glueTheta n₂))) (halfEdgeEquiv vertices₂ legs₂ x) =
    halfEdgeEquiv vertices₂ legs₂ (ex (Sum.inl 0) w 2 2 (ex w w 1 2 (ex w w 0 2
      (attachFun glueTheta n₀))) x) := by
  decide

/-- A leg summed over the three edges at the vertex `0` is zero, the edge `0` carrying one leg
more. -/
theorem term_add_term_add_term (f g h : Fin 3 → PowerSeries ℚ) :
    (thetaGraph f).term n₀ + (thetaGraph g).term n₁ + (thetaGraph h).term n₂ = 0 := by
  rw [term_eq f n₀ (by decide), term_eq g n₁ (by decide), term_eq h n₂ (by decide)]
  have h₀ := (hasLegs 0 (n := n₀) (by decide)).2
  have h₁ := (hasLegs 0 (n := n₁) (by decide)).2
  have h₂ := (hasLegs 0 (n := n₂) (by decide)).2
  obtain ⟨a₁, b₁⟩ := cls_conj_swap (G := graph n₀) h₀ w (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨a₂, b₂⟩ := cls_conj_swap a₁ w (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨a₃, b₃⟩ := cls_conj_swap (G := graph n₁) h₁ u₁ (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨a₄, b₄⟩ := cls_conj_swap a₃ (Sum.inl 0) (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨a₅, b₅⟩ := cls_conj_swap a₄ (Sum.inl 0) (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨a₆, b₆⟩ := cls_conj_swap (G := graph n₂) h₂ (Sum.inl 0) (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨a₇, b₇⟩ := cls_conj_swap a₆ u₂ (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨a₈, b₈⟩ := cls_conj_swap a₇ u₂ (show (1 : Fin 3) ≠ 2 by decide)
  have h := cls_ihx a₂ (v := Sum.inl 0) (w := w)
  rw [conj_swap_pair, conj_swap_pair, graph_pair] at h
  obtain ⟨hl, h⟩ := h (by decide) (by decide)
  have c₁ := cls_map (hl 1 (by decide)) a₅ vertices₁ legs₁ (by
    rw [conj_swap_pair, conj_swap_pair, conj_swap_pair, conj_swap_pair, conj_swap_pair,
      conj_swap_pair, graph_pair, graph_pair]
    exact pair₁)
  have c₂ := cls_map (hl 2 (by decide)) a₈ vertices₂ legs₂ (by
    rw [conj_swap_pair, conj_swap_pair, conj_swap_pair, conj_swap_pair, conj_swap_pair,
      conj_swap_pair, graph_pair, graph_pair]
    exact pair₂)
  rw [← c₁, ← c₂, b₈, b₇, b₆, b₅, b₄, b₃, b₂, b₁] at h
  simp only [neg_neg] at h
  rw [h]
  abel

/-- The theta graph with two legs: marked by powers of `x` with the exponents `n`, of sum two, the
theta graph is the one open diagram of degree three with `n e` legs on each edge `e`. -/
theorem expand_eq {f : Fin 3 → PowerSeries ℚ} (n : Fin 3 → ℕ) (hf : ∀ e, f e = X ^ n e)
    (hn : ∑ e, n e = 2) (d : ℕ) :
    ((thetaGraph f).expand : ℕ → OpenSpace ℚ) d = if d = 3 then (thetaGraph f).term n else 0 := by
  have hV : Fintype.card (thetaGraph f).V = 2 := rfl
  have hE : ∑ e : (thetaGraph f).E, n e = 2 := hn
  rw [MarkedOpenDiagramTest.expand_monomial (thetaGraph f) n hf d, hV, hE]
  exact if_congr eq_comm rfl rfl

/-- **A leg summed over the three edges at a vertex is zero**: the theta graphs marked by
`x ^ 2, 1, 1`, by `x, x, 1` and by `x, 1, x` add up to zero. -/
theorem expand_add_expand_add_expand :
    (thetaGraph ![X ^ 2, 1, 1]).expand + (thetaGraph ![X, X, 1]).expand +
      (thetaGraph (![X, 1, X] : Fin 3 → PowerSeries ℚ)).expand = 0 := by
  refine Subtype.ext (funext fun d => ?_)
  rw [Submodule.coe_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
    expand_eq n₀ (fun e => by fin_cases e <;> simp) rfl,
    expand_eq n₁ (fun e => by fin_cases e <;> simp) rfl,
    expand_eq n₂ (fun e => by fin_cases e <;> simp) rfl]
  split_ifs
  · exact term_add_term_add_term _ _ _
  · simp

/-- The theta graph of the library's tests has the edges in the same cyclic order at both vertices.
It comes from this one by exchanging two half-edges at the vertex `1`. -/
theorem attachFun_theta : ∀ x : HalfEdge (Fin 2 ⊕ Σ e, Fin (n₁ e)) (Σ e, Fin (n₁ e)),
    attachFun (Sum.elim (fun x => Sum.inr (x.2, x.1)) (fun y => Sum.inl (y.2, y.1)) :
      (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) n₁
        (halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) x) =
      halfEdgeEquiv (Equiv.refl _) (Equiv.refl _)
        (ex (Sum.inl 1) (Sum.inl 1) 1 2 (attachFun glueTheta n₁) x) := by
  decide

/-- The planar theta graph is minus the theta graph with the same cyclic order at both vertices. -/
theorem term_theta (f g : Fin 3 → PowerSeries ℚ) :
    (MarkedOpenDiagramTest.theta f).term n₁ = -(thetaGraph g).term n₁ := by
  obtain ⟨a, b⟩ := cls_conj_swap (G := graph n₁) (hasLegs 0 (n := n₁) (by decide)).2 (Sum.inl 1)
    (show (1 : Fin 3) ≠ 2 by decide)
  have h := MarkedOpenDiagramTest.hasLegs_theta f
  rw [term_eq g n₁ (by decide), ← b]
  refine ((dif_pos h).trans (cls_eq h.2).symm).trans (cls_map a h.2 (Equiv.refl _) (Equiv.refl _) ?_)
  rw [conj_swap_pair, graph_pair]
  exact attachFun_theta

/-- **The theta graph is not zero**: marked by `x`, `x` and `1` it stands for an open diagram of
degree three that is not zero. -/
theorem expand_three_ne_zero :
    ((thetaGraph (![X, X, 1] : Fin 3 → PowerSeries ℚ)).expand : ℕ → OpenSpace ℚ) 3 ≠ 0 := by
  rw [expand_eq n₁ (fun e => by fin_cases e <;> simp) rfl, if_pos rfl]
  intro h
  exact MarkedOpenDiagramTest.term_theta_ne_zero 0 ((term_theta 0 _).trans (neg_eq_zero.2 h))

end ThetaGraphTest

end FurtherTheorems.LoopExpansion

end
