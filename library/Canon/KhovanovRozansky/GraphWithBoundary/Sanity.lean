import Canon.KhovanovRozansky.GraphWithBoundary
import Canon.Lemmas.HeegaardFloer.FiniteClosure
import Canon.Lemmas.MatrixFactorization.TensorUnit
import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the factorization of a marked graph with boundary

Examples of graphs with boundary: an arc between two boundary points, a wide edge whose four
thin edges end on the boundary, a thin edge with a mark in its interior, a wide edge with one
more mark on a thin edge, and loops without marks.  Data that are not graphs: an arc that stops
at a mark in the interior, a loop through a boundary point, a mark on no piece, and two boundary
points at one mark.  A graph has finitely many marks, and as many thin edges leave the disc as
enter it.

The graph lies in the disc.  A wide edge with a thin edge that returns to it is a graph with two
boundary points when the edge returns on the side on which it left.  When it returns on the other
side it is not, although it has a drawing in the plane: the edge separates the two boundary points.
The complete bipartite graph `K₃,₃`, which has no drawing in the plane, is not a graph, whatever the
sides at its wide edges.

The potential is the sum of the potentials of the wide edges and of the arcs, it is homogeneous
of degree `2 n + 2`, and the sign of a boundary point is `-1` exactly where a piece starts.  It
is `x₀ⁿ⁺¹ - x₁ⁿ⁺¹` for an arc from `1` to `0`, with or without a mark in the interior, and
`x₀ⁿ⁺¹ + x₁ⁿ⁺¹ - x₂ⁿ⁺¹ - x₃ⁿ⁺¹` for a wide edge.

The factorization of an arc between boundary points is `L^0_1`, that of a wide edge with its
thin edges is `C_t` and that of a loop without marks is `A⟨1⟩`, up to isomorphism; the parities
and degrees of their generators are computed, and `k` loops without marks give a factorization
of rank `n ^ k` in the parity of `k`.  With a mark in the interior of a thin edge the
factorization has infinite rank over the polynomial ring in the variables at the boundary
points.  The graphs without boundary points are the closed graphs, and for them the factorization
is the one of `KhovanovRozansky.ClosedGraph.factorization`.
-/

namespace KhovanovRozansky

namespace GraphWithBoundarySanity

open MatrixFactorization GraphWithBoundary CategoryTheory

variable {M B : Type} {bdry : B → M}

/-- A graph with boundary is determined by its pieces. -/
theorem ext_of_pieces (Γ Γ' : GraphWithBoundary bdry) (hw : Γ.wide = Γ'.wide)
    (ha : Γ.arcs = Γ'.arcs) (hl : Γ.loops = Γ'.loops) : Γ = Γ' := by
  obtain ⟨⟨w, a, l⟩, h⟩ := Γ
  obtain ⟨⟨w', a', l'⟩, h'⟩ := Γ'
  change w = w' at hw
  change a = a' at ha
  change l = l' at hl
  subst hw ha hl
  rfl

/-! ### Drawings in the disc -/

section planar

open PointedHeegaardDiagram.Examples

/-- Two of the numbers `0`, ..., `n + 1` are always on one cycle of their cyclic order. -/
theorem sameCycle_finRotate (n : ℕ) (b b' : Fin (n + 2)) : (finRotate (n + 2)).SameCycle b b' := by
  have h : ∀ b : Fin (n + 2), finRotate (n + 2) b ≠ b := fun b => by
    rw [finRotate_apply]
    exact fun h => one_ne_zero (add_eq_left.1 h)
  exact isCycle_finRotate.sameCycle (h b) (h b')

/-- An arc between two boundary points is drawn in the disc, with a face on each side. -/
theorem isPlanarInDisc_arc : IsPlanarInDisc (id : Fin 2 → Fin 2) [] [(0, 1)] := by
  refine ⟨finRotate 2, sameCycle_finRotate 0, ?_⟩
  rw [natCard_quot _ 1 (by decide +kernel), natCard_quot _ 1 (by decide +kernel), Nat.card_fin]
  decide +kernel

/-- An arc between two boundary points with a mark in its interior is drawn in the disc. -/
theorem isPlanarInDisc_twoArcs : IsPlanarInDisc (![0, 2] : Fin 2 → Fin 3) [] [(0, 1), (1, 2)] := by
  refine ⟨finRotate 2, sameCycle_finRotate 0, ?_⟩
  rw [natCard_quot _ 3 (by decide +kernel), natCard_quot _ 2 (by decide +kernel), Nat.card_fin]
  decide +kernel

/-- A wide edge whose thin edges end on the boundary is drawn in the disc.  The ends `x₁`, `x₄`,
`x₃`, `x₂` of the thin edges follow one another counterclockwise. -/
theorem isPlanarInDisc_wideEdge : IsPlanarInDisc (id : Fin 4 → Fin 4) [id] [] := by
  refine ⟨(finRotate 4)⁻¹, fun b b' => Equiv.Perm.sameCycle_inv.2 (sameCycle_finRotate 2 b b'), ?_⟩
  rw [natCard_quot _ 1 (by decide +kernel), natCard_quot _ 1 (by decide +kernel), Nat.card_fin]
  decide +kernel

/-- A wide edge whose thin edges end on the boundary, one of them with a mark in its interior, is
drawn in the disc. -/
theorem isPlanarInDisc_wideEdgeWithArc :
    IsPlanarInDisc (![4, 1, 2, 3] : Fin 4 → Fin 5) [![0, 1, 2, 3]] [(4, 0)] := by
  refine ⟨(finRotate 4)⁻¹, fun b b' => Equiv.Perm.sameCycle_inv.2 (sameCycle_finRotate 2 b b'), ?_⟩
  rw [natCard_quot _ 3 (by decide +kernel), natCard_quot _ 2 (by decide +kernel), Nat.card_fin]
  decide +kernel

/-- A wide edge is drawn in the disc with two of its thin edges ending on the boundary when its
left leaving edge, with the mark `0`, returns to it as its left entering edge. -/
theorem isPlanarInDisc_returnLeft :
    IsPlanarInDisc (![1, 2] : Fin 2 → Fin 3) [![0, 1, 2, 0]] [] := by
  refine ⟨finRotate 2, sameCycle_finRotate 0, ?_⟩
  rw [natCard_quot _ 3 (by decide +kernel), natCard_quot _ 2 (by decide +kernel), Nat.card_fin]
  decide +kernel

/-- A wide edge is not drawn in the disc with two of its thin edges ending on the boundary when
its left leaving edge, with the mark `0`, returns to it as its right entering edge: this edge
encloses one of the two others. -/
theorem not_isPlanarInDisc_returnRight :
    ¬ IsPlanarInDisc (![1, 2] : Fin 2 → Fin 3) [![0, 1, 0, 2]] [] := by
  rintro ⟨next, hnext, h⟩
  have h2 : ∀ f : Equiv.Perm (Fin 2), f 0 = 0 ∨ f = finRotate 2 := by decide
  obtain h0 | rfl := h2 next
  · exact zero_ne_one ((hnext 0 1).eq_of_left h0)
  · rw [natCard_quot _ 3 (by decide +kernel), natCard_quot _ 2 (by decide +kernel),
      Nat.card_fin] at h
    exact absurd h (by decide +kernel)

/-- Without boundary points, a graph in the disc is a graph in the plane. -/
theorem isPlanarInDisc_empty_iff (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    IsPlanarInDisc (Empty.elim : Empty → M) wide arcs ↔ IsPlanar wide arcs := by
  have h1 : ∀ next, AlongDiscFace (Empty.elim : Empty → M) next wide arcs = AlongFace wide arcs :=
    fun next => funext₂ fun a a' => propext (or_iff_left fun ⟨b, _⟩ => b.elim)
  have h2 : OnDiscPiece (Empty.elim : Empty → M) wide arcs = OnPiece wide arcs :=
    funext₂ fun m m' => propext (or_iff_left fun ⟨⟨b, _⟩, _⟩ => b.elim)
  unfold IsPlanarInDisc IsPlanar
  simp only [h1, h2, Nat.card_of_isEmpty]
  refine ⟨fun ⟨_, _, h⟩ => by omega, fun h => ⟨1, fun b => b.elim, by omega⟩⟩

/-- The graph without marks is drawn in the disc. -/
theorem isPlanarInDisc_nil : IsPlanarInDisc (id : Empty → Empty) [] [] := by
  refine ⟨1, fun b => b.elim, ?_⟩
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  rfl

/-- The wide edges of the complete bipartite graph `K₃,₃`: the edges of a perfect matching are
wide, and the six other edges are thin and carry one mark each.  The Boolean values exchange the
left and the right leaving edge, and the left and the right entering edge, of each wide edge. -/
def completeBipartite (p q : Fin 3 → Bool) : List (Fin 4 → Fin 6) :=
  [(![0, 1], ![2, 4], 0), (![2, 3], ![0, 5], 1), (![4, 5], ![1, 3], 2)].map
    fun t : (Fin 2 → Fin 6) × (Fin 2 → Fin 6) × Fin 3 =>
      ![t.1 (if p t.2.2 then 1 else 0), t.1 (if p t.2.2 then 0 else 1),
        t.2.1 (if q t.2.2 then 1 else 0), t.2.1 (if q t.2.2 then 0 else 1)]

/-- The side of a thin edge that follows the side `a` along a face of a graph without arcs, for an
observer who walks along the face with the face on the left. -/
def nextSide [DecidableEq M] (wide : List (Fin 4 → M)) (a : M × Bool) : M × Bool :=
  wide.foldl (fun c t =>
    if a = (t 3, true) then (t 0, true) else if a = (t 2, true) then (t 3, false)
    else if a = (t 0, false) then (t 1, true) else if a = (t 1, false) then (t 2, false) else c) a

/-- A side and the next one lie along one face. -/
theorem mk_nextSide [DecidableEq M] (wide : List (Fin 4 → M)) (a : M × Bool) :
    Quot.mk (AlongFace wide []) (nextSide wide a) = Quot.mk _ a := by
  have key : ∀ l : List (Fin 4 → M), (∀ t ∈ l, t ∈ wide) → ∀ c : M × Bool,
      Quot.mk (AlongFace wide []) c = Quot.mk _ a →
        Quot.mk (AlongFace wide []) (l.foldl (fun c t =>
          if a = (t 3, true) then (t 0, true) else if a = (t 2, true) then (t 3, false)
          else if a = (t 0, false) then (t 1, true)
          else if a = (t 1, false) then (t 2, false) else c) c) = Quot.mk _ a := by
    intro l
    induction l with
    | nil => exact fun _ c hc => hc
    | cons t l ih =>
      intro hl c hc
      have ht := hl t List.mem_cons_self
      refine ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ ?_
      beta_reduce
      split_ifs with h₁ h₂ h₃ h₄
      · exact (Quot.sound (show AlongFace wide [] a (t 0, true) from
          Or.inr ⟨t, ht, Or.inl ⟨h₁, rfl⟩⟩)).symm
      · exact Quot.sound (Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨rfl, h₂⟩))⟩)
      · exact (Quot.sound (show AlongFace wide [] a (t 1, true) from
          Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨h₃, rfl⟩))⟩)).symm
      · exact Quot.sound (Or.inr ⟨t, ht, Or.inr (Or.inl ⟨rfl, h₄⟩)⟩)
      · exact hc
  exact key wide (fun _ h => h) a rfl

/-- The first side, in the order of the marks, that is met in twelve steps along a face. -/
def firstSide (wide : List (Fin 4 → Fin 6)) (a : Fin 6 × Bool) : Fin 6 × Bool :=
  ((fun x : (Fin 6 × Bool) × (Fin 6 × Bool) => (nextSide wide x.1,
    if x.1.1 < x.2.1 ∨ x.1.1 = x.2.1 ∧ x.1.2 then x.1 else x.2))^[12] (a, a)).2

/-- The first side along a face lies along this face. -/
theorem mk_firstSide (wide : List (Fin 4 → Fin 6)) (a : Fin 6 × Bool) :
    Quot.mk (AlongFace wide []) (firstSide wide a) = Quot.mk _ a := by
  have key : ∀ k, ∀ x : (Fin 6 × Bool) × (Fin 6 × Bool),
      Quot.mk (AlongFace wide []) x.1 = Quot.mk _ a →
      Quot.mk (AlongFace wide []) x.2 = Quot.mk _ a →
      Quot.mk (AlongFace wide []) (((fun x : (Fin 6 × Bool) × (Fin 6 × Bool) => (nextSide wide x.1,
        if x.1.1 < x.2.1 ∨ x.1.1 = x.2.1 ∧ x.1.2 then x.1 else x.2))^[k] x).2) = Quot.mk _ a := by
    intro k
    induction k with
    | zero => exact fun x _ h => h
    | succ k ih =>
      intro x h₁ h₂
      rw [Function.iterate_succ_apply]
      refine ih _ ((mk_nextSide wide x.1).trans h₁) ?_
      dsimp only
      split_ifs
      · exact h₁
      · exact h₂
  exact key 12 (a, a) rfl rfl

/-- The classes of a relation are at most as many as the values of a function that sends each
element to one of its class. -/
theorem natCard_quot_le {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) (f : α → α)
    (hf : ∀ a, Quot.mk r (f a) = Quot.mk r a) :
    Nat.card (Quot r) ≤ (Finset.univ.image f).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_surjective (fun a => Quot.mk r a.1) ?_
  rintro ⟨a⟩
  exact ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, hf a⟩

/-- Whatever the sides at the wide edges of `K₃,₃`, the sides of its thin edges lie along at most
four faces. -/
theorem card_image_firstSide_le : ∀ p q : Fin 3 → Bool,
    (Finset.univ.image (firstSide (completeBipartite p q))).card ≤ 4 := by decide +kernel

/-- The graph `K₃,₃` is not drawn in the disc, whatever the sides at its wide edges: with three wide
edges and one connected piece it would have five faces. -/
theorem not_isPlanarInDisc_completeBipartite (p q : Fin 3 → Bool) :
    ¬ IsPlanarInDisc (Empty.elim : Empty → Fin 6) (completeBipartite p q) [] := by
  rw [isPlanarInDisc_empty_iff]
  intro h
  have h1 := (natCard_quot_le _ _ (mk_firstSide (completeBipartite p q))).trans
    (card_image_firstSide_le p q)
  have h2 : 0 < Nat.card (Quot (OnPiece (completeBipartite p q) [])) := by
    have : Nonempty (Quot (OnPiece (completeBipartite p q) [])) := ⟨Quot.mk _ 0⟩
    exact Nat.card_pos
  have h3 : (completeBipartite p q).length = 3 := List.length_map _
  unfold IsPlanar at h
  omega

end planar

/-- The arc from the boundary point `1` to the boundary point `0`. -/
def arc : GraphWithBoundary (id : Fin 2 → Fin 2) :=
  mk [] [(0, 1)] 0 Function.injective_id (by simp [headMarks]) (by simp [tailMarks])
    (fun m hm => absurd ⟨m, rfl⟩ hm) (by decide) isPlanarInDisc_arc

/-- A wide edge with its four thin edges, which end on the boundary: the edges at `0` and `1`
leave the wide edge and those at `2` and `3` enter it. -/
def wideEdge : GraphWithBoundary (id : Fin 4 → Fin 4) :=
  mk [id] [] 0 Function.injective_id (by decide) (by decide)
    (fun m hm => absurd ⟨m, rfl⟩ hm) (by decide) isPlanarInDisc_wideEdge

/-- The graph made of `k` loops without marks. -/
def unmarkedLoops (k : ℕ) : GraphWithBoundary (id : Empty → Empty) :=
  mk [] [] k Function.injective_id List.nodup_nil List.nodup_nil (fun m => m.elim)
    (fun b => b.elim) isPlanarInDisc_nil

/-- A thin edge from the boundary point `2` to the boundary point `0` with one more mark `1` on
it: the arcs from `2` to `1` and from `1` to `0`. -/
def twoArcs : GraphWithBoundary (![0, 2] : Fin 2 → Fin 3) :=
  mk [] [(0, 1), (1, 2)] 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    isPlanarInDisc_twoArcs

/-- A wide edge with the marks `0`, `1`, `2`, `3` around it, and one more mark `4` on the thin
edge that leaves it at `0`: the boundary points are `4`, `1`, `2`, `3`. -/
def wideEdgeWithArc : GraphWithBoundary (![4, 1, 2, 3] : Fin 4 → Fin 5) :=
  mk [![0, 1, 2, 3]] [(4, 0)] 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    isPlanarInDisc_wideEdgeWithArc

/-! ### The graphs -/

/-- There is an arc between two boundary points. -/
theorem exists_arc :
    ∃ Γ : GraphWithBoundary (id : Fin 2 → Fin 2), Γ.wide = [] ∧ Γ.arcs = [(0, 1)] ∧ Γ.loops = 0 :=
  ⟨arc, rfl, rfl, rfl⟩

/-- There is a wide edge whose four thin edges end on the boundary. -/
theorem exists_wideEdge :
    ∃ Γ : GraphWithBoundary (id : Fin 4 → Fin 4), Γ.wide = [id] ∧ Γ.arcs = [] ∧ Γ.loops = 0 :=
  ⟨wideEdge, rfl, rfl, rfl⟩

/-- There is a thin edge between two boundary points with a mark in its interior. -/
theorem exists_twoArcs :
    ∃ Γ : GraphWithBoundary (![0, 2] : Fin 2 → Fin 3),
      Γ.wide = [] ∧ Γ.arcs = [(0, 1), (1, 2)] ∧ Γ.loops = 0 :=
  ⟨twoArcs, rfl, rfl, rfl⟩

/-- There is a wide edge with one more mark on a thin edge that leaves it. -/
theorem exists_wideEdgeWithArc :
    ∃ Γ : GraphWithBoundary (![4, 1, 2, 3] : Fin 4 → Fin 5),
      Γ.wide = [![0, 1, 2, 3]] ∧ Γ.arcs = [(4, 0)] ∧ Γ.loops = 0 :=
  ⟨wideEdgeWithArc, rfl, rfl, rfl⟩

/-- A wide edge with a thin edge that leaves it on the left and returns to it on the left is a graph
with two boundary points.  When the thin edge returns on the right it is not: although at every mark
in the interior one piece ends and one starts, and at every boundary point a piece ends or a piece
starts, the graph cannot be drawn in the disc. -/
theorem exists_returnLeft_and_not_exists_returnRight :
    (∃ Γ : GraphWithBoundary (![1, 2] : Fin 2 → Fin 3), Γ.wide = [![0, 1, 2, 0]] ∧ Γ.arcs = []) ∧
      ¬ ∃ Γ : GraphWithBoundary (![1, 2] : Fin 2 → Fin 3),
        Γ.wide = [![0, 1, 0, 2]] ∧ Γ.arcs = [] := by
  refine ⟨⟨mk [![0, 1, 2, 0]] [] 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    isPlanarInDisc_returnLeft, rfl, rfl⟩, ?_⟩
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.isPlanarInDisc
  rw [hw, ha] at h
  exact not_isPlanarInDisc_returnRight h

/-- The complete bipartite graph `K₃,₃`, with the edges of a perfect matching wide, is not a graph
without boundary points, whatever the sides at its wide edges. -/
theorem not_exists_completeBipartite (p q : Fin 3 → Bool) :
    ¬ ∃ Γ : GraphWithBoundary (Empty.elim : Empty → Fin 6),
      Γ.wide = completeBipartite p q ∧ Γ.arcs = [] := by
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.isPlanarInDisc
  rw [hw, ha] at h
  exact not_isPlanarInDisc_completeBipartite p q h

/-- A graph without marks is a number of loops. -/
theorem eq_unmarkedLoops (Γ : GraphWithBoundary (id : Empty → Empty)) :
    Γ = unmarkedLoops Γ.loops :=
  ext_of_pieces _ _ (List.eq_nil_iff_forall_not_mem.2 fun t _ => (t 0).elim)
    (List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim) rfl

/-- An arc cannot stop at a mark which is not a boundary point: when an arc runs from the
boundary point `false` to the mark `true` and no piece starts there, the data are not a graph. -/
theorem not_exists_dangling_arc :
    ¬ ∃ Γ : GraphWithBoundary (fun _ : Unit => false), Γ.wide = [] ∧ Γ.arcs = [(true, false)] := by
  rintro ⟨Γ, hw, ha⟩
  have h := (Γ.mem_of_notMem_range (m := true) (by simp)).2
  rw [hw, ha] at h
  simp [tailMarks] at h

/-- A boundary point is an end of one thin edge: a loop through a boundary point is not a
graph with boundary. -/
theorem not_exists_loop_through_boundary :
    ¬ ∃ Γ : GraphWithBoundary (id : Unit → Unit), Γ.wide = [] ∧ Γ.arcs = [((), ())] := by
  rintro ⟨Γ, hw, ha⟩
  have h := Γ.xor_mem ()
  rw [hw, ha] at h
  simp [headMarks, tailMarks, Xor] at h

/-- Every mark lies on the graph: a circle through the mark `true` with a second mark `false`
on no piece is not a graph. -/
theorem not_exists_unused_mark :
    ¬ ∃ Γ : GraphWithBoundary (Empty.elim : Empty → Bool),
      Γ.wide = [] ∧ Γ.arcs = [(true, true)] := by
  rintro ⟨Γ, hw, ha⟩
  have h := (Γ.mem_of_notMem_range (m := false) (by simp)).1
  rw [hw, ha] at h
  simp [headMarks] at h

/-- Two boundary points are never the same mark. -/
theorem isEmpty_of_not_injective (h : ¬ Function.Injective bdry) :
    IsEmpty (GraphWithBoundary bdry) :=
  ⟨fun Γ => h Γ.injective⟩

/-- Every mark is an end or a start of a piece. -/
theorem mem_headMarks_or_mem_tailMarks (Γ : GraphWithBoundary bdry) (m : M) :
    m ∈ headMarks Γ.wide Γ.arcs ∨ m ∈ tailMarks Γ.wide Γ.arcs := by
  by_cases hm : m ∈ Set.range bdry
  · obtain ⟨b, rfl⟩ := hm
    exact (Γ.xor_mem b).imp And.left And.left
  · exact Or.inl (Γ.mem_of_notMem_range hm).1

/-- A graph with boundary has finitely many marks. -/
theorem finite_marks (Γ : GraphWithBoundary bdry) : Finite M := by
  refine Set.finite_univ_iff.1
    ((List.finite_toSet (headMarks Γ.wide Γ.arcs ++ tailMarks Γ.wide Γ.arcs)).subset fun m _ => ?_)
  exact List.mem_append.2 (mem_headMarks_or_mem_tailMarks Γ m)

/-! ### The potential -/

/-- The sign of a boundary point is `-1` exactly when a piece starts there, that is, when the
edge at the boundary point is oriented into the disc. -/
theorem boundarySign_eq_neg_one_iff (Γ : GraphWithBoundary bdry) (b : B) :
    Γ.boundarySign b = -1 ↔ bdry b ∈ tailMarks Γ.wide Γ.arcs := by
  unfold boundarySign
  split_ifs with h
  · exact ⟨fun e => absurd e (by decide),
      fun h' => ((Γ.xor_mem b).elim (fun x => x.2 h') fun x => x.2 h).elim⟩
  · exact ⟨fun _ => (Γ.xor_mem b).elim (fun x => absurd x.1 h) fun x => x.1, fun _ => rfl⟩

/-- The potential is the sum of the potentials `w_t` of the wide edges and of the potentials
`xᵢⁿ⁺¹ - xⱼⁿ⁺¹` of the arcs: it is a polynomial in the variables at the boundary points. -/
theorem rename_potential [Fintype B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    MvPolynomial.rename bdry (Γ.potential n)
      = (Γ.wide.map fun t => crossingPotential n (t 0) (t 1) (t 2) (t 3)).sum
        + (Γ.arcs.map fun a => (MvPolynomial.X a.1 : MvPolynomial M ℚ) ^ (n + 1)
            - MvPolynomial.X a.2 ^ (n + 1)).sum := by
  rw [ClosedGraph.sum_potential, Γ.sum_headMarks_sub_sum_tailMarks]

/-- As many thin edges leave the disc as enter it: the signs of the boundary points add up to
zero. -/
theorem sum_boundarySign [Fintype B] (Γ : GraphWithBoundary bdry) :
    ∑ b, Γ.boundarySign b = 0 := by
  have h := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) (rename_potential Γ 0)
  rw [MvPolynomial.eval_rename, potential, map_sum, map_add, map_list_sum, map_list_sum,
    List.map_map, List.map_map] at h
  have h₁ : (Γ.wide.map ((MvPolynomial.eval fun _ => (1 : ℚ)) ∘
      fun t => crossingPotential 0 (t 0) (t 1) (t 2) (t 3))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      simp [crossingPotential]
  have h₂ : (Γ.arcs.map ((MvPolynomial.eval fun _ => (1 : ℚ)) ∘ fun a =>
      (MvPolynomial.X a.1 : MvPolynomial M ℚ) ^ (0 + 1) - MvPolynomial.X a.2 ^ (0 + 1))).sum
        = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      simp
  rw [h₁, h₂, add_zero] at h
  have h₃ : ((∑ b, Γ.boundarySign b : ℤ) : ℚ) = 0 := by
    rw [← h, Int.cast_sum]
    exact Finset.sum_congr rfl fun b _ => by simp
  exact_mod_cast h₃

/-- The potential is homogeneous of degree `2 n + 2`. -/
theorem hasDegree_potential [Fintype B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    HasDegree (Γ.potential n) (2 * n + 2) := by
  refine HasDegree.sum _ _ _ fun b _ => ?_
  rw [zsmul_eq_mul]
  exact ((HasDegree.intCast _).mul ((HasDegree.X b).pow (n + 1))).congr (by push_cast; ring)

/-- The potential of a graph without boundary points is zero. -/
theorem potential_of_isEmpty [Fintype B] [IsEmpty B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    Γ.potential n = 0 :=
  Finset.sum_of_isEmpty _

/-- The potential of an arc from the boundary point `1` to the boundary point `0` is
`x₀ⁿ⁺¹ - x₁ⁿ⁺¹`. -/
theorem potential_arc (n : ℕ) (Γ : GraphWithBoundary (id : Fin 2 → Fin 2)) (hw : Γ.wide = [])
    (ha : Γ.arcs = [(0, 1)]) :
    Γ.potential n = MvPolynomial.X 0 ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1) := by
  simp [potential, boundarySign, hw, ha, headMarks, Fin.sum_univ_two, sub_eq_add_neg]

/-- The potential of a wide edge whose thin edges end on the boundary, those at `0` and `1`
leaving it and those at `2` and `3` entering it, is `x₀ⁿ⁺¹ + x₁ⁿ⁺¹ - x₂ⁿ⁺¹ - x₃ⁿ⁺¹`. -/
theorem potential_wideEdge (n : ℕ) (Γ : GraphWithBoundary (id : Fin 4 → Fin 4))
    (hw : Γ.wide = [id]) (ha : Γ.arcs = []) :
    Γ.potential n = MvPolynomial.X 0 ^ (n + 1) + MvPolynomial.X 1 ^ (n + 1)
      - MvPolynomial.X 2 ^ (n + 1) - MvPolynomial.X 3 ^ (n + 1) := by
  simp [potential, boundarySign, hw, ha, headMarks, Fin.sum_univ_four, sub_eq_add_neg]

/-- The variable at a mark in the interior of a thin edge cancels: the potential of a thin edge
from the boundary point `1` to the boundary point `0` with one mark in its interior is
`x₀ⁿ⁺¹ - x₁ⁿ⁺¹`. -/
theorem potential_twoArcs (n : ℕ) (Γ : GraphWithBoundary (![0, 2] : Fin 2 → Fin 3))
    (hw : Γ.wide = []) (ha : Γ.arcs = [(0, 1), (1, 2)]) :
    Γ.potential n = MvPolynomial.X 0 ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1) := by
  simp [potential, boundarySign, hw, ha, headMarks, Fin.sum_univ_two, sub_eq_add_neg]

/-- The variable at a mark between a wide edge and the boundary cancels: for a wide edge with
one more mark on the thin edge that leaves it at `x₀`, the potential is that of the wide edge,
in the variables at the four boundary points. -/
theorem potential_wideEdgeWithArc (n : ℕ) (Γ : GraphWithBoundary (![4, 1, 2, 3] : Fin 4 → Fin 5))
    (hw : Γ.wide = [![0, 1, 2, 3]]) (ha : Γ.arcs = [(4, 0)]) :
    Γ.potential n = MvPolynomial.X 0 ^ (n + 1) + MvPolynomial.X 1 ^ (n + 1)
      - MvPolynomial.X 2 ^ (n + 1) - MvPolynomial.X 3 ^ (n + 1) := by
  simp [potential, boundarySign, hw, ha, headMarks, Fin.sum_univ_four, sub_eq_add_neg]

/-! ### Closed graphs -/

/-- A closed graph as a graph with boundary that has no boundary points. -/
def ofClosed (Γ : ClosedGraph M) : GraphWithBoundary (Empty.elim : Empty → M) :=
  mk Γ.wide Γ.arcs Γ.loops (Function.injective_of_subsingleton _) Γ.nodup_headMarks
    Γ.nodup_tailMarks (fun m _ => ⟨Γ.mem_headMarks m, Γ.mem_tailMarks m⟩) (fun b => b.elim)
    ((isPlanarInDisc_empty_iff _ _).2 Γ.isPlanar)

/-- A closed graph is determined by the graph with boundary that it gives. -/
theorem injective_ofClosed : Function.Injective (ofClosed (M := M)) := fun Γ Γ' h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- The graphs with boundary that have no boundary points are the closed graphs. -/
theorem surjective_ofClosed : Function.Surjective (ofClosed (M := M)) := fun Γ => by
  refine ⟨ClosedGraph.mk Γ.wide Γ.arcs Γ.loops Γ.nodup_headMarks
    (fun m => (Γ.mem_of_notMem_range (m := m) fun ⟨b, _⟩ => b.elim).1) Γ.nodup_tailMarks
    (fun m => (Γ.mem_of_notMem_range (m := m) fun ⟨b, _⟩ => b.elim).2)
    ((isPlanarInDisc_empty_iff _ _).1 Γ.isPlanarInDisc), ?_⟩
  exact ext_of_pieces _ _ rfl rfl rfl

/-- For a closed graph the factorization is the 2-periodic complex `C(Γ)` of the closed graph. -/
theorem factorization_ofClosed (Γ : ClosedGraph M) (n : ℕ) :
    (ofClosed Γ).factorization n
      = (Γ.factorization n).ofEq (potential_of_isEmpty (ofClosed Γ) n).symm :=
  rfl

/-! ### Graphs with one piece -/

/-- Every variable is in the image of the identity. -/
theorem isEmpty_compl_range_id (ι : Type) : IsEmpty {i : ι // i ∉ Set.range (id : ι → ι)} :=
  ⟨fun i => i.2 ⟨i.1, rfl⟩⟩

/-- Restricting a factorization along the identity of the variables changes nothing. -/
noncomputable def restrictIdIso {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (N : GradedFactorization ι n (MvPolynomial.rename id w)) :
    N.restrict id Function.injective_id ≅ N.ofEq (MvPolynomial.rename_id_apply w) :=
  haveI := isEmpty_compl_range_id ι
  GradedFactorization.isoOfBasisEquiv (M := N.restrict id Function.injective_id)
    (N := N.ofEq (MvPolynomial.rename_id_apply w))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun p x =>
        congrArg (fun q : MvPolynomial ι ℚ => q • (show N.carrier from x))
          (MvPolynomial.rename_id_apply p) }
    (Equiv.prodUnique _ _)
    (fun x => by
      obtain ⟨g, m⟩ := x
      obtain rfl : m = 0 := Subsingleton.elim _ _
      show restrictBasis Function.injective_id N.basis (g, 0) = N.basis g
      rw [restrictBasis_apply]
      simp
      rfl)
    (fun _ => rfl)
    (fun x => by
      obtain ⟨g, m⟩ := x
      obtain rfl : m = 0 := Subsingleton.elim _ _
      exact (add_zero _).symm)
    (fun _ => rfl)

/-- The tensor product of a single factorization, restricted along the identity of the
variables, is that factorization. -/
theorem nonempty_iso_restrict_tensorList_singleton {ι : Type} {n : ℕ} {w w₁ : MvPolynomial ι ℚ}
    (P : GradedFactorization ι n w₁)
    (h₁ : ([(⟨w₁, P⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)].map Sigma.fst).sum
      = MvPolynomial.rename id w) (h : w₁ = w) :
    Nonempty (((tensorList n [⟨w₁, P⟩]).ofEq h₁).restrict id Function.injective_id ≅ P.ofEq h) :=
  ⟨(restrictIdIso _).trans
    (GradedFactorization.tensorRightUnitor P ((add_zero w₁).trans h) h)⟩

/-- The factorization of an arc from the boundary point `1` to the boundary point `0` is the
factorization `L^0_1`. -/
theorem nonempty_iso_arc (n : ℕ) (Γ : GraphWithBoundary (id : Fin 2 → Fin 2)) (hw : Γ.wide = [])
    (ha : Γ.arcs = [(0, 1)]) (hl : Γ.loops = 0)
    (h : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1)
      = Γ.potential n) :
    Nonempty (Γ.factorization n ≅ (arcFactorizationB n 0 1).ofEq h) := by
  obtain rfl : Γ = arc := ext_of_pieces _ _ hw ha hl
  exact nonempty_iso_restrict_tensorList_singleton (arcFactorizationB n 0 1) (arc.sum_pieces n) h

/-- The factorization of a wide edge whose thin edges end on the boundary is the factorization
`C_t` of the wide edge. -/
theorem nonempty_iso_wideEdge (n : ℕ) (Γ : GraphWithBoundary (id : Fin 4 → Fin 4))
    (hw : Γ.wide = [id]) (ha : Γ.arcs = []) (hl : Γ.loops = 0)
    (h : crossingPotential n (0 : Fin 4) 1 2 3 = Γ.potential n) :
    Nonempty (Γ.factorization n ≅ (resolutionOne n (0 : Fin 4) 1 2 3).ofEq h) := by
  obtain rfl : Γ = wideEdge := ext_of_pieces _ _ hw ha hl
  exact nonempty_iso_restrict_tensorList_singleton (resolutionOne n (0 : Fin 4) 1 2 3)
    (wideEdge.sum_pieces n) h

/-- The factorization of a loop without marks is the factorization `A⟨1⟩`. -/
theorem nonempty_iso_of_loops_eq_one (n : ℕ) (Γ : GraphWithBoundary (id : Empty → Empty))
    (hl : Γ.loops = 1) (h : 0 = Γ.potential n) :
    Nonempty (Γ.factorization n ≅ (circleFactorizationB n).ofEq h) := by
  obtain rfl : Γ = unmarkedLoops 1 := by rw [eq_unmarkedLoops Γ, hl]
  exact nonempty_iso_restrict_tensorList_singleton (circleFactorizationB n)
    ((unmarkedLoops 1).sum_pieces n) h

/-- The factorization of an arc between two boundary points has one even generator, of degree
`0`, and one odd generator, of degree `1 - n`. -/
theorem range_parity_deg_arc (n : ℕ) (Γ : GraphWithBoundary (id : Fin 2 → Fin 2))
    (hw : Γ.wide = []) (ha : Γ.arcs = [(0, 1)]) (hl : Γ.loops = 0) :
    Set.range (fun g => ((Γ.factorization n).parity g, (Γ.factorization n).deg g))
      = {(0, 0), (1, 1 - (n : ℤ))} := by
  have := isEmpty_compl_range_id (Fin 2)
  obtain rfl : Γ = arc := ext_of_pieces _ _ hw ha hl
  ext ⟨p, d⟩
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨g, u⟩, m⟩, hp, hd⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    change Fin 2 at g
    change (if g = 0 then (0 : ZMod 2) else 1) + 0 = p at hp
    change (if g = 0 then (0 : ℤ) else n + 1 - 2 * n) + 0
      + 2 * ((Finsupp.degree
        (0 : {i : Fin 2 // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ) : ℕ) : ℤ) = d at hd
    subst hp hd
    fin_cases g
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp; ring⟩
  · have key : ∀ g : Fin 2, ∃ x : (arc.factorization n).Gen,
        (arc.factorization n).parity x = (if g = 0 then (0 : ZMod 2) else 1) ∧
        (arc.factorization n).deg x = if g = 0 then (0 : ℤ) else n + 1 - 2 * n :=
      fun g => ⟨((g, ()), 0), add_zero _, (add_zero _).trans (add_zero _)⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨x, h₁, h₂⟩ := key 0
      exact ⟨x, h₁, h₂.trans (by simp)⟩
    · obtain ⟨x, h₁, h₂⟩ := key 1
      exact ⟨x, h₁.trans (by simp), h₂.trans (by simp; ring)⟩

/-- The factorization of a wide edge whose thin edges end on the boundary has rank two in each
parity: its even generators have the degrees `-1` and `3 - 2 n`, and its odd generators the
degrees `-n` and `2 - n`. -/
theorem range_parity_deg_wideEdge (n : ℕ) (Γ : GraphWithBoundary (id : Fin 4 → Fin 4))
    (hw : Γ.wide = [id]) (ha : Γ.arcs = []) (hl : Γ.loops = 0) :
    Set.range (fun g => ((Γ.factorization n).parity g, (Γ.factorization n).deg g))
      = {(0, -1), (0, 3 - 2 * (n : ℤ)), (1, -(n : ℤ)), (1, 2 - (n : ℤ))} := by
  have := isEmpty_compl_range_id (Fin 4)
  obtain rfl : Γ = wideEdge := ext_of_pieces _ _ hw ha hl
  ext ⟨p, d⟩
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨g, u⟩, m⟩, hp, hd⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    change Fin 2 ⊕ Fin 2 at g
    change Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 0 = p at hp
    change Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + -1 + 0
      + 2 * ((Finsupp.degree
        (0 : {i : Fin 4 // i ∉ Set.range (id : Fin 4 → Fin 4)} →₀ ℕ) : ℕ) : ℤ) = d at hd
    subst hp hd
    rcases g with g | g <;> fin_cases g
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr (Or.inl ⟨by simp, by simp; ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp; ring⟩))
  · have key : ∀ g : Fin 2 ⊕ Fin 2, ∃ x : (wideEdge.factorization n).Gen,
        (wideEdge.factorization n).parity x = Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g ∧
        (wideEdge.factorization n).deg x
          = Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + -1 :=
      fun g => ⟨((g, ()), 0), add_zero _, (add_zero _).trans (add_zero _)⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨x, h₁, h₂⟩ := key (Sum.inl 0)
      exact ⟨x, h₁, h₂.trans (by simp)⟩
    · obtain ⟨x, h₁, h₂⟩ := key (Sum.inl 1)
      exact ⟨x, h₁, h₂.trans (by simp; ring)⟩
    · obtain ⟨x, h₁, h₂⟩ := key (Sum.inr 0)
      exact ⟨x, h₁, h₂.trans (by simp; ring)⟩
    · obtain ⟨x, h₁, h₂⟩ := key (Sum.inr 1)
      exact ⟨x, h₁, h₂.trans (by simp; ring)⟩

/-! ### Loops without marks -/

/-- The tensor product of `k` copies of the factorization of a circle has rank `n ^ k`. -/
theorem natCard_gen_tensorList_replicate (ι : Type) (n k : ℕ) :
    Nat.card (tensorList n (List.replicate k
      (⟨0, loopFactor ι n⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))).Gen
      = n ^ k := by
  induction k with
  | zero => exact Nat.card_unique (α := Unit)
  | succ k ih =>
    show Nat.card (Fin n × (tensorList n (List.replicate k
      (⟨0, loopFactor ι n⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))).Gen) = _
    rw [Nat.card_prod, ih, Nat.card_fin, pow_succ']

/-- The tensor product of `k` copies of the factorization of a circle lies in the parity of
`k`. -/
theorem parity_tensorList_replicate (ι : Type) (n k : ℕ)
    (g : (tensorList n (List.replicate k
      (⟨0, loopFactor ι n⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))).Gen) :
    (tensorList n (List.replicate k
      (⟨0, loopFactor ι n⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))).parity g
      = k := by
  induction k with
  | zero => exact Nat.cast_zero.symm
  | succ k ih =>
    obtain ⟨i, g⟩ := g
    show (1 : ZMod 2) + _ = _
    rw [ih g, Nat.cast_succ, add_comm]

/-- The factorization of `k` loops without marks has rank `n ^ k` over the rational numbers. -/
theorem natCard_gen_of_loops (n k : ℕ) (Γ : GraphWithBoundary (id : Empty → Empty))
    (hl : Γ.loops = k) : Nat.card (Γ.factorization n).Gen = n ^ k := by
  have := isEmpty_compl_range_id Empty
  obtain rfl : Γ = unmarkedLoops k := by rw [eq_unmarkedLoops Γ, hl]
  show Nat.card ((tensorList n (List.replicate k
    (⟨0, loopFactor Empty n⟩ :
      Σ w : MvPolynomial Empty ℚ, GradedFactorization Empty n w))).Gen
        × ({i : Empty // i ∉ Set.range (id : Empty → Empty)} →₀ ℕ)) = _
  rw [Nat.card_prod, natCard_gen_tensorList_replicate, Nat.card_unique, mul_one]

/-- Every mark lies on the graph: whatever the set of marks is declared to be, a graph without
wide edges and arcs has no marks at all, and its factorization is that of its loops, of rank
`n ^ k` over the rational numbers for `k` loops. -/
theorem isEmpty_marks_and_natCard_gen_of_loops (M : Type) (n : ℕ)
    (Γ : GraphWithBoundary (Empty.elim : Empty → M)) (hw : Γ.wide = []) (ha : Γ.arcs = []) :
    IsEmpty M ∧ Nat.card (Γ.factorization n).Gen = n ^ Γ.loops := by
  have hM : IsEmpty M := ⟨fun m => by
    have h := (Γ.mem_of_notMem_range (m := m) (by simp)).1
    rw [hw, ha] at h
    simp [headMarks] at h⟩
  refine ⟨hM, ?_⟩
  obtain ⟨⟨w, a, l⟩, hΓ⟩ := Γ
  obtain rfl : w = [] := hw
  obtain rfl : a = [] := ha
  have : IsEmpty {i : M // i ∉ Set.range (Empty.elim : Empty → M)} := ⟨fun i => hM.elim i.1⟩
  show Nat.card ((tensorList n (List.replicate l
    (⟨0, loopFactor M n⟩ : Σ w : MvPolynomial M ℚ, GradedFactorization M n w))).Gen
      × ({i : M // i ∉ Set.range (Empty.elim : Empty → M)} →₀ ℕ)) = n ^ l
  rw [Nat.card_prod, natCard_gen_tensorList_replicate, Nat.card_unique, mul_one]

/-- The factorization of `k` loops without marks lies in the parity of `k`: the factorization
`A⟨1⟩` of one loop is odd. -/
theorem parity_of_loops (n k : ℕ) (Γ : GraphWithBoundary (id : Empty → Empty))
    (hl : Γ.loops = k) (g : (Γ.factorization n).Gen) : (Γ.factorization n).parity g = k := by
  obtain rfl : Γ = unmarkedLoops k := by rw [eq_unmarkedLoops Γ, hl]
  exact parity_tensorList_replicate Empty n k g.1

/-- The generators of the factorization of one loop without marks have the degrees `1 - n`,
`3 - n`, ..., `n - 1` of the basis `1`, `x`, ..., `xⁿ⁻¹` of the ring `A`. -/
theorem range_deg_of_loops_eq_one (n : ℕ) (Γ : GraphWithBoundary (id : Empty → Empty))
    (hl : Γ.loops = 1) :
    Set.range (Γ.factorization n).deg = Set.range fun i : Fin n => 2 * (i : ℤ) + 1 - n := by
  have := isEmpty_compl_range_id Empty
  obtain rfl : Γ = unmarkedLoops 1 := by rw [eq_unmarkedLoops Γ, hl]
  ext d
  constructor
  · rintro ⟨⟨⟨i, u⟩, m⟩, rfl⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    exact ⟨(show Fin n from i), (add_zero _).symm.trans (add_zero _).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨((i, ()), 0), (add_zero _).trans (add_zero _)⟩

/-! ### Marks in the interior -/

/-- The variable at a mark in the interior of a thin edge is not a variable of the ring over
which the factorization is taken: over the polynomial ring in the variables at the two ends the
factorization of the edge has infinite rank. -/
theorem infinite_gen_twoArcs (n : ℕ) (Γ : GraphWithBoundary (![0, 2] : Fin 2 → Fin 3))
    (hw : Γ.wide = []) (ha : Γ.arcs = [(0, 1), (1, 2)]) (hl : Γ.loops = 0) :
    Infinite (Γ.factorization n).Gen := by
  obtain rfl : Γ = twoArcs := ext_of_pieces _ _ hw ha hl
  have h1 : (1 : Fin 3) ∉ Set.range (![0, 2] : Fin 2 → Fin 3) := by decide
  let f : ℕ → (twoArcs.factorization n).Gen := fun k =>
    (((0 : Fin 2), ((0 : Fin 2), ())), Finsupp.single ⟨1, h1⟩ k)
  refine Infinite.of_injective f fun k l h => ?_
  have h' := congrArg (fun x : (twoArcs.factorization n).Gen => x.2 ⟨1, h1⟩) h
  simpa [f] using h'

/-! ### The factorizations of the example graphs -/

/-- For the arc from the boundary point `1` to the boundary point `0` the differential of `C(Γ)`
squares to `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`. -/
theorem d_d_factorization_arc (n : ℕ) (m : (arc.factorization n).carrier) :
    (arc.factorization n).d ((arc.factorization n).d m)
      = ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1)) • m :=
  ((arc.factorization n).d_sq m).trans (congrArg (· • m) (potential_arc n arc rfl rfl))

/-- For the wide edge whose thin edges end on the boundary the differential of `C(Γ)` squares
to `x₀ⁿ⁺¹ + x₁ⁿ⁺¹ - x₂ⁿ⁺¹ - x₃ⁿ⁺¹`. -/
theorem d_d_factorization_wideEdge (n : ℕ) (m : (wideEdge.factorization n).carrier) :
    (wideEdge.factorization n).d ((wideEdge.factorization n).d m)
      = ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) ^ (n + 1) + MvPolynomial.X 1 ^ (n + 1)
        - MvPolynomial.X 2 ^ (n + 1) - MvPolynomial.X 3 ^ (n + 1)) • m :=
  ((wideEdge.factorization n).d_sq m).trans
    (congrArg (· • m) (potential_wideEdge n wideEdge rfl rfl))

/-- For the thin edge from the boundary point `1` to the boundary point `0` with a mark in its
interior the differential of `C(Γ)` squares to `x₀ⁿ⁺¹ - x₁ⁿ⁺¹`: the variable at the mark in
the interior cancels. -/
theorem d_d_factorization_twoArcs (n : ℕ) (m : (twoArcs.factorization n).carrier) :
    (twoArcs.factorization n).d ((twoArcs.factorization n).d m)
      = ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1)) • m :=
  ((twoArcs.factorization n).d_sq m).trans
    (congrArg (· • m) (potential_twoArcs n twoArcs rfl rfl))

/-- For the wide edge with one more mark on a thin edge the differential of `C(Γ)` squares to
the potential of the wide edge in the variables at the four boundary points. -/
theorem d_d_factorization_wideEdgeWithArc (n : ℕ)
    (m : (wideEdgeWithArc.factorization n).carrier) :
    (wideEdgeWithArc.factorization n).d ((wideEdgeWithArc.factorization n).d m)
      = ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) ^ (n + 1) + MvPolynomial.X 1 ^ (n + 1)
        - MvPolynomial.X 2 ^ (n + 1) - MvPolynomial.X 3 ^ (n + 1)) • m :=
  ((wideEdgeWithArc.factorization n).d_sq m).trans
    (congrArg (· • m) (potential_wideEdgeWithArc n wideEdgeWithArc rfl rfl))

/-- The factorization of the arc `arc` is `L^0_1`. -/
theorem nonempty_iso_factorization_arc (n : ℕ) :
    Nonempty (arc.factorization n
      ≅ (arcFactorizationB n 0 1).ofEq (potential_arc n arc rfl rfl).symm) :=
  nonempty_iso_arc n arc rfl rfl rfl _

/-- The factorization of the arc `arc` has one even generator, of degree `0`, and one odd
generator, of degree `1 - n`. -/
theorem range_parity_deg_factorization_arc (n : ℕ) :
    Set.range (fun g => ((arc.factorization n).parity g, (arc.factorization n).deg g))
      = {(0, 0), (1, 1 - (n : ℤ))} :=
  range_parity_deg_arc n arc rfl rfl rfl

/-- The factorization of the wide edge `wideEdge` is `C_t`. -/
theorem nonempty_iso_factorization_wideEdge (n : ℕ) :
    Nonempty (wideEdge.factorization n
      ≅ (resolutionOne n (0 : Fin 4) 1 2 3).ofEq (by
        rw [potential_wideEdge n wideEdge rfl rfl]
        rfl)) :=
  nonempty_iso_wideEdge n wideEdge rfl rfl rfl _

/-- The factorization of the wide edge `wideEdge` has even generators of the degrees `-1` and
`3 - 2 n` and odd generators of the degrees `-n` and `2 - n`. -/
theorem range_parity_deg_factorization_wideEdge (n : ℕ) :
    Set.range (fun g => ((wideEdge.factorization n).parity g, (wideEdge.factorization n).deg g))
      = {(0, -1), (0, 3 - 2 * (n : ℤ)), (1, -(n : ℤ)), (1, 2 - (n : ℤ))} :=
  range_parity_deg_wideEdge n wideEdge rfl rfl rfl

/-- The factorization of one loop without marks is `A⟨1⟩`. -/
theorem nonempty_iso_factorization_unmarkedLoops_one (n : ℕ) :
    Nonempty ((unmarkedLoops 1).factorization n
      ≅ (circleFactorizationB n).ofEq (potential_of_isEmpty (unmarkedLoops 1) n).symm) :=
  nonempty_iso_of_loops_eq_one n (unmarkedLoops 1) rfl _

/-- The factorization of `k` loops without marks has rank `n ^ k`. -/
theorem natCard_gen_factorization_unmarkedLoops (n k : ℕ) :
    Nat.card ((unmarkedLoops k).factorization n).Gen = n ^ k :=
  natCard_gen_of_loops n k (unmarkedLoops k) rfl

/-- The factorization of `k` loops without marks lies in the parity of `k`. -/
theorem parity_factorization_unmarkedLoops (n k : ℕ) (g : ((unmarkedLoops k).factorization n).Gen) :
    ((unmarkedLoops k).factorization n).parity g = k :=
  parity_of_loops n k (unmarkedLoops k) rfl g

/-- The generators of the factorization of one loop without marks have the degrees `1 - n`,
`3 - n`, ..., `n - 1`. -/
theorem range_deg_factorization_unmarkedLoops_one (n : ℕ) :
    Set.range ((unmarkedLoops 1).factorization n).deg
      = Set.range fun i : Fin n => 2 * (i : ℤ) + 1 - n :=
  range_deg_of_loops_eq_one n (unmarkedLoops 1) rfl

/-- The factorization of the thin edge `twoArcs` with a mark in its interior has infinite rank
over the polynomial ring in the variables at its two ends. -/
theorem infinite_gen_factorization_twoArcs (n : ℕ) : Infinite (twoArcs.factorization n).Gen :=
  infinite_gen_twoArcs n twoArcs rfl rfl rfl

/-! ### The ends of the pieces -/

/-- A mark is an end of a piece exactly when it is the mark `x₁` or `x₂` of a wide edge or the
end of an arc. -/
theorem mem_headMarks_iff {M : Type} (wide : List (Fin 4 → M)) (arcs : List (M × M)) (m : M) :
    m ∈ headMarks wide arcs ↔ (∃ t ∈ wide, t 0 = m ∨ t 1 = m) ∨ ∃ a ∈ arcs, a.1 = m := by
  simp only [headMarks, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map]
  constructor
  · rintro (⟨t, ht, h | h⟩ | h)
    · exact Or.inl ⟨t, ht, Or.inl h.symm⟩
    · exact Or.inl ⟨t, ht, Or.inr h.symm⟩
    · exact Or.inr h
  · rintro (⟨t, ht, h | h⟩ | h)
    · exact Or.inl ⟨t, ht, Or.inl h.symm⟩
    · exact Or.inl ⟨t, ht, Or.inr h.symm⟩
    · exact Or.inr h

end GraphWithBoundarySanity

end KhovanovRozansky
