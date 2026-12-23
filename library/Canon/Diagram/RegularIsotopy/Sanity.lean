/-
Tests for regular isotopy of diagrams of links and tangles with nodes.
-/
import Canon.Diagram.RegularIsotopy
import Canon.Autonomous.BraidedDiagram
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Tests for regular isotopy

* Diagrams: the pieces lead between the words that their pictures show, and the round circle is
  a diagram of a link.
* Regular isotopy is an equivalence relation, and a move applied anywhere inside a diagram is a
  regular isotopy.  The second and the third Reidemeister move, the slides of a strand across a
  node and the moves of planar isotopy are regular isotopies, and so is the move that carries a
  strand across a whole cap.
* Invariants: the number of nodes; for diagrams without nodes, the parity of the number of
  crossings and, when the strands have directions, the writhe.  So the first Reidemeister move
  is not a regular isotopy, a crossing is not regularly isotopic to the opposite crossing, and
  the diagram of the Hopf link is not regularly isotopic to that of two circles.
* Plain diagrams, with one label, and the diagrams of the braided autonomous language, whose
  labels carry winding numbers: there regular isotopy is the equality of
  `Autonomous.BraidedDiagram`.
-/

namespace Diagram.Layered.RegularIsotopySanity

universe u v

open Piece Layer

variable {Λ : Type u} {N : Type v} (τ : Λ → Λ) (d c : N → List Λ)

/-! ### Diagrams -/

/-- A sequence of layers leads from a given word to one word only. -/
theorem isPath_unique {ls : List (Layer Λ N)} {u v v' : List Λ} (h : IsPath τ d c u ls v)
    (h' : IsPath τ d c u ls v') : v = v' := by
  induction ls generalizing u with
  | nil => exact h.symm.trans h'
  | cons l ls ih => exact ih h.2 h'.2

/-- Two diagrams, the second from the word at which the first ends, follow one another. -/
theorem isPath_append {ls ls' : List (Layer Λ N)} {u v : List Λ} :
    IsPath τ d c u (ls ++ ls') v ↔ ∃ m, IsPath τ d c u ls m ∧ IsPath τ d c m ls' v := by
  induction ls generalizing u with
  | nil => simp [IsPath]
  | cons l ls ih => simp [IsPath, ih, and_assoc]

/-- Further straight strands on both sides of a diagram give a diagram. -/
theorem isPath_map_whisker {ls : List (Layer Λ N)} {u v : List Λ} (p q : List Λ)
    (h : IsPath τ d c u ls v) :
    IsPath τ d c (p ++ u ++ q) (ls.map (whisker p q)) (p ++ v ++ q) := by
  induction ls generalizing u with
  | nil => simp_all [IsPath]
  | cons l ls ih =>
    obtain ⟨rfl, h'⟩ := h
    exact ⟨by simp [Layer.dom, whisker], by simpa [Layer.cod, whisker] using ih h'⟩

/-- A single layer is a diagram from the word `p ++ g.dom ++ q` to the word `p ++ g.cod ++ q`,
and from no other word to no other word. -/
theorem isPath_layer_iff (p q : List Λ) (g : Piece Λ N) (u v : List Λ) :
    IsPath τ d c u [(p, g, q)] v ↔ u = p ++ g.dom τ d ++ q ∧ v = p ++ g.cod τ c ++ q := by
  simp [IsPath, Layer.dom, Layer.cod, eq_comm]

/-- The words of the pieces: a crossing exchanges two strands, a cap closes the strands `τ x`,
`x`, a cup opens the strands `x`, `τ x`, and a node leads from the strands that enter it to
those that leave it. -/
theorem dom_cod_piece (x y : Λ) (over : Bool) (f : N) :
    ((cross x y over : Piece Λ N).dom τ d = [x, y] ∧
        (cross x y over : Piece Λ N).cod τ c = [y, x]) ∧
      ((cap x : Piece Λ N).dom τ d = [τ x, x] ∧ (cap x : Piece Λ N).cod τ c = []) ∧
      ((cup x : Piece Λ N).dom τ d = [] ∧ (cup x : Piece Λ N).cod τ c = [x, τ x]) ∧
      (node f : Piece Λ N).dom τ d = d f ∧ (node f : Piece Λ N).cod τ c = c f :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The strand `z` that crosses the strands `ws` one after the other arrives behind them. -/
theorem isPath_pass (z : Λ) (over : Bool) (p ws : List Λ) :
    IsPath τ d c (p ++ z :: ws) (pass z over p ws) (p ++ ws ++ [z]) := by
  induction ws generalizing p with
  | nil => simp [pass, IsPath]
  | cons x ws ih =>
    refine ⟨by simp [Layer.dom, Piece.dom, cross], ?_⟩
    simpa [Layer.cod, Piece.cod, cross] using ih (p ++ [x])

/-- Both sides of a local move are diagrams between the same two words, and the first side has
at least one layer. -/
theorem exists_isPath_of_move {M M' : List (Layer Λ N)} (hm : Move τ d c M M') :
    M ≠ [] ∧ ∃ s t, IsPath τ d c s M t ∧ IsPath τ d c s M' t := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · exact ⟨by simp, g.dom τ d ++ m ++ h.dom τ d, g.cod τ c ++ m ++ h.cod τ c,
      by simp [IsPath, Layer.dom, Layer.cod], by simp [IsPath, Layer.dom, Layer.cod]⟩
  · exact ⟨by simp, [x], [x],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap], rfl⟩
  · exact ⟨by simp, [τ x], [τ x],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap], rfl⟩
  · exact ⟨by simp, [τ x, z, x], [z],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cap],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cap]⟩
  · exact ⟨by simp, [z], [x, z, τ x],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cup],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cup]⟩
  · exact ⟨by simp, [x, y], [x, y],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross], rfl⟩
  · exact ⟨by simp, [x, y, z], [z, y, x],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross],
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]⟩
  · refine ⟨by simp, z :: d f, c f ++ [z], ⟨by simp [Layer.dom, Piece.dom, node], ?_⟩, ?_⟩
    · simpa [Layer.cod, Piece.cod, node] using isPath_pass τ d c z over [] (c f)
    · refine (isPath_append τ d c).2
        ⟨d f ++ [z], by simpa using isPath_pass τ d c z over [] (d f), ?_⟩
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node]

/-- The round circle is a diagram of a link, for a label `x` with `τ (τ x) = x`: a cup followed
by the cap that closes its two legs. -/
theorem isPath_circle (x : Λ) (hx : τ (τ x) = x) :
    IsPath τ d c [] [([], cup x, []), ([], cap (τ x), [])] [] := by
  simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, hx]

/-! ### Regular isotopies -/

/-- Regular isotopy is an equivalence relation on the diagrams from `u` to `v`. -/
theorem equivalence_regularIsotopic (u v : List Λ) :
    Equivalence (RegularIsotopic (τ := τ) (d := d) (c := c) (u := u) (v := v)) :=
  Relation.EqvGen.is_equivalence _

/-- **A move inside a diagram is a regular isotopy**: a local move applied to consecutive
layers of a diagram from `u` to `v`, with further straight strands on both sides of these
layers, gives a diagram from `u` to `v` that is regularly isotopic to the first. -/
theorem exists_regularIsotopic_of_move {M M' : List (Layer Λ N)} (hm : Move τ d c M M')
    (B C : List (Layer Λ N)) (p q : List Λ) {u v : List Λ}
    (h : IsPath τ d c u (B ++ M.map (whisker p q) ++ C) v) :
    ∃ h' : IsPath τ d c u (B ++ M'.map (whisker p q) ++ C) v,
      RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  obtain ⟨hne, s, t, hs, ht⟩ := exists_isPath_of_move τ d c hm
  obtain ⟨b, hb, hc⟩ := (isPath_append τ d c).1 h
  obtain ⟨a, ha, hab⟩ := (isPath_append τ d c).1 hb
  have e₁ : a = p ++ s ++ q := by
    cases M with
    | nil => exact absurd rfl hne
    | cons l ls => exact hab.1.trans ((isPath_map_whisker τ d c p q hs).1).symm
  subst e₁
  have e₂ : b = p ++ t ++ q := isPath_unique τ d c hab (isPath_map_whisker τ d c p q hs)
  subst e₂
  exact ⟨(isPath_append τ d c).2
      ⟨_, (isPath_append τ d c).2 ⟨_, ha, isPath_map_whisker τ d c p q ht⟩, hc⟩,
    Relation.EqvGen.rel _ _ ⟨B, C, M, M', p, q, hm, rfl, rfl⟩⟩

/-- A layer with no further straight strands is the layer itself. -/
theorem map_whisker_nil (ls : List (Layer Λ N)) : ls.map (whisker [] []) = ls := by
  simp [show (whisker [] [] : Layer Λ N → Layer Λ N) = id from funext fun l => by simp [whisker]]

/-- A local move between two diagrams is a regular isotopy. -/
theorem regularIsotopic_of_move {M M' : List (Layer Λ N)} (hm : Move τ d c M M') {u v : List Λ}
    (h : IsPath τ d c u M v) (h' : IsPath τ d c u M' v) : RegularIsotopic ⟨M, h⟩ ⟨M', h'⟩ :=
  Relation.EqvGen.rel _ _
    ⟨[], [], M, M', [], [], hm, by simp [map_whisker_nil], by simp [map_whisker_nil]⟩

/-- **The second Reidemeister move is a regular isotopy**: a crossing followed by the crossing
back, with the same strand over, is regularly isotopic to two straight strands. -/
theorem regularIsotopic_cross_cross (x y : Λ) (over : Bool) :
    ∃ (h : IsPath τ d c [x, y] [([], cross x y over, []), ([], cross y x (!over), [])] [x, y])
      (h' : IsPath τ d c [x, y] [] [x, y]), RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ :=
  ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross], rfl,
    regularIsotopic_of_move τ d c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, over, rfl, rfl⟩)))))) _ _⟩

/-- **The third Reidemeister move is a regular isotopy**, for three strands of which the first
passes over the other two and the second over the third, or all the other way round. -/
theorem regularIsotopic_cross_cross_cross (x y z : Λ) (over : Bool) :
    ∃ (h : IsPath τ d c [x, y, z] [([], cross x y over, [z]), ([y], cross x z over, []),
        ([], cross y z over, [x])] [z, y, x])
      (h' : IsPath τ d c [x, y, z] [([x], cross y z over, []), ([], cross x z over, [y]),
        ([z], cross x y over, [])] [z, y, x]), RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ :=
  ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross],
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross],
    regularIsotopic_of_move τ d c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, over, rfl, rfl⟩))))))) _ _⟩

/-- **The slides of a strand across a node are regular isotopies**: a strand `z` that crosses
all the strands that leave a node after it, over them or under them, may cross all the strands
that enter it before it instead. -/
theorem regularIsotopic_node_pass (z : Λ) (f : N) (over : Bool) :
    ∃ (h : IsPath τ d c (z :: d f) (([z], node f, []) :: pass z over [] (c f)) (c f ++ [z]))
      (h' : IsPath τ d c (z :: d f) (pass z over [] (d f) ++ [([], node f, [z])]) (c f ++ [z])),
      RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  have h : IsPath τ d c (z :: d f) (([z], node f, []) :: pass z over [] (c f)) (c f ++ [z]) :=
    ⟨by simp [Layer.dom, Piece.dom, node],
      by simpa [Layer.cod, Piece.cod, node] using isPath_pass τ d c z over [] (c f)⟩
  have h' : IsPath τ d c (z :: d f) (pass z over [] (d f) ++ [([], node f, [z])])
      (c f ++ [z]) :=
    (isPath_append τ d c).2 ⟨d f ++ [z], by simpa using isPath_pass τ d c z over [] (d f),
      by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node]⟩
  exact ⟨h, h', regularIsotopic_of_move τ d c
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, f, over, rfl, rfl⟩))))))) h h'⟩

/-- **Planar isotopies are regular isotopies**: two pieces side by side, with the strands `m`
between them, may be met in either order, and a zig-zag, a cup beside a strand followed by a
cap on that strand and the nearer leg of the cup, is regularly isotopic to the straight
strand. -/
theorem regularIsotopic_interchange_zigzag (g h : Piece Λ N) (m : List Λ) (x : Λ) :
    (∃ (h₁ : IsPath τ d c (g.dom τ d ++ m ++ h.dom τ d)
          [([], g, m ++ h.dom τ d), (g.cod τ c ++ m, h, [])] (g.cod τ c ++ m ++ h.cod τ c))
        (h₂ : IsPath τ d c (g.dom τ d ++ m ++ h.dom τ d)
          [(g.dom τ d ++ m, h, []), ([], g, m ++ h.cod τ c)] (g.cod τ c ++ m ++ h.cod τ c)),
        RegularIsotopic ⟨_, h₁⟩ ⟨_, h₂⟩) ∧
      ∃ (h₁ : IsPath τ d c [x] [([], cup x, [x]), ([x], cap x, [])] [x])
        (h₂ : IsPath τ d c [x] [] [x]), RegularIsotopic ⟨_, h₁⟩ ⟨_, h₂⟩ :=
  ⟨⟨by simp [IsPath, Layer.dom, Layer.cod], by simp [IsPath, Layer.dom, Layer.cod],
      regularIsotopic_of_move τ d c (Or.inl ⟨g, h, m, rfl, rfl⟩) _ _⟩,
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap], rfl,
    regularIsotopic_of_move τ d c (Or.inr (Or.inl ⟨x, rfl, rfl⟩)) _ _⟩

/-- **A strand is carried across a whole cap by a regular isotopy**: a strand `z` that crosses
both legs of a cap, over both or under both, and goes on beside the cap is regularly isotopic
to the strand that stays on its side of the cap.  This is the second Reidemeister move for a
strand and a cap; it is not one of the generating moves. -/
theorem regularIsotopic_pass_cap (z x : Λ) (over : Bool) :
    ∃ (h : IsPath τ d c [z, τ x, x] [([], cross z (τ x) over, [x]),
        ([τ x], cross z x over, []), ([], cap x, [z])] [z])
      (h' : IsPath τ d c [z, τ x, x] [([z], cap x, [])] [z]),
      RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  have h : IsPath τ d c [z, τ x, x] [([], cross z (τ x) over, [x]),
      ([τ x], cross z x over, []), ([], cap x, [z])] [z] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cap]
  have h' : IsPath τ d c [z, τ x, x] [(([z], cap x, []) : Layer Λ N)] [z] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap]
  obtain ⟨h₁, r₁⟩ := exists_regularIsotopic_of_move τ d c
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, over, rfl, rfl⟩))))
    [([], cross z (τ x) over, [x])] [] [] [] (u := [z, τ x, x]) (v := [z])
    (by simpa [whisker] using h)
  obtain ⟨h₂, r₂⟩ := exists_regularIsotopic_of_move τ d c
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, τ x, over, rfl, rfl⟩)))))) []
    [([z], cap x, [])] [] [x] (u := [z, τ x, x]) (v := [z]) (by simpa [whisker] using h₁)
  exact ⟨h, h', (equivalence_regularIsotopic τ d c [z, τ x, x] [z]).trans
    (show RegularIsotopic ⟨_, h⟩ ⟨_, h₁⟩ by simpa [whisker] using r₁)
    (show RegularIsotopic ⟨_, h₁⟩ ⟨_, h'⟩ by simpa [whisker] using r₂)⟩

/-- Two cups, the second between the legs of the first. -/
def cups (x y : Λ) : List (Layer Λ N) :=
  [([], cup x, []), ([x], cup y, [τ x])]

/-- The two caps that close the legs of the two cups of `cups τ x y`. -/
def caps (x y : Λ) : List (Layer Λ N) :=
  [([x], cap (τ y), [τ x]), ([], cap (τ x), [])]

/-- **A regular isotopy between two diagrams of links**: two circles, one inside the other,
whose strands cross twice, the same strand passing over both times, are regularly isotopic to
two circles that do not meet. -/
theorem regularIsotopic_circles (x y : Λ) (hx : τ (τ x) = x) (hy : τ (τ y) = y) (over : Bool) :
    ∃ (h : IsPath τ d c [] (cups τ x y ++ [([], cross x y over, [τ y, τ x]),
        ([], cross y x (!over), [τ y, τ x])] ++ caps τ x y) [])
      (h' : IsPath τ d c [] (cups τ x y ++ caps τ x y) []), RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  have h : IsPath τ d c [] (cups τ x y ++ [([], cross x y over, [τ y, τ x]),
      ([], cross y x (!over), [τ y, τ x])] ++ caps τ x y) [] := by
    simp [cups, caps, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross, hx, hy]
  obtain ⟨h₁, r₁⟩ := exists_regularIsotopic_of_move τ d c
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, over, rfl, rfl⟩))))))
    (cups τ x y) (caps τ x y) [] [τ y, τ x] (u := []) (v := []) (by simpa [whisker] using h)
  exact ⟨h, by simpa [whisker] using h₁, by simpa [whisker] using r₁⟩

/-! ### Invariants of regular isotopy -/

/-- The sum of the weights `w` of the pieces of a sequence of layers. -/
def total {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G) (ls : List (Layer Λ N)) : G :=
  (ls.map fun l => w l.2.1).sum

/-- The number of nodes of a sequence of layers. -/
def nodeCount (ls : List (Layer Λ N)) : ℕ :=
  total (fun g => match g with
    | .inl _ => 1
    | _ => 0) ls

/-- The parity of the number of crossings of a sequence of layers. -/
def crossParity (ls : List (Layer Λ N)) : ZMod 2 :=
  total (fun g => match g with
    | .inr (.inr (.inr _)) => 1
    | _ => 0) ls

/-- The writhe of a sequence of layers whose strands have directions, `o x` telling whether the
strand `x` runs forwards: the sum of the signs of the crossings.  The sign of a crossing of two
strands that run the same way is `1` when the first strand passes over and `-1` otherwise; for
two strands that run opposite ways it is the other sign. -/
def writhe (o : Λ → Bool) (ls : List (Layer Λ N)) : ℤ :=
  total (fun g => match g with
    | .inr (.inr (.inr (x, y, over))) => (if over then 1 else -1) * (if o x = o y then 1 else -1)
    | _ => 0) ls

theorem total_append {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G)
    (ls ls' : List (Layer Λ N)) : total w (ls ++ ls') = total w ls + total w ls' := by
  simp [total]

theorem total_cons {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G) (l : Layer Λ N)
    (ls : List (Layer Λ N)) : total w (l :: ls) = w l.2.1 + total w ls := by
  simp [total]

theorem total_map_whisker {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G) (p q : List Λ)
    (ls : List (Layer Λ N)) : total w (ls.map (whisker p q)) = total w ls := by
  simp [total, whisker, Function.comp_def]

theorem total_pass {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G) (z : Λ) (over : Bool)
    (p ws : List Λ) :
    total w (pass z over p ws) = (ws.map fun x => w (cross z x over)).sum := by
  induction ws generalizing p with
  | nil => simp [pass, total]
  | cons x ws ih =>
    have := ih (p ++ [x])
    simp only [total] at this
    simp [pass, total, this]

/-- A local move does not change the number of nodes. -/
theorem nodeCount_eq_of_move {M M' : List (Layer Λ N)} (hm : Move τ d c M M') :
    nodeCount M = nodeCount M' := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · simp [nodeCount, total, add_comm]
  · simp [nodeCount, total, cup, cap]
  · simp [nodeCount, total, cup, cap]
  · simp [nodeCount, total, cross, cap]
  · simp [nodeCount, total, cross, cup]
  · simp [nodeCount, total, cross]
  · simp [nodeCount, total, cross]
  · simp only [nodeCount, total_cons, total_append, total_pass]
    simp [total, add_comm, cross, node]

/-- A local move between sequences of layers without nodes does not change the sum of the
weights `w` of the pieces, if the weights of a crossing and of the crossing back cancel, the
weight of a crossing does not change when it is pushed through a turning point, and the caps and
the cups have weight `0`. -/
theorem total_eq_of_move {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G)
    (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hc : ∀ x, w (cap x) = 0 ∧ w (cup x) = 0) {M M' : List (Layer Λ N)}
    (hm : Move τ d c M M') (h₀ : nodeCount M = 0) : total w M = total w M' := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · simp [total, add_comm]
  · simp [total, hc]
  · simp [total, hc]
  · simp [total, hc, hs]
  · simp [total, hc, hs]
  · simp [total, h₂]
  · simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ac_rfl
  · simp [nodeCount, total, node] at h₀

/-- A step does not change the number of nodes. -/
theorem nodeCount_eq_of_step {ls ls' : List (Layer Λ N)} (h : Step τ d c ls ls') :
    nodeCount ls = nodeCount ls' := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ := h
  have := nodeCount_eq_of_move τ d c hm
  simp only [nodeCount] at this ⊢
  simp [total_append, total_map_whisker, this]

/-- A step between sequences of layers without nodes does not change the sum of the weights `w`
of the pieces, under the conditions of `total_eq_of_move`. -/
theorem total_eq_of_step {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G)
    (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hc : ∀ x, w (cap x) = 0 ∧ w (cup x) = 0) {ls ls' : List (Layer Λ N)}
    (h : Step τ d c ls ls') (h₀ : nodeCount ls = 0) : total w ls = total w ls' := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ := h
  have h₁ : nodeCount M = 0 := by
    simp only [nodeCount, total_append, total_map_whisker] at h₀ ⊢
    omega
  simp [total_append, total_map_whisker, total_eq_of_move τ d c w h₂ hs hc hm h₁]

variable {τ d c}

/-- **The number of nodes is an invariant of regular isotopy.** -/
theorem nodeCount_eq_of_regularIsotopic {u v : List Λ}
    {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}} (h : RegularIsotopic D D') :
    nodeCount D.1 = nodeCount D'.1 :=
  congrArg (Quot.lift (fun D : {ls : List (Layer Λ N) // IsPath τ d c u ls v} => nodeCount D.1)
    fun _ _ h => nodeCount_eq_of_step τ d c h) (Quot.eqvGen_sound h)

/-- Regular isotopy of diagrams without nodes does not change the sum of the weights `w` of the
pieces, under the conditions of `total_eq_of_move`. -/
theorem total_eq_of_regularIsotopic {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G)
    (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hc : ∀ x, w (cap x) = 0 ∧ w (cup x) = 0) {u v : List Λ}
    {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}} (h : RegularIsotopic D D')
    (h₀ : nodeCount D.1 = 0) : total w D.1 = total w D'.1 := by
  classical
  have key := congrArg (Quot.lift
    (fun D : {ls : List (Layer Λ N) // IsPath τ d c u ls v} =>
      (nodeCount D.1, if nodeCount D.1 = 0 then total w D.1 else 0))
    fun D₁ D₂ h => by
      have hn := nodeCount_eq_of_step τ d c h
      by_cases h0 : nodeCount D₁.1 = 0
      · simp [← hn, h0, total_eq_of_step τ d c w h₂ hs hc h h0]
      · simp [← hn, h0]) (Quot.eqvGen_sound h)
  have hn : nodeCount D'.1 = 0 := by
    have := congrArg Prod.fst key
    simp only at this
    omega
  simpa [h₀, hn] using congrArg Prod.snd key

/-- **The parity of the number of crossings is an invariant of regular isotopy** of diagrams
without nodes. -/
theorem crossParity_eq_of_regularIsotopic {u v : List Λ}
    {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}} (h : RegularIsotopic D D')
    (h₀ : nodeCount D.1 = 0) : crossParity D.1 = crossParity D'.1 :=
  total_eq_of_regularIsotopic _ (fun _ _ _ => show (1 : ZMod 2) + 1 = 0 by decide)
    (fun _ _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) h h₀

/-- **The writhe is an invariant of regular isotopy** of diagrams without nodes whose strands
have directions, the two legs of a cup or a cap running opposite ways. -/
theorem writhe_eq_of_regularIsotopic (o : Λ → Bool) (ho : ∀ x, o (τ x) = !o x)
    {u v : List Λ} {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}}
    (h : RegularIsotopic D D') (h₀ : nodeCount D.1 = 0) : writhe o D.1 = writhe o D'.1 := by
  refine total_eq_of_regularIsotopic _ (fun x y over => ?_) (fun z x over => ?_)
    (fun _ => ⟨rfl, rfl⟩) h h₀
  · cases over <;> by_cases e : o x = o y <;> simp [cross, e, eq_comm]
  · have := ho x
    cases over <;> cases hx : o x <;> cases hz : o z <;> simp_all [cross]

variable (τ d c)

/-! ### Diagrams that are not regularly isotopic -/

/-- **The first Reidemeister move is not a regular isotopy**: a strand with a curl is not
regularly isotopic to the straight strand. -/
theorem not_regularIsotopic_kink (x : Λ) (hx : τ (τ x) = x) (over : Bool) :
    ∃ (h : IsPath τ d c [x] [([x], cup x, []), ([], cross x x over, [τ x]),
        ([x], cap (τ x), [])] [x])
      (h' : IsPath τ d c [x] [] [x]), ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross, hx], rfl,
    fun r => ?_⟩
  have := crossParity_eq_of_regularIsotopic r (by simp [nodeCount, total, cup, cap, cross])
  simp [crossParity, total, cup, cap, cross] at this

/-- **Two diagrams of one circle that are not regularly isotopic**: a cup, a crossing of its
two legs and a cap form a closed curve with one crossing, which differs from the round circle
by a first Reidemeister move; the two are not regularly isotopic. -/
theorem not_regularIsotopic_curl_circle (x : Λ) (hx : τ (τ x) = x) (over : Bool) :
    ∃ (h : IsPath τ d c [] [([], cup x, []), ([], cross x (τ x) over, []), ([], cap x, [])] [])
      (h' : IsPath τ d c [] [([], cup x, []), ([], cap (τ x), [])] []),
      ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross],
    isPath_circle τ d c x hx, fun r => ?_⟩
  have := crossParity_eq_of_regularIsotopic r (by simp [nodeCount, total, cup, cap, cross])
  simp [crossParity, total, cup, cap, cross] at this

/-- **Regular isotopy remembers which strand passes over**, for strands with directions: the
two crossings of two strands are not regularly isotopic, and a crossing followed by the
crossing back in which the other strand is over is not regularly isotopic to two straight
strands. -/
theorem not_regularIsotopic_cross (o : Λ → Bool) (ho : ∀ x, o (τ x) = !o x) (x y : Λ)
    (over : Bool) :
    (∃ (h : IsPath τ d c [x, y] [([], cross x y true, [])] [y, x])
        (h' : IsPath τ d c [x, y] [([], cross x y false, [])] [y, x]),
        ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩) ∧
      ∃ (h : IsPath τ d c [x, y] [([], cross x y over, []), ([], cross y x over, [])] [x, y])
        (h' : IsPath τ d c [x, y] [] [x, y]), ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross],
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross], fun r => ?_⟩,
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross], rfl, fun r => ?_⟩
  · have := writhe_eq_of_regularIsotopic o ho r (by simp [nodeCount, total, cross])
    by_cases e : o x = o y <;> simp [writhe, total, cross, e] at this
  · have := writhe_eq_of_regularIsotopic o ho r (by simp [nodeCount, total, cross])
    cases over <;> by_cases e : o x = o y <;> simp [writhe, total, cross, e, eq_comm] at this

/-- **The diagram of the Hopf link is not regularly isotopic to two circles that do not meet**,
for strands with directions: two circles, one inside the other, whose strands cross twice, each
strand passing over once. -/
theorem not_regularIsotopic_hopf (o : Λ → Bool) (ho : ∀ x, o (τ x) = !o x) (x y : Λ)
    (hx : τ (τ x) = x) (hy : τ (τ y) = y) (over : Bool) :
    ∃ (h : IsPath τ d c [] (cups τ x y ++ [([], cross x y over, [τ y, τ x]),
        ([], cross y x over, [τ y, τ x])] ++ caps τ x y) [])
      (h' : IsPath τ d c [] (cups τ x y ++ caps τ x y) []),
      ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [cups, caps, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap,
      cross, hx, hy],
    by simp [cups, caps, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, hx, hy],
    fun r => ?_⟩
  have := writhe_eq_of_regularIsotopic o ho r
    (by simp [cups, caps, nodeCount, total, cup, cap, cross])
  cases over <;> by_cases e : o x = o y <;>
    simp [cups, caps, writhe, total, cup, cap, cross, e, eq_comm] at this

/-- **Regular isotopy keeps the nodes**: a node with no strands is not regularly isotopic to
the empty diagram. -/
theorem not_regularIsotopic_node (f : N) (hd : d f = []) (hc : c f = []) :
    ∃ (h : IsPath τ d c [] [([], node f, [])] []) (h' : IsPath τ d c [] [] []),
      ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, hd, hc], rfl,
    fun r => ?_⟩
  have := nodeCount_eq_of_regularIsotopic r
  simp [nodeCount, total, node] at this

/-! ### Plain diagrams -/

/-- **Plain diagrams of links**: with one label and no nodes, the round circle and the closed
curve with one crossing are diagrams of links, and they are not regularly isotopic; the closed
curve with one crossing is regularly isotopic to itself. -/
theorem not_regularIsotopic_plain (over : Bool) :
    ∃ (h : IsPath (id : Unit → Unit) (nofun : Empty → List Unit) nofun []
        [([], cup (), []), ([], cross () () over, []), ([], cap (), [])] [])
      (h' : IsPath (id : Unit → Unit) (nofun : Empty → List Unit) nofun []
        [([], cup (), []), ([], cap (), [])] []),
      ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ ∧ RegularIsotopic ⟨_, h⟩ ⟨_, h⟩ := by
  obtain ⟨h, h', r⟩ := not_regularIsotopic_curl_circle (id : Unit → Unit)
    (nofun : Empty → List Unit) nofun () rfl over
  exact ⟨h, h', r, (equivalence_regularIsotopic _ _ _ _ _).refl _⟩

/-! ### The diagrams of the braided autonomous language -/

section Braided

open Autonomous

universe w

variable {S : Autonomous.Signature.{w}}

/-- The pieces of the braided autonomous language over `S` are the pieces with the wires of `S`
as labels, the winding number of the second leg of a cup being one more than that of the first,
and with the morphism variables of `S` as nodes: they have the same words. -/
theorem dom_cod_eq_braided (g : BraidedPiece S) :
    Piece.dom dualWire (fun f => (S.dom f).wires) g = BraidedPiece.dom g ∧
      Piece.cod dualWire (fun f => (S.cod f).wires) g = BraidedPiece.cod g := by
  rcases g with f | x | x | ⟨x, y, b⟩ <;> exact ⟨rfl, rfl⟩

theorem pass_eq_braided (z : S.Obj × ℤ) (over : Bool) (p ws : List (S.Obj × ℤ)) :
    (Layer.pass z over p ws : List (BraidedLayer S)) = BraidedLayer.pass z over p ws := by
  induction ws generalizing p with
  | nil => rfl
  | cons x ws ih => exact congrArg (List.cons _) (ih (p ++ [x]))

/-- The diagrams over these labels and nodes are the sequences of layers of the braided
autonomous language that lead from one word to another. -/
theorem isPath_iff_braided {u v : List (S.Obj × ℤ)} {ls : List (BraidedLayer S)} :
    IsPath dualWire (fun f => (S.dom f).wires) (fun f => (S.cod f).wires) u ls v ↔
      BraidedLayer.IsPath u ls v := by
  induction ls generalizing u with
  | nil => exact Iff.rfl
  | cons l ls ih =>
    simp only [IsPath, BraidedLayer.IsPath, Layer.dom, Layer.cod, BraidedLayer.dom,
      BraidedLayer.cod, dom_cod_eq_braided, ih]

/-- The local moves over these labels and nodes are the moves of the braided autonomous
language. -/
theorem move_iff_braided {M M' : List (BraidedLayer S)} :
    Move dualWire (fun f => (S.dom f).wires) (fun f => (S.cod f).wires) M M' ↔
      BraidedMove M M' := by
  simp only [Move, BraidedMove, dom_cod_eq_braided, pass_eq_braided]
  exact Iff.rfl

theorem step_iff_braided {ls ls' : List (BraidedLayer S)} :
    Step dualWire (fun f => (S.dom f).wires) (fun f => (S.cod f).wires) ls ls' ↔
      BraidedStep ls ls' := by
  simp only [Step, BraidedStep, move_iff_braided]
  exact Iff.rfl

/-- **Regular isotopy over wires with winding numbers is the equality of diagrams of the
braided autonomous language**: two sequences of layers from the word `u` to the word `v`, with
the wires of `S` as labels and its morphism variables as nodes, are regularly isotopic exactly
when they are the same element of `Autonomous.BraidedDiagram S u v`. -/
theorem regularIsotopic_iff_braidedDiagram_eq {u v : List (S.Obj × ℤ)}
    {ls ls' : List (BraidedLayer S)}
    (h : IsPath dualWire (fun f => (S.dom f).wires) (fun f => (S.cod f).wires) u ls v)
    (h' : IsPath dualWire (fun f => (S.dom f).wires) (fun f => (S.cod f).wires) u ls' v) :
    RegularIsotopic ⟨ls, h⟩ ⟨ls', h'⟩ ↔
      ∃ (k : BraidedLayer.IsPath u ls v) (k' : BraidedLayer.IsPath u ls' v),
        (Quot.mk _ ⟨ls, k⟩ : BraidedDiagram S u v) = Quot.mk _ ⟨ls', k'⟩ := by
  constructor
  · intro r
    have key : ∀ D D' : {ls : List (BraidedLayer S) //
        IsPath dualWire (fun f => (S.dom f).wires) (fun f => (S.cod f).wires) u ls v},
        RegularIsotopic D D' →
          (Quot.mk _ ⟨D.1, isPath_iff_braided.1 D.2⟩ : BraidedDiagram S u v) =
            Quot.mk _ ⟨D'.1, isPath_iff_braided.1 D'.2⟩ := by
      intro D D' r
      induction r with
      | rel a b hab => exact Quot.sound (step_iff_braided.1 hab)
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b e _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact ⟨_, _, key _ _ r⟩
  · rintro ⟨k, k', e⟩
    have key : ∀ E E' : {ls : List (BraidedLayer S) // BraidedLayer.IsPath u ls v},
        Relation.EqvGen (fun D D' : {ls : List (BraidedLayer S) // BraidedLayer.IsPath u ls v} =>
          BraidedStep D.1 D'.1) E E' →
          RegularIsotopic (τ := dualWire) (d := fun f => (S.dom f).wires)
            (c := fun f => (S.cod f).wires) ⟨E.1, isPath_iff_braided.2 E.2⟩
            ⟨E'.1, isPath_iff_braided.2 E'.2⟩ := by
      intro E E' r
      induction r with
      | rel a b hab => exact Relation.EqvGen.rel _ _ (step_iff_braided.2 hab)
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b e _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact key _ _ (Quot.eqvGen_exact e)

end Braided

/-! ### Invariants of diagrams with nodes: the turning number and the writhe -/

section Nodes

/-- A local move, between sequences of layers with or without nodes, does not change the sum of
the weights `w` of the pieces, if the weights of a crossing and of the crossing back cancel, the
weight of a crossing does not change when it is pushed through a turning point, the weights of a
cup and of the cap on the same leg cancel, and for every node the crossings of a strand with the
strands that leave the node weigh as much as its crossings with the strands that enter it. -/
theorem total_eq_of_move_of_balanced {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G)
    (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hz : ∀ x, w (cup x) + w (cap x) = 0)
    (hn : ∀ z f over, ((c f).map fun x => w (cross z x over)).sum =
      ((d f).map fun x => w (cross z x over)).sum)
    {M M' : List (Layer Λ N)} (hm : Move τ d c M M') : total w M = total w M' := by
  rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ |
    ⟨z, f, over, rfl, rfl⟩
  · simp [total, add_comm]
  · simp [total, hz]
  · simp [total, hz]
  · simp [total, hs]
  · simp [total, hs]
  · simp [total, h₂]
  · simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ac_rfl
  · simp only [total_cons, total_append, total_pass, hn]
    simp [total, add_comm]

/-- A step does not change the sum of the weights `w` of the pieces, under the conditions of
`total_eq_of_move_of_balanced`. -/
theorem total_eq_of_step_of_balanced {G : Type*} [AddCommMonoid G] (w : Piece Λ N → G)
    (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hz : ∀ x, w (cup x) + w (cap x) = 0)
    (hn : ∀ z f over, ((c f).map fun x => w (cross z x over)).sum =
      ((d f).map fun x => w (cross z x over)).sum)
    {ls ls' : List (Layer Λ N)} (h : Step τ d c ls ls') : total w ls = total w ls' := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ := h
  simp [total_append, total_map_whisker, total_eq_of_move_of_balanced τ d c w h₂ hs hz hn hm]

variable {τ d c}

/-- Regular isotopy, of diagrams with or without nodes, does not change the sum of the weights
`w` of the pieces, under the conditions of `total_eq_of_move_of_balanced`. -/
theorem total_eq_of_regularIsotopic_of_balanced {G : Type*} [AddCommMonoid G]
    (w : Piece Λ N → G) (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hz : ∀ x, w (cup x) + w (cap x) = 0)
    (hn : ∀ z f over, ((c f).map fun x => w (cross z x over)).sum =
      ((d f).map fun x => w (cross z x over)).sum)
    {u v : List Λ} {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}}
    (h : RegularIsotopic D D') : total w D.1 = total w D'.1 :=
  congrArg (Quot.lift (fun D : {ls : List (Layer Λ N) // IsPath τ d c u ls v} => total w D.1)
    fun _ _ h => total_eq_of_step_of_balanced τ d c w h₂ hs hz hn h) (Quot.eqvGen_sound h)

/-- The turning number of a sequence of layers for the weights `ω` of the labels: the sum of
`ω x` over the cups of `x`, less the sum of `ω x` over the caps of `x`.  When `ω` is `1` on one
label `x` and `0` on the others, it is the number of the cups of `x` less the number of the caps
of `x`. -/
def turning (ω : Λ → ℤ) (ls : List (Layer Λ N)) : ℤ :=
  total (fun g => match g with
    | .inr (.inl x) => -ω x
    | .inr (.inr (.inl x)) => ω x
    | _ => 0) ls

/-- **The turning number is an invariant of regular isotopy**, of diagrams with or without
nodes, for all weights of the labels. -/
theorem turning_eq_of_regularIsotopic (ω : Λ → ℤ) {u v : List Λ}
    {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}} (h : RegularIsotopic D D') :
    turning ω D.1 = turning ω D'.1 :=
  total_eq_of_regularIsotopic_of_balanced _ (fun _ _ _ => add_zero 0) (fun _ _ _ => rfl)
    (fun x => add_neg_cancel (ω x)) (fun _ _ _ => by simp [cross]) h

/-- **The writhe is an invariant of regular isotopy of diagrams with nodes**, when the strands
have directions, the two legs of a cup or a cap run opposite ways, and at every node the strands
that leave it, counted `1` when they run forwards and `-1` otherwise, count as much as the
strands that enter it. -/
theorem writhe_eq_of_regularIsotopic_of_balanced (o : Λ → Bool) (ho : ∀ x, o (τ x) = !o x)
    (hb : ∀ f, ((c f).map fun x => if o x then (1 : ℤ) else -1).sum =
      ((d f).map fun x => if o x then (1 : ℤ) else -1).sum)
    {u v : List Λ} {D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}}
    (h : RegularIsotopic D D') : writhe o D.1 = writhe o D'.1 := by
  have key : ∀ (z : Λ) (over : Bool) (l : List Λ),
      (l.map fun x => ((if over then 1 else -1) * (if o z = o x then 1 else -1) : ℤ)).sum =
        (if over then 1 else -1) * (if o z then 1 else -1) *
          (l.map fun x => if o x then (1 : ℤ) else -1).sum := by
    intro z over l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases over <;> cases o z <;> cases o x <;> simp <;> omega
  refine total_eq_of_regularIsotopic_of_balanced _ (fun x y over => ?_) (fun z x over => ?_)
    (fun _ => add_zero 0) (fun z f over => ?_) h
  · cases over <;> by_cases e : o x = o y <;> simp [cross, e, eq_comm]
  · have := ho x
    cases over <;> cases hx : o x <;> cases hz : o z <;> simp_all [cross]
  · simp only [cross]
    rw [key z over (c f), key z over (d f), hb f]

variable (τ d c)

/-- **A curl on the left of a strand is not regularly isotopic to a curl on its right**, for
strands with directions, whichever strands pass over: the two curls turn the strand opposite
ways.  Regular isotopy is finer than the relation that lets a curl change sides. -/
theorem not_regularIsotopic_kink_left_right (x : Λ) (hx : τ (τ x) = x) (hne : τ x ≠ x)
    (over over' : Bool) :
    ∃ (h : IsPath τ d c [x] [([], cup (τ x), [x]), ([τ x], cross x x over, []),
        ([], cap x, [x])] [x])
      (h' : IsPath τ d c [x] [([x], cup x, []), ([], cross x x over', [τ x]),
        ([x], cap (τ x), [])] [x]), ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  classical
  refine ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross, hx],
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross, hx],
    fun r => ?_⟩
  have := turning_eq_of_regularIsotopic (fun y => if y = x then 1 else 0) r
  simp [turning, total, cup, cap, cross, hne] at this

/-- **A circle is not regularly isotopic to the circle that runs the other way**, for strands
with directions: their turning numbers are opposite. -/
theorem not_regularIsotopic_circle_reverse (x : Λ) (hx : τ (τ x) = x) (hne : τ x ≠ x) :
    ∃ (h : IsPath τ d c [] [([], cup x, []), ([], cap (τ x), [])] [])
      (h' : IsPath τ d c [] [([], cup (τ x), []), ([], cap x, [])] []),
      ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  classical
  refine ⟨isPath_circle τ d c x hx,
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, hx], fun r => ?_⟩
  have := turning_eq_of_regularIsotopic (fun y => if y = x then 1 else 0) r
  simp [turning, total, cup, cap, hne] at this

/-- **Regular isotopy remembers whether a strand passes over or under a node**, for strands
with directions and nodes that are balanced as in `writhe_eq_of_regularIsotopic_of_balanced`: if
the node `f` has one entering strand `x` and one leaving strand `y`, a strand `z` that crosses
the entering strand and passes over it is not regularly isotopic to the strand that passes under
it. -/
theorem not_regularIsotopic_node_over_under (o : Λ → Bool) (ho : ∀ x, o (τ x) = !o x)
    (hb : ∀ f, ((c f).map fun x => if o x then (1 : ℤ) else -1).sum =
      ((d f).map fun x => if o x then (1 : ℤ) else -1).sum)
    (f : N) (x y z : Λ) (hd : d f = [x]) (hc : c f = [y]) :
    ∃ (h : IsPath τ d c [z, x] [([], cross z x true, []), ([], node f, [z])] [y, z])
      (h' : IsPath τ d c [z, x] [([], cross z x false, []), ([], node f, [z])] [y, z]),
      ¬ RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, node, hd, hc],
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, node, hd, hc],
    fun r => ?_⟩
  have := writhe_eq_of_regularIsotopic_of_balanced o ho hb r
  by_cases e : o z = o x <;> simp [writhe, total, cross, node, e] at this

end Nodes

end Diagram.Layered.RegularIsotopySanity
