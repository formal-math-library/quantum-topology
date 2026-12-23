/-
Tests for the tangle diagrams of the Cautis–Kamnitzer construction.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Diagram.Sliced.Sanity
import Canon.Diagram.RegularIsotopy.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.SlicedPlanar
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.FurtherNotions.TangleMaps
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for tangle diagrams

* Diagrams: the circle and the trefoils, the words that do not fit, and the words that are the ends
  of a diagram.
* The types of crossings against the signs of the crossings of sliced diagrams.
* Evaluation: the pieces are met from the top down at their places, and stacking composes.
* The relations of Cautis and Kamnitzer are isotopies; isotopy respects stacking; invariants
  show that a circle is not the empty diagram, that a crossing is not two straight strands and
  that the two crossings differ, as does the Hopf link from two circles.
* The rows are sliced diagrams with their orientations, and the diagrams draw the unknot and
  the two trefoils; turning one circle of a Hopf link round changes the link that is drawn.
* The values of the source: with its linear maps of caps, cups and crossings a diagram gives the
  Reshetikhin–Turaev invariant, which isotopy keeps and which is the Jones polynomial on trefoils;
  with functors a diagram gives the composite of the functors of its pieces.
-/

namespace CautisKamnitzer.TangleSanity

open Diagram Diagram.Layered Piece TangleDiagram
open scoped Manifold

/-! ### Diagrams -/

/-- A cup with the cap that closes it: the round circle. -/
def circle : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([], cap false, [])], rfl, rfl, rfl⟩

/-- The closure of a braid of three equal crossings of two upward strands; the strand from the
lower left passes over when `ov` is true. -/
def braidClosure (ov : Bool) : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([true], cup true, [false]),
    ([], cross true true ov, [false, false]), ([], cross true true ov, [false, false]),
    ([], cross true true ov, [false, false]), ([true], cap false, [false]),
    ([], cap false, [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A cap needs two ends of opposite directions, and so does a cup. -/
theorem turning_ends_opposite (x a : Bool) :
    ¬ IsTanglePath [a, a] [([], cap x, [])] [] ∧ ¬ IsTanglePath [] [([], cup x, [])] [a, a] := by
  cases x <;> cases a <;>
    simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cup]

/-- A crossing carries the direction of each strand to the other place. -/
theorem crossing_exchanges (x y ov : Bool) (v : List Bool) :
    IsTanglePath [x, y] [([], cross x y ov, [])] v ↔ v = [y, x] := by
  simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, eq_comm]

/-- The numbers of ends at the bottom and at the top have the same parity. -/
theorem length_parity {u v : List Bool} (D : TangleDiagram u v) :
    Even (u.length + v.length) := by
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil => simp [show u = v from h]
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    have := ih h
    rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
    · exact f.elim
    all_goals
      simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
        List.length_nil, Nat.even_iff] at this ⊢
      omega

/-- The number of upward ends in a word less the number of downward ones. -/
def flow (u : List Bool) : ℤ :=
  (u.map fun x => if x then (1 : ℤ) else -1).sum

/-- Two neighbours of opposite directions do not change the flow. -/
theorem flow_pair (p q : List Bool) (x : Bool) : flow (p ++ [x, !x] ++ q) = flow (p ++ q) := by
  cases x <;> simp [flow]

/-- The flow of a word of equal directions. -/
theorem flow_replicate (n : ℕ) (x : Bool) :
    flow (List.replicate n x) = if x then (n : ℤ) else -n := by
  cases x <;> simp [flow]

/-- **What flows in flows out**: the ends at the bottom and those at the top have the same flow. -/
theorem flow_eq {u v : List Bool} (D : TangleDiagram u v) : flow u = flow v := by
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil => exact congrArg flow h
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    rw [← ih h]
    rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
    · exact f.elim
    · cases x <;> simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, flow]
    · cases x <;> simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, flow]
    · simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, flow]
      ring

/-- A word has one direction throughout, or two neighbours of opposite directions. -/
theorem eq_replicate_or_exists_pair : ∀ u : List Bool,
    (∃ n x, u = List.replicate n x) ∨ ∃ p x q, u = p ++ [x, !x] ++ q
  | [] => .inl ⟨0, true, rfl⟩
  | a :: u => by
    rcases eq_replicate_or_exists_pair u with ⟨n, x, rfl⟩ | ⟨p, x, q, rfl⟩
    · rcases n with _ | n
      · exact .inl ⟨1, a, rfl⟩
      · by_cases h : x = a
        · exact .inl ⟨n + 2, x, by rw [← h]; rfl⟩
        · exact .inr ⟨[], a, List.replicate n x, by
            rw [show x = !a by cases x <;> cases a <;> simp_all]; rfl⟩
    · exact .inr ⟨a :: p, x, q, rfl⟩

/-- **Which ends a tangle can have**: there is a diagram from `u` to `v` exactly when as many
strands flow up through `u` as through `v`. -/
theorem nonempty_iff_flow_eq {u v : List Bool} :
    Nonempty (TangleDiagram u v) ↔ flow u = flow v := by
  refine ⟨fun ⟨D⟩ => flow_eq D, fun h => ?_⟩
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
  subst hn
  rcases eq_replicate_or_exists_pair u with ⟨k, x, rfl⟩ | ⟨p, x, q, rfl⟩
  · rcases eq_replicate_or_exists_pair v with ⟨m, y, rfl⟩ | ⟨p, y, q, rfl⟩
    · rw [flow_replicate, flow_replicate] at h
      obtain rfl : k = m := by split_ifs at h <;> omega
      rcases k with _ | k
      · exact ⟨⟨[], rfl⟩⟩
      · obtain rfl : x = y := by
          cases x <;> cases y <;> simp at h ⊢ <;> omega
        exact ⟨⟨[], rfl⟩⟩
    · obtain ⟨D⟩ := ih _ (by simp) (h.trans (flow_pair p q y)) rfl
      exact ⟨D.stack ⟨[(p, cup y, q)], by
        simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup]⟩⟩
  · obtain ⟨D⟩ := ih _ (by simp) ((flow_pair p q x).symm.trans h) rfl
    exact ⟨stack ⟨[(p, cap (!x), q)], by
      simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap]⟩ D⟩

/-! ### Types of crossings -/

/-- The eight crossings. -/
theorem crossingType_values :
    crossingType true true true = 0 ∧ crossingType false false true = 0 ∧
      crossingType true true false = 1 ∧ crossingType false false false = 1 ∧
      crossingType true false true = 2 ∧ crossingType false true true = 2 ∧
      crossingType true false false = 3 ∧ crossingType false true false = 3 := by
  decide

/-- Turning both strands round keeps the type. -/
theorem crossingType_reverse (x y ov : Bool) :
    crossingType (!x) (!y) ov = crossingType x y ov := by
  cases x <;> cases y <;> cases ov <;> rfl

/-- Types one and two have strands pointing the same way, and changing the crossing exchanges
one with two and three with four. -/
theorem crossingType_change (x y ov : Bool) :
    ((crossingType x y ov = 0 ∨ crossingType x y ov = 1) ↔ x = y) ∧
      (crossingType x y ov = 0 ↔ crossingType x y (!ov) = 1) ∧
      (crossingType x y ov = 2 ↔ crossingType x y (!ov) = 3) := by
  cases x <;> cases y <;> cases ov <;> decide

/-- Types one and four are the positive crossings of sliced diagrams, two and three the negative
ones, as in the counts `n₊ = k₁ + k₄` and `n₋ = k₂ + k₃` of the source. -/
theorem crossingType_sign (x y ov : Bool)
    (D : TangleDiagram [x, y] [y, x]) (hD : D.1 = [([], cross x y ov, [])]) :
    Sliced.signs D.toSliced D.lineDirections =
      [if crossingType x y ov = 0 ∨ crossingType x y ov = 3 then 1 else -1] := by
  obtain ⟨ls, h⟩ := D
  subst hD
  cases x <;> cases y <;> cases ov <;> rfl

/-! ### Evaluation -/

/-- What a piece is, with `k` and the place at which it stands. -/
abbrev Event : Type := (Fin 4 ⊕ Bool) × ℕ × ℕ

/-- The list of the pieces, in the order in which the evaluation meets them; `true` stands for
a cap and `false` for a cup. -/
def events {u v : List Bool} (D : TangleDiagram u v) : List Event :=
  D.evaluate (K := fun _ _ => List Event) (fun _ => []) (fun f g => g ++ f)
    (fun k i => [(.inr true, k, i.val)]) (fun k i => [(.inr false, k, i.val)])
    (fun l k i => [(.inl l, k, i.val)])

/-- The trefoils are scanned from their upper cap down to their lower cup, and their crossings
have the types two and one, for the left and the right trefoil. -/
theorem events_braidClosure :
    events (braidClosure false) =
        [(.inr true, 0, 0), (.inr true, 2, 1), (.inl 1, 2, 0), (.inl 1, 2, 0),
          (.inl 1, 2, 0), (.inr false, 2, 1), (.inr false, 0, 0)] ∧
      events (braidClosure true) =
        [(.inr true, 0, 0), (.inr true, 2, 1), (.inl 0, 2, 0), (.inl 0, 2, 0),
          (.inl 0, 2, 0), (.inr false, 2, 1), (.inr false, 0, 0)] :=
  ⟨rfl, rfl⟩

/-- The place of a piece counts the strands before it, whatever stands after it. -/
theorem events_layer (p q : List Bool) (x y ov : Bool)
    (D : TangleDiagram (p ++ [x, y] ++ q) (p ++ [y, x] ++ q))
    (hD : D.1 = [(p, cross x y ov, q)]) :
    events D = [(.inl (crossingType x y ov), p.length + q.length, p.length)] := by
  obtain ⟨ls, h⟩ := D
  subst hD
  rfl

/-- The place of a cap or a cup counts the strands before it. -/
theorem events_turning (p q : List Bool) (x : Bool) :
    (∀ D : TangleDiagram (p ++ [!x, x] ++ q) (p ++ [] ++ q), D.1 = [(p, cap x, q)] →
      events D = [(.inr true, p.length + q.length, p.length)]) ∧
    ∀ D : TangleDiagram (p ++ [] ++ q) (p ++ [x, !x] ++ q), D.1 = [(p, cup x, q)] →
      events D = [(.inr false, p.length + q.length, p.length)] := by
  constructor <;>
  · rintro ⟨ls, h⟩ hD
    subst hD
    rfl

universe w

/-- The value of straight strands is the unit. -/
theorem evaluate_nil {K : ℕ → ℕ → Sort w} (one : ∀ k, K k k)
    (conv : ∀ {a b c}, K b c → K a b → K a c) (cap : ∀ k, Fin (k + 1) → K k (k + 2))
    (cup : ∀ k, Fin (k + 1) → K (k + 2) k)
    (cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2)) (u : List Bool) :
    evaluate one conv cap cup cross (⟨[], rfl⟩ : TangleDiagram u u) = one u.length :=
  rfl

/-- **Stacking composes the values**, when the composition is associative with units: the value
of the lower diagram is applied after that of the upper one. -/
theorem evaluate_stack {K : ℕ → ℕ → Sort w} (one : ∀ k, K k k)
    (conv : ∀ {a b c}, K b c → K a b → K a c) (cap : ∀ k, Fin (k + 1) → K k (k + 2))
    (cup : ∀ k, Fin (k + 1) → K (k + 2) k)
    (cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2))
    (assoc : ∀ {a b c d} (f : K c d) (g : K b c) (h : K a b),
      conv (conv f g) h = conv f (conv g h))
    (one_conv : ∀ {a b} (f : K a b), conv (one b) f = f)
    {u m v : List Bool} (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    (T.stack T').evaluate one conv cap cup cross =
      conv (T.evaluate one conv cap cup cross) (T'.evaluate one conv cap cup cross) := by
  obtain ⟨ls, h⟩ := T
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = m := h
    exact (one_conv _).symm
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    have := ih h
    simp only [evaluate, stack] at this ⊢
    simp only [List.cons_append, pathValue, cast_eq]
    rw [this, assoc]

/-- **A stack is scanned from the top**: first the pieces of the upper diagram are met, then those
of the lower one. -/
theorem events_stack {u m v : List Bool} (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    events (T.stack T') = events T' ++ events T :=
  evaluate_stack (K := fun _ _ => List Event) _ _ _ _ _ (fun f g h => (List.append_assoc h g f).symm)
    (fun f => List.append_nil f) T T'

/-- Stacking is associative, and straight strands are its units. -/
theorem stack_category {u m n v : List Bool} (T : TangleDiagram u m) (T' : TangleDiagram m n)
    (T'' : TangleDiagram n v) :
    (T.stack T').stack T'' = T.stack (T'.stack T'') ∧
      stack (⟨[], rfl⟩ : TangleDiagram u u) T = T ∧ T.stack ⟨[], rfl⟩ = T :=
  ⟨Subtype.ext (List.append_assoc _ _ _), rfl, Subtype.ext (List.append_nil _)⟩

/-! ### Isotopy -/

/-- A layer without further straight strands is itself. -/
theorem map_whisker_nil (ls : List TangleLayer) : ls.map (Layer.whisker [] []) = ls := by
  simp [show (Layer.whisker [] [] : TangleLayer → TangleLayer) = id from
    funext fun l => by simp [Layer.whisker]]

/-- A move at the whole of a diagram is an isotopy. -/
theorem isotopic_of_move {M M' : List TangleLayer} {u v : List Bool}
    (hm : Move Bool.not PEmpty.elim PEmpty.elim M M') (h : IsTanglePath u M v)
    (h' : IsTanglePath u M' v) : TangleDiagram.Isotopic ⟨M, h⟩ ⟨M', h'⟩ :=
  .rel _ _ (.inl ⟨[], [], M, M', [], [], hm, by simp [map_whisker_nil], by simp [map_whisker_nil]⟩)

/-- The zeroth move: both zigzags are straight strands. -/
theorem isotopic_zigzag (x : Bool) :
    (∀ h h', TangleDiagram.Isotopic (u := [x]) (v := [x])
      ⟨[([], cup x, [x]), ([x], cap x, [])], h⟩ ⟨[], h'⟩) ∧
    ∀ h h', TangleDiagram.Isotopic (u := [!x]) (v := [!x])
      ⟨[([!x], cup x, []), ([], cap x, [!x])], h⟩ ⟨[], h'⟩ :=
  ⟨isotopic_of_move (Or.inr (Or.inl ⟨x, rfl, rfl⟩)),
    isotopic_of_move (Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩)))⟩

/-- The first move: a curl on either side, with a crossing of type one or two, is a straight
strand. -/
theorem isotopic_curl (x ov : Bool) :
    (∀ h h', TangleDiagram.Isotopic (u := [x]) (v := [x])
      ⟨[([x], cup x, []), ([], cross x x ov, [!x]), ([x], cap (!x), [])], h⟩ ⟨[], h'⟩) ∧
    (∀ h h', TangleDiagram.Isotopic (u := [x]) (v := [x])
      ⟨[([], cup (!x), [x]), ([!x], cross x x ov, []), ([], cap x, [x])], h⟩ ⟨[], h'⟩) ∧
    (crossingType x x ov = 0 ∨ crossingType x x ov = 1) ∧
    IsTanglePath [x] [([x], cup x, []), ([], cross x x ov, [!x]), ([x], cap (!x), [])] [x] ∧
    IsTanglePath [x] [([], cup (!x), [x]), ([!x], cross x x ov, []), ([], cap x, [x])] [x] := by
  refine ⟨fun h h' => .rel _ _ (.inr ⟨[], [], _, [], [], ⟨x, ov, .inl rfl⟩, rfl, rfl⟩),
    fun h h' => .rel _ _ (.inr ⟨[], [], _, [], [], ⟨x, ov, .inr rfl⟩, rfl, rfl⟩), ?_⟩
  cases x <;> cases ov <;>
    simp [crossingType, IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap,
      cup, cross]

/-- The closure of a braid of one crossing. -/
def figureEight (ov : Bool) : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([true], cup true, [false]), ([], cross true true ov, [false, false]),
    ([true], cap false, [false]), ([], cap false, [])], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The figure eight is a circle**: its curl, beside which another strand runs, is removed. -/
theorem isotopic_figureEight (ov : Bool) : (figureEight ov).Isotopic circle :=
  .rel _ _ (.inr ⟨[([], cup true, [])], [([], cap false, [])], _, [], [false],
    ⟨true, ov, .inl rfl⟩, rfl, rfl⟩)

/-- The second move, for crossings of types one and two in either order. -/
theorem isotopic_cross_cross (x ov : Bool) :
    (∀ h h', TangleDiagram.Isotopic (u := [x, x]) (v := [x, x])
      ⟨[([], cross x x ov, []), ([], cross x x (!ov), [])], h⟩ ⟨[], h'⟩) ∧
      crossingType x x ov ≠ crossingType x x (!ov) :=
  ⟨isotopic_of_move (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x, ov, rfl, rfl⟩)))))),
    by cases x <;> cases ov <;> decide⟩

/-- The third move, for three crossings of type two. -/
theorem isotopic_braid (x : Bool) :
    (∀ h h', TangleDiagram.Isotopic (u := [x, x, x]) (v := [x, x, x])
      ⟨[([], cross x x false, [x]), ([x], cross x x false, []), ([], cross x x false, [x])], h⟩
      ⟨[([x], cross x x false, []), ([], cross x x false, [x]), ([x], cross x x false, [])], h'⟩) ∧
      crossingType x x false = 1 :=
  ⟨isotopic_of_move (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨x, x, x, false, rfl, rfl⟩))))))), by cases x <;> rfl⟩

/-- Pieces side by side may be met in either order. -/
theorem isotopic_interchange (g g' : Piece Bool PEmpty.{1}) (m : List Bool) :
    ∀ h h', TangleDiagram.Isotopic
      (u := g.dom Bool.not PEmpty.elim ++ m ++ g'.dom Bool.not PEmpty.elim)
      (v := g.cod Bool.not PEmpty.elim ++ m ++ g'.cod Bool.not PEmpty.elim)
      ⟨[([], g, m ++ g'.dom Bool.not PEmpty.elim), (g.cod Bool.not PEmpty.elim ++ m, g', [])], h⟩
      ⟨[(g.dom Bool.not PEmpty.elim ++ m, g', []), ([], g, m ++ g'.cod Bool.not PEmpty.elim)],
        h'⟩ :=
  isotopic_of_move (Or.inl ⟨g, g', m, rfl, rfl⟩)

/-- **The pitchfork moves**: a crossing of type one below a cap is a crossing of type four below
the cap moved one place, and a crossing of type two a crossing of type three. -/
theorem isotopic_pitchfork (z ov : Bool) :
    (∀ h h', TangleDiagram.Isotopic (u := [z, z, !z]) (v := [z])
      ⟨[([], cross z z (!ov), [!z]), ([z], cap (!z), [])], h⟩
      ⟨[([z], cross z (!z) ov, []), ([], cap (!z), [z])], h'⟩) ∧
      crossingType z z (!ov) = (if ov then 1 else 0) ∧
      crossingType z (!z) ov = (if ov then 2 else 3) ∧
      IsTanglePath [z, z, !z] [([], cross z z (!ov), [!z]), ([z], cap (!z), [])] [z] ∧
      IsTanglePath [z, z, !z] [([z], cross z (!z) ov, []), ([], cap (!z), [z])] [z] := by
  refine ⟨fun h h' => Relation.EqvGen.symm _ _ (isotopic_of_move (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨z, !z, ov, by simp, by simp⟩)))) h' h), ?_⟩
  cases z <;> cases ov <;>
    simp [crossingType, IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap,
      cross]

/-- Regular isotopy is finer. -/
theorem isotopic_of_regularIsotopic {u v : List Bool} {D D' : TangleDiagram u v}
    (h : RegularIsotopic D D') : D.Isotopic D' :=
  Relation.EqvGen.mono (fun _ _ => Or.inl) D D' h

/-- Diagrams below isotopic diagrams, and above them, give isotopic diagrams. -/
theorem isotopic_stack {u m v : List Bool} {T T₁ : TangleDiagram u m}
    {T' T₁' : TangleDiagram m v} (h : T.Isotopic T₁) (h' : T'.Isotopic T₁') :
    (T.stack T').Isotopic (T₁.stack T₁') := by
  have lower : ∀ {A A₁ : TangleDiagram u m} (B : TangleDiagram m v), A.Isotopic A₁ →
      (A.stack B).Isotopic (A₁.stack B) := by
    intro A A₁ B hA
    induction hA with
    | rel A A₁ hr =>
      refine .rel _ _ (hr.imp ?_ ?_)
      · rintro ⟨P, Q, M, M', p, q, hm, e, e'⟩
        exact ⟨P, Q ++ B.1, M, M', p, q, hm, by simp [stack, e], by simp [stack, e']⟩
      · rintro ⟨P, Q, M, p, q, hm, e, e'⟩
        exact ⟨P, Q ++ B.1, M, p, q, hm, by simp [stack, e], by simp [stack, e']⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have upper : ∀ (A : TangleDiagram u m) {B B₁ : TangleDiagram m v}, B.Isotopic B₁ →
      (A.stack B).Isotopic (A.stack B₁) := by
    intro A B B₁ hB
    induction hB with
    | rel B B₁ hr =>
      refine .rel _ _ (hr.imp ?_ ?_)
      · rintro ⟨P, Q, M, M', p, q, hm, e, e'⟩
        exact ⟨A.1 ++ P, Q, M, M', p, q, hm, by simp [stack, e], by simp [stack, e']⟩
      · rintro ⟨P, Q, M, p, q, hm, e, e'⟩
        exact ⟨A.1 ++ P, Q, M, p, q, hm, by simp [stack, e], by simp [stack, e']⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact .trans _ _ _ (lower T' h) (upper T₁ h')

/-- One for a crossing and for a turning point that is named by an upward leg. -/
def weight : Piece Bool PEmpty.{1} → ZMod 2
  | .inl f => f.elim
  | .inr (.inl x) => if x then 1 else 0
  | .inr (.inr (.inl x)) => if x then 1 else 0
  | .inr (.inr (.inr _)) => 1

/-- The sum of the weights of the pieces. -/
def parity (ls : List TangleLayer) : ZMod 2 :=
  (ls.map fun l => weight l.2.1).sum

/-- The parity is additive. -/
theorem parity_append (ls ls' : List TangleLayer) :
    parity (ls ++ ls') = parity ls + parity ls' := by
  simp [parity]

/-- Straight strands at the sides do not change the parity. -/
theorem parity_whisker (p q : List Bool) (ls : List TangleLayer) :
    parity (ls.map (Layer.whisker p q)) = parity ls := by
  simp [parity, Layer.whisker, Function.comp_def]

/-- The local moves keep the parity. -/
theorem parity_eq_of_move {M M' : List TangleLayer}
    (hm : Move Bool.not PEmpty.elim PEmpty.elim M M') : parity M = parity M' := by
  rcases hm with ⟨g, g', m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ |
    ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, _⟩
  · simp [parity, add_comm]
  · cases x <;> rfl
  · cases x <;> rfl
  · cases x <;> rfl
  · cases x <;> rfl
  · rfl
  · rfl
  · exact f.elim

/-- A curl has even parity. -/
theorem parity_eq_zero_of_curl {M : List TangleLayer} (hm : IsCurl M) : parity M = 0 := by
  obtain ⟨x, o, rfl | rfl⟩ := hm <;> cases x <;> rfl

/-- **The parity is an invariant of isotopy.** -/
theorem parity_eq_of_isotopic {u v : List Bool} {D D' : TangleDiagram u v}
    (h : D.Isotopic D') : parity D.1 = parity D'.1 := by
  induction h with
  | rel A A' hr =>
    rcases hr with ⟨B, C, M, M', p, q, hm, e, e'⟩ | ⟨B, C, M, p, q, hm, e, e'⟩
    · simp only [e, e', parity_append, parity_whisker, parity_eq_of_move hm]
    · simp only [e, e', parity_append, parity_whisker, parity_eq_zero_of_curl hm, add_zero]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The circle is not isotopic to the empty diagram, nor a crossing to straight strands. -/
theorem not_isotopic :
    ¬ circle.Isotopic ⟨[], rfl⟩ ∧
      ∀ (x ov : Bool) (h : IsTanglePath [x, x] [([], cross x x ov, [])] [x, x]),
        ¬ TangleDiagram.Isotopic ⟨_, h⟩ ⟨[], rfl⟩ :=
  ⟨fun h => absurd (parity_eq_of_isotopic h) (by decide),
    fun x ov _ h => absurd (parity_eq_of_isotopic h) (show ¬(1 + 0 : ZMod 2) = 0 by decide)⟩

/-! ### Colourings with their linking weights

A colouring gives one of two colours to each strand. Its weight sums the signs of the crossings
of strands of different colours. -/

/-- Colours of a word of ends. -/
abbrev Colours : Type := List Bool

/-- The colourings of the ends that leave a piece, from those that enter it, with the weight. -/
def pieceStep : Piece Bool PEmpty.{1} → Colours → Multiset (Colours × ℤ)
  | .inr (.inl _), [a, b] => if a = b then {([], 0)} else 0
  | .inr (.inr (.inl _)), [] => ↑[(([false, false] : Colours), (0 : ℤ)), ([true, true], 0)]
  | .inr (.inr (.inr (x, y, o))), [a, b] =>
    {([b, a], if a = b then 0 else (if o then 1 else -1) * (if x = y then 1 else -1))}
  | _, _ => 0

/-- The colourings of the ends that leave a layer. -/
def layerStep (l : TangleLayer) (c : Colours) : Multiset (Colours × ℤ) :=
  (pieceStep l.2.1 ((c.drop l.1.length).take (l.2.1.dom Bool.not PEmpty.elim).length)).map
    fun s => (c.take l.1.length ++ s.1 ++
      c.drop (l.1.length + (l.2.1.dom Bool.not PEmpty.elim).length), s.2)

/-- The colourings of the top ends of a sequence of layers that extend those of the bottom
ends, with their weights. -/
def colourings : List TangleLayer → Colours → Multiset (Colours × ℤ)
  | [], c => {(c, 0)}
  | l :: ls, c =>
    (layerStep l c).bind fun s => (colourings ls s.1).map fun r => (r.1, s.2 + r.2)

/-- Colours on both sides of a segment. -/
def placeColours (a b : Colours) (s : Colours × ℤ) : Colours × ℤ := (a ++ s.1 ++ b, s.2)

/-- The colourings of a composite are composites of colourings. -/
theorem colourings_append : ∀ (A B : List TangleLayer) (c : Colours),
    colourings (A ++ B) c =
      (colourings A c).bind fun s => (colourings B s.1).map fun r => (r.1, s.2 + r.2)
  | [], B, c => by simp [colourings]
  | l :: A, B, c => by
    simp only [List.cons_append, colourings, colourings_append A B, Multiset.bind_assoc,
      Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
    simp [add_assoc]

/-- The colours that leave a piece are as many as its ends. -/
theorem length_pieceStep (g : Piece Bool PEmpty.{1}) (c : Colours) {s : Colours × ℤ}
    (hs : s ∈ pieceStep g c) : s.1.length = (g.cod Bool.not PEmpty.elim).length := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, c⟩⟩⟩ <;>
      simp [pieceStep, Piece.cod] at hs ⊢
  · split_ifs at hs <;> simp_all
  · rcases hs with rfl | rfl <;> rfl
  · subst hs
    rfl

/-- A layer at its place. -/
theorem layerStep_eq (l : TangleLayer) (a m b : Colours) (ha : a.length = l.1.length)
    (hm : m.length = (l.2.1.dom Bool.not PEmpty.elim).length) :
    layerStep l (a ++ m ++ b) = (pieceStep l.2.1 m).map (placeColours a b) := by
  simp [layerStep, ← ha, ← hm, List.drop_append, List.drop_of_length_le,
    funext fun s => show placeColours a b s = (a ++ s.1 ++ b, s.2) from rfl]

/-- Straight strands at the sides keep their colours. -/
theorem layerStep_whisker (l : TangleLayer) (p q : List Bool) (a c b : Colours)
    (ha : a.length = p.length) (hc : c.length = (l.dom Bool.not PEmpty.elim).length) :
    layerStep (Layer.whisker p q l) (a ++ c ++ b) = (layerStep l c).map (placeColours a b) := by
  obtain ⟨p', g, q'⟩ := l
  simp only [Layer.dom, List.length_append] at hc
  obtain ⟨c₁, c₂, rfl, h₁⟩ : ∃ c₁ c₂, c = c₁ ++ c₂ ∧ c₁.length = p'.length :=
    ⟨c.take p'.length, c.drop p'.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨c₂, c₃, rfl, h₂⟩ : ∃ d₁ d₂, c₂ = d₁ ++ d₂ ∧
      d₁.length = (g.dom Bool.not PEmpty.elim).length :=
    ⟨c₂.take (g.dom Bool.not PEmpty.elim).length, c₂.drop (g.dom Bool.not PEmpty.elim).length,
      (List.take_append_drop _ _).symm, by simp at hc ⊢; omega⟩
  rw [show a ++ (c₁ ++ (c₂ ++ c₃)) ++ b = (a ++ c₁) ++ c₂ ++ (c₃ ++ b) by simp,
    layerStep_eq _ _ _ _ (by simp [Layer.whisker, ha, h₁]) (by simp [Layer.whisker, h₂]),
    show c₁ ++ (c₂ ++ c₃) = c₁ ++ c₂ ++ c₃ by simp, layerStep_eq _ _ _ _ h₁ h₂,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun s _ => by simp [placeColours]

/-- The colours that leave a layer are as many as its ends. -/
theorem length_layerStep (l : TangleLayer) (c : Colours)
    (hc : c.length = (l.dom Bool.not PEmpty.elim).length) {s : Colours × ℤ}
    (hs : s ∈ layerStep l c) : s.1.length = (l.cod Bool.not PEmpty.elim).length := by
  simp only [layerStep, Multiset.mem_map] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have := length_pieceStep _ _ hr
  simp only [Layer.dom, List.length_append] at hc
  simp [Layer.cod, this]
  omega

/-- Straight strands at the sides of a sequence of layers keep their colours. -/
theorem colourings_whisker : ∀ {u v : List Bool} (M : List TangleLayer) (p q : List Bool)
    (a c b : Colours), IsTanglePath u M v → a.length = p.length → c.length = u.length →
    colourings (M.map (Layer.whisker p q)) (a ++ c ++ b) =
      (colourings M c).map (placeColours a b)
  | _, _, [], p, q, a, c, b, _, _, _ => by simp [colourings, placeColours]
  | u, v, l :: M, p, q, a, c, b, h, ha, hc => by
    have hc' : c.length = (l.dom Bool.not PEmpty.elim).length := by rw [hc, h.1]
    simp only [List.map_cons, colourings, layerStep_whisker l p q a c b ha hc',
      Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun s hs => ?_
    simp only [placeColours]
    rw [colourings_whisker M p q a s.1 b h.2 ha (length_layerStep l c hc' hs)]
    simp [Multiset.map_map, Function.comp_def, placeColours]

/-- The colourings of two pieces one after the other at the whole of a word. -/
theorem colourings_pair (l l' : TangleLayer) (c : Colours) :
    colourings [l, l'] c =
      (layerStep l c).bind fun s => (layerStep l' s.1).map fun r => (r.1, s.2 + r.2) := by
  have hb : ∀ t : Multiset (Colours × ℤ), (t.bind fun s => {s}) = t := fun t => by
    simpa using Multiset.bind_singleton (s := t) (f := fun s => s)
  simp [colourings, hb]

/-- The local moves and the curls keep the colourings. -/
theorem colourings_eq_of_move {M M' : List TangleLayer}
    (hm : Move Bool.not PEmpty.elim PEmpty.elim M M' ∨ IsCurl M ∧ M' = []) :
    M ≠ [] ∧ ∃ s t, IsTanglePath s M t ∧ IsTanglePath s M' t ∧
      ∀ c : Colours, c.length = s.length → colourings M c = colourings M' c := by
  rcases hm with hm | ⟨⟨x, o, rfl | rfl⟩, rfl⟩
  · rcases hm with ⟨g, g', m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ |
      ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, _⟩
    · refine ⟨by simp, g.dom Bool.not PEmpty.elim ++ m ++ g'.dom Bool.not PEmpty.elim,
        g.cod Bool.not PEmpty.elim ++ m ++ g'.cod Bool.not PEmpty.elim,
        by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod],
        by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod], fun c hc => ?_⟩
      simp only [List.length_append] at hc
      obtain ⟨a, c, rfl, h₁⟩ : ∃ a b, c = a ++ b ∧
          a.length = (g.dom Bool.not PEmpty.elim).length :=
        ⟨c.take (g.dom Bool.not PEmpty.elim).length, c.drop (g.dom Bool.not PEmpty.elim).length,
          (List.take_append_drop _ _).symm, by simp; omega⟩
      simp only [List.length_append] at hc
      obtain ⟨k, b, rfl, h₂⟩ : ∃ k b, c = k ++ b ∧ k.length = m.length :=
        ⟨c.take m.length, c.drop m.length, (List.take_append_drop _ _).symm, by simp; omega⟩
      simp only [List.length_append] at hc
      have h₃ : b.length = (g'.dom Bool.not PEmpty.elim).length := by omega
      rw [colourings_pair, colourings_pair,
        show a ++ (k ++ b) = ([] : Colours) ++ a ++ (k ++ b) by simp,
        layerStep_eq _ _ _ _ (by simp) h₁,
        show ([] : Colours) ++ a ++ (k ++ b) = (a ++ k) ++ b ++ ([] : Colours) by simp,
        layerStep_eq _ _ _ _ (by simp [h₁, h₂]) h₃, Multiset.bind_map, Multiset.bind_map]
      calc
        _ = (pieceStep g a).bind fun s => (pieceStep g' b).map fun r =>
            (s.1 ++ k ++ r.1, s.2 + r.2) := Multiset.bind_congr fun s hs => by
          rw [show (placeColours [] (k ++ b) s).1 = (s.1 ++ k) ++ b ++ ([] : Colours) by
            simp [placeColours], layerStep_eq _ _ _ _
            (by simp [length_pieceStep g a hs, h₂]) h₃]
          simp [Multiset.map_map, placeColours]
        _ = (pieceStep g' b).bind fun r => (pieceStep g a).map fun s =>
            (s.1 ++ k ++ r.1, s.2 + r.2) := Multiset.bind_map_comm _ _
        _ = _ := Multiset.bind_congr fun r _ => by
          rw [show (placeColours (a ++ k) [] r).1 = ([] : Colours) ++ a ++ (k ++ r.1) by
            simp [placeColours], layerStep_eq _ _ _ _ (by simp) h₁]
          simp [Multiset.map_map, Function.comp_def, placeColours, add_comm]
    · refine ⟨by simp, [x], [x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom,
        Piece.cod, cup, cap], rfl, ?_⟩
      intro c hc
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
      cases a <;> rfl
    · refine ⟨by simp, [!x], [!x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom,
        Piece.cod, cup, cap], rfl, ?_⟩
      intro c hc
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
      cases a <;> rfl
    · refine ⟨by simp, [!x, z, x], [z], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cap], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cap], ?_⟩
      intro c hc
      obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 hc
      cases z <;> cases x <;> cases o <;> cases a <;> cases b <;> cases e <;> decide
    · refine ⟨by simp, [z], [x, z, !x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cup], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross, cup], ?_⟩
      intro c hc
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
      cases z <;> cases x <;> cases o <;> cases a <;> decide
    · refine ⟨by simp, [x, y], [x, y], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross], rfl, ?_⟩
      intro c hc
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hc
      cases x <;> cases y <;> cases o <;> cases a <;> cases b <;> decide
    · refine ⟨by simp, [x, y, z], [z, y, x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, cross], ?_⟩
      intro c hc
      obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 hc
      cases x <;> cases y <;> cases z <;> cases o <;> cases a <;> cases b <;> cases e <;> decide
    · exact f.elim
  all_goals
    refine ⟨by simp, [x], [x], by simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom,
      Piece.cod, cup, cap, cross], rfl, ?_⟩
    intro c hc
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
    cases x <;> cases o <;> cases a <;> decide

/-- A move inside a diagram keeps the colourings. -/
theorem colourings_eq_inside {u v : List Bool} {B C M M' : List TangleLayer} {p q : List Bool}
    (h : IsTanglePath u (B ++ M.map (Layer.whisker p q) ++ C) v)
    (hm : Move Bool.not PEmpty.elim PEmpty.elim M M' ∨ IsCurl M ∧ M' = [])
    (c : Colours) (hc : c.length = u.length) :
    colourings (B ++ M.map (Layer.whisker p q) ++ C) c =
      colourings (B ++ M'.map (Layer.whisker p q) ++ C) c := by
  obtain ⟨hne, s, t, hs, ht, key⟩ := colourings_eq_of_move hm
  obtain ⟨w, hw, -⟩ := (RegularIsotopySanity.isPath_append Bool.not PEmpty.elim PEmpty.elim).1 h
  obtain ⟨r, hB, hM⟩ :=
    (RegularIsotopySanity.isPath_append Bool.not PEmpty.elim PEmpty.elim).1 hw
  have hr : r = p ++ s ++ q := by
    cases M with
    | nil => exact absurd rfl hne
    | cons l M =>
      exact hM.1.trans (RegularIsotopySanity.isPath_map_whisker Bool.not PEmpty.elim PEmpty.elim
        p q hs).1.symm
  subst hr
  rw [List.append_assoc, List.append_assoc, colourings_append, colourings_append]
  refine Multiset.bind_congr fun z hz => ?_
  have hlen : z.1.length = p.length + s.length + q.length := by
    have aux : ∀ (ls : List TangleLayer) (u v : List Bool) (c : Colours) (z : Colours × ℤ),
        IsTanglePath u ls v → c.length = u.length → z ∈ colourings ls c →
        z.1.length = v.length := by
      intro ls
      induction ls with
      | nil =>
        intro u v c z h hc hz
        obtain rfl : u = v := h
        simp [colourings] at hz
        simp [hz, hc]
      | cons l ls ih =>
        intro u v c z h hc hz
        obtain ⟨rfl, h⟩ := h
        simp only [colourings, Multiset.mem_bind, Multiset.mem_map] at hz
        obtain ⟨y, hy, r, hr, rfl⟩ := hz
        exact (ih _ _ _ r h (length_layerStep l c hc hy) hr :)
    simpa [Nat.add_assoc] using aux B u _ c z hB hc hz
  obtain ⟨a, m, b, e, ha, hm'⟩ : ∃ a m b, z.1 = a ++ m ++ b ∧ a.length = p.length ∧
      m.length = s.length :=
    ⟨z.1.take p.length, (z.1.drop p.length).take s.length, (z.1.drop p.length).drop s.length,
      by simp, by simp; omega, by simp; omega⟩
  rw [e, colourings_append, colourings_append, colourings_whisker M p q a m b hs ha hm',
    colourings_whisker M' p q a m b ht ha hm', key m hm']

/-- **The colourings with their weights are invariants of isotopy.** -/
theorem colourings_eq_of_isotopic {u v : List Bool} {D D' : TangleDiagram u v}
    (h : D.Isotopic D') (c : Colours) (hc : c.length = u.length) :
    colourings D.1 c = colourings D'.1 c := by
  induction h with
  | rel A A' hr =>
    rcases hr with ⟨B, C, M, M', p, q, hm, e, e'⟩ | ⟨B, C, M, p, q, hm, e, e'⟩
    · rw [e, e']
      exact colourings_eq_inside (e ▸ A.2) (.inl hm) c hc
    · rw [e, e']
      simpa using colourings_eq_inside (M' := []) (e ▸ A.2) (.inr ⟨hm, rfl⟩) c hc
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The closure of a braid of two equal crossings. -/
def hopf (ov : Bool) : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([true], cup true, [false]),
    ([], cross true true ov, [false, false]), ([], cross true true ov, [false, false]),
    ([true], cap false, [false]), ([], cap false, [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two circles, one inside the other. -/
def twoCircles : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([true], cup true, [false]), ([true], cap false, [false]),
    ([], cap false, [])], rfl, rfl, rfl, rfl, rfl⟩

/-- **Isotopy sees linking**: a crossing is not isotopic to the opposite crossing, and the Hopf
links are isotopic neither to each other nor to two circles. -/
theorem not_isotopic_linking :
    (∀ h h', ¬ TangleDiagram.Isotopic (u := [true, true]) (v := [true, true])
      ⟨[([], cross true true false, [])], h⟩ ⟨[([], cross true true true, [])], h'⟩) ∧
      ¬ (hopf true).Isotopic (hopf false) ∧ ∀ ov, ¬ (hopf ov).Isotopic twoCircles :=
  ⟨fun _ _ h => absurd (colourings_eq_of_isotopic h [false, true] rfl)
      (show ¬ colourings [([], cross true true false, [])] [false, true] =
        colourings [([], cross true true true, [])] [false, true] by decide),
    fun h => absurd (colourings_eq_of_isotopic h [] rfl) (by decide +kernel),
    fun ov h => absurd (colourings_eq_of_isotopic h [] rfl)
      (by cases ov <;> decide +kernel)⟩

/-- The crossing of two upward strands in which the strand from the lower left passes over when
`ov` is true. -/
def crossing (ov : Bool) : TangleDiagram [true, true] [true, true] :=
  ⟨[([], cross true true ov, [])], rfl, rfl⟩

/-- **Opposite crossings are inverse to one another for stacking, and no crossing is its own
inverse**: two equal crossings are a full twist. -/
theorem isotopic_stack_crossing (ov : Bool) :
    ((crossing ov).stack (crossing (!ov))).Isotopic ⟨[], rfl⟩ ∧
      ¬ ((crossing ov).stack (crossing ov)).Isotopic ⟨[], rfl⟩ :=
  ⟨(isotopic_cross_cross true ov).1 _ _,
    fun h => absurd (colourings_eq_of_isotopic h [false, true] rfl) (by cases ov <;> decide)⟩

/-- **The second diagram of a stack is the upper one**: with a crossing of type one below a
crossing of type two, the scan from the top meets type two first. -/
theorem events_stack_crossing :
    events ((crossing true).stack (crossing false)) = [(.inl 1, 0, 0), (.inl 0, 0, 0)] :=
  rfl

/-! ### Rows -/

/-- Rows that fit make a sliced diagram. -/
theorem isSliced_append : ∀ {w w' : List (List Elementary)} {b m t : ℕ},
    IsSliced w m t → IsSliced w' b m → IsSliced (w ++ w') b t := by
  intro w
  induction w with
  | nil => intro w' b m t h h'; exact h ▸ h'
  | cons s w ih => intro w' b m t h h'; exact ⟨h.1, ih h.2 h'⟩

/-- **The rows of a diagram are a sliced diagram with the same ends.** -/
theorem isSliced_toSliced {u v : List Bool} (D : TangleDiagram u v) :
    IsSliced D.toSliced u.length v.length := by
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil => exact congrArg List.length (h : u = v)
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    simp only [toSliced, List.map_cons, List.reverse_cons] at ih ⊢
    refine isSliced_append (ih h) ⟨?_, ?_⟩
    all_goals
      rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
      · exact f.elim
      all_goals
        simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
          IsSliced, show ∀ b, Elementary.id.ends b = 1 from fun _ => rfl,
          show Elementary.max.ends true = 0 from rfl, show Elementary.max.ends false = 2 from rfl,
          show Elementary.min.ends true = 0 + 2 from rfl,
          show Elementary.min.ends false = 0 from rfl,
          show ∀ (o b : Bool), (if o then Elementary.crossPos else Elementary.crossNeg).ends b = 2 from
            fun o _ => by cases o <;> rfl]
      all_goals omega

/-- One more row below an oriented word. -/
theorem isOrientation_append : ∀ {w : List (List Elementary)} {o : List (List Bool)}
    {s : List Elementary} {t b : List Bool}, Sliced.IsOrientation w o → o.getLast? = some t →
      Sliced.orientedRow s t b = true → Sliced.IsOrientation (w ++ [s]) (o ++ [b]) := by
  intro w
  induction w with
  | nil =>
    intro o s t b h ht hr
    match o, h with
    | [a], _ =>
      obtain rfl : a = t := by simpa using ht
      exact ⟨hr, trivial⟩
  | cons r w ih =>
    intro o s t b h ht hr
    match o, h with
    | a :: c :: o, h => exact ⟨h.1, ih h.2 (by simpa using ht) hr⟩

/-- Straight strands are directed alike at both ends. -/
theorem orientedRow_replicate : ∀ q : List Bool,
    Sliced.orientedRow (List.replicate q.length .id) q q = true
  | [] => rfl
  | a :: q => by
    simpa [List.replicate_succ, Sliced.orientedRow] using orientedRow_replicate q

/-- The row of a layer is directed by the words of the layer. -/
theorem orientedRow_layerRow (l : TangleLayer) :
    Sliced.orientedRow (layerRow l) (l.cod Bool.not PEmpty.elim)
      (l.dom Bool.not PEmpty.elim) = true := by
  obtain ⟨p, g, q⟩ := l
  induction p with
  | cons a p ih =>
    simpa [layerRow, List.replicate_succ, Layer.dom, Layer.cod, Sliced.orientedRow] using ih
  | nil =>
    rcases g with f | x | x | ⟨x, y, o⟩
    · exact f.elim
    · cases x <;> simp [layerRow, elementaryPiece, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Sliced.orientedRow, orientedRow_replicate]
    · cases x <;> simp [layerRow, elementaryPiece, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Sliced.orientedRow, orientedRow_replicate]
    · cases o <;> simp [layerRow, elementaryPiece, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Sliced.orientedRow, orientedRow_replicate]

/-- The last word of the lines is that of the bottom ends. -/
theorem lineDirections_getLast {u v : List Bool} (D : TangleDiagram u v) :
    D.lineDirections.getLast? = some u := by
  simp [lineDirections]

/-- **The directions on the lines orient the rows.** -/
theorem isOrientation_lineDirections {u v : List Bool} (D : TangleDiagram u v) :
    Sliced.IsOrientation D.toSliced D.lineDirections := by
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil => trivial
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    have := ih h
    simp only [toSliced, lineDirections, List.map_cons, List.reverse_cons] at this ⊢
    exact isOrientation_append this (by simp) (orientedRow_layerRow l)

/-! ### Links -/

/-- The circle is a diagram of the unknot. -/
theorem isDiagramOf_circle : circle.IsDiagramOf Knot.unknot := by
  have h0 : (Sliced.toPD circle.toSliced).numCrossings = 0 := by decide
  have h1 : (Sliced.toPD circle.toSliced).loops = 1 := by decide
  have key : ∀ P : PD, P.numCrossings = 0 → P.loops = 1 →
      ∃ o : P.Orientation, P.IsDiagramOf o Knot.unknot := by
    intro P hc hl
    let o : P.Orientation :=
      ⟨fun _ => true, fun d => absurd d.1.isLt (by omega), fun d => absurd d.1.isLt (by omega),
        fun _ => true⟩
    exact ⟨o, (PD.presents_of_numCrossings_eq_zero _ o Diagram.Example.roundPlane hc hl
      Diagram.Example.roundPlane_crossings).isDiagramOf
      Diagram.Example.roundPlane_isProjectionOf_unknot⟩
  obtain ⟨o, ho⟩ := key _ h0 h1
  exact ⟨o, fun c => absurd c.isLt (by omega), ho⟩

/-- The circle is no diagram of the left-handed trefoil. -/
theorem not_isDiagramOf_circle : ¬ circle.IsDiagramOf Knot.leftTrefoil := by
  rintro ⟨o, -, h⟩
  exact absurd (PD.PresentsSanity.three_le_numCrossings_of_isDiagramOf_leftTrefoil _ o h)
    (by decide)

/-- The rows and the lines of the trefoils are those of the standard sliced trefoils. -/
theorem toSliced_braidClosure :
    (braidClosure false).toSliced = Sliced.Example.trefoilNeg ∧
      (braidClosure true).toSliced = Sliced.Example.trefoil ∧
      (braidClosure false).lineDirections = Sliced.Example.trefoilUp ∧
      (braidClosure true).lineDirections = Sliced.Example.trefoilUp :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A code that is the standard one, with the standard directions, is a diagram of its knot. -/
theorem exists_orientation {P Q : PD} (hPQ : P = Q) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (oQ : Q.Orientation) (hQ : Q.IsDiagramOf oQ L) (f : ℕ → ℕ → Bool)
    (hf : ∀ (c : Q.Crossing) (i : ZMod 4), oQ.out (c, i) = f c.val i.val) :
    ∃ o : P.Orientation, (∀ c i, o.out (c, i) = f c.val i.val) ∧ P.IsDiagramOf o L := by
  subst hPQ
  exact ⟨oQ, hf, hQ⟩

/-- **The closure of three crossings of the type `#2` (the value `1`) is the left-handed
trefoil.** -/
theorem isDiagramOf_leftTrefoil : (braidClosure false).IsDiagramOf Knot.leftTrefoil := by
  have e := toSliced_braidClosure.1
  have hP : Sliced.toPD (braidClosure false).toSliced = Diagram.Example.trefoilLeft := by
    rw [e]
    exact Sliced.toPD_trefoilNeg.1
  exact exists_orientation hP _ _ PD.PresentsSanity.isDiagramOf_leftTrefoil
    (fun c i => !Sliced.along (braidClosure false).lineDirections
      ((Sliced.dartEnds (braidClosure false).toSliced).getD (4 * c + i) (0, false, 0)))
    (by decide +kernel)

/-- **The closure of three crossings of the type `#1` (the value `0`) is the right-handed
trefoil**, and not the left-handed one. -/
theorem isDiagramOf_rightTrefoil :
    (braidClosure true).IsDiagramOf Knot.rightTrefoil ∧
      ¬ (braidClosure true).IsDiagramOf Knot.leftTrefoil := by
  have e := toSliced_braidClosure.2.1
  have hP : Sliced.toPD (braidClosure true).toSliced = Diagram.Example.trefoilRight := by
    rw [e]
    exact Sliced.toPD_trefoil
  obtain ⟨o, ho, h⟩ := exists_orientation hP _ _ PD.PresentsSanity.isDiagramOf_rightTrefoil.1
    (fun c i => !Sliced.along (braidClosure true).lineDirections
      ((Sliced.dartEnds (braidClosure true).toSliced).getD (4 * c + i) (0, false, 0)))
    (by decide +kernel)
  refine ⟨⟨o, ho, h⟩, ?_⟩
  rintro ⟨o', ho', h'⟩
  have hout : o'.out = o.out := funext fun d => (ho' d.1 d.2).trans (ho d.1 d.2).symm
  have hl : (Sliced.toPD (braidClosure true).toSliced).loops = 0 := by
    rw [hP]
    rfl
  obtain rfl : o' = o := by
    cases o'
    cases o
    subst hout
    congr 1
    funext i
    exact (Fin.cast hl i).elim0
  exact (PD.PresentsSanity.not_isDiagramOf_leftTrefoil_and_rightTrefoil _ o').1 ⟨h', h⟩

/-- The closure of two negative crossings of the braid, with the inner circle turned round: the
crossings become positive. -/
def hopfMixed : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([true], cup false, [false]),
    ([], cross true false false, [true, false]), ([], cross false true false, [true, false]),
    ([true], cap true, [false]), ([], cap false, [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two Hopf link diagrams draw links. -/
theorem exists_isDiagramOf_hopf :
    (∃ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (hopf false).IsDiagramOf L) ∧
      ∃ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        hopfMixed.IsDiagramOf L := by
  have e : (hopf false).toSliced = Sliced.Example.hopfNeg := rfl
  have e' : hopfMixed.toSliced = Sliced.Example.hopfNeg := rfl
  constructor
  · obtain ⟨n, L, hL⟩ :=
      PD.exists_isDiagramOf Diagram.Example.hopf Diagram.Example.hopfOrientationNeg
    exact ⟨n, L, exists_orientation (by rw [e]; exact Sliced.toPD_hopfNeg) L _ hL
      (fun c i => !Sliced.along (hopf false).lineDirections
        ((Sliced.dartEnds (hopf false).toSliced).getD (4 * c + i) (0, false, 0)))
      (by decide +kernel)⟩
  · let oMixed : Diagram.Example.hopf.Orientation :=
      ⟨fun d => !Diagram.Example.hopfOrientation.out d, by decide, by decide, fun i => i.elim0⟩
    obtain ⟨n, L, hL⟩ := PD.exists_isDiagramOf Diagram.Example.hopf oMixed
    exact ⟨n, L, exists_orientation (by rw [e']; exact Sliced.toPD_hopfNeg) L _ hL
      (fun c i => !Sliced.along hopfMixed.lineDirections
        ((Sliced.dartEnds hopfMixed.toSliced).getD (4 * c + i) (0, false, 0)))
      (by decide +kernel)⟩

/-- A code without circles has one orientation with given directions of its darts. -/
theorem isDiagramOf_of_out {P Q : PD} (hPQ : P = Q) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (oQ : Q.Orientation) (f : ℕ → ℕ → Bool)
    (hf : ∀ (c : Q.Crossing) (i : ZMod 4), oQ.out (c, i) = f c.val i.val) (hl : Q.loops = 0)
    {o : P.Orientation} (ho : ∀ c i, o.out (c, i) = f c.val i.val) (h : P.IsDiagramOf o L) :
    Q.IsDiagramOf oQ L := by
  subst hPQ
  have hout : o.out = oQ.out := funext fun d => (ho d.1 d.2).trans (hf d.1 d.2).symm
  obtain rfl : o = oQ := by
    cases o
    cases oQ
    subst hout
    congr 1
    funext i
    exact (Fin.cast hl i).elim0
  exact h

/-- **The directions of the strands count**: the two Hopf link diagrams with the same picture and
one circle turned round draw no common link. -/
theorem not_isDiagramOf_hopf_both {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ¬ ((hopf false).IsDiagramOf L ∧ hopfMixed.IsDiagramOf L) := by
  rintro ⟨⟨o, ho, h⟩, o', ho', h'⟩
  have e : (hopf false).toSliced = Sliced.Example.hopfNeg := rfl
  have e' : hopfMixed.toSliced = Sliced.Example.hopfNeg := rfl
  have g := isDiagramOf_of_out (by rw [e]; exact Sliced.toPD_hopfNeg) L
    Diagram.Example.hopfOrientationNeg
    (fun c i => !Sliced.along (hopf false).lineDirections
      ((Sliced.dartEnds (hopf false).toSliced).getD (4 * c + i) (0, false, 0)))
    (by decide +kernel) rfl ho h
  let oMixed : Diagram.Example.hopf.Orientation :=
    ⟨fun d => !Diagram.Example.hopfOrientation.out d, by decide, by decide, fun i => i.elim0⟩
  have g' := isDiagramOf_of_out (by rw [e']; exact Sliced.toPD_hopfNeg) L oMixed
    (fun c i => !Sliced.along hopfMixed.lineDirections
      ((Sliced.dartEnds hopfMixed.toSliced).getD (4 * c + i) (0, false, 0)))
    (by decide +kernel) rfl ho' h'
  have hj := PD.PresentsSanity.jones_eq_of_isDiagramOf _ _ _ _ L L g g'
    (Knot.Link.IsotopicB.refl _)
  have hw : Diagram.Example.hopf.writhe oMixed = 2 := by decide
  rcases LinkPoly.JonesSanity.jones_hopf oMixed with hp | hp
  · rw [LinkPoly.JonesSanity.jones_hopfNegative.2, hp.2] at hj
    have hc := congrArg (fun p =>
      LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) (⟨2, 51, by decide, by decide⟩ : (ZMod 101)ˣ) p) hj
    simp only [map_sub, map_neg, LaurentPolynomial.eval₂_T] at hc
    revert hc
    decide
  · omega

/-! ### The linear maps of a tangle

The source also scans a diagram with the linear maps of caps, cups and crossings between the tensor
powers of a plane.  The result is the Reshetikhin–Turaev invariant `ψ`. -/

open FurtherNotions.TangleMaps

variable {F : Type} [Field F] {q : F}

variable (q) in
/-- The linear map `ψ(D)`, from the tensor power of the top ends to that of the bottom ends. -/
def psi {u v : List Bool} (D : TangleDiagram u v) : Power F v.length →ₗ[F] Power F u.length :=
  D.evaluate (K := fun a b => Power F a →ₗ[F] Power F b) (fun _ => LinearMap.id)
    (fun f g => f ∘ₗ g) (capMap q) (cupMap q) (crossMap q)

/-- A linear map at renamed numbers of factors. -/
theorem cast_apply {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (φ : Power F a →ₗ[F] Power F b)
    (t : Power F a') (w : Word b') :
    cast (congrArg₂ (fun a b => Power F a →ₗ[F] Power F b) ha hb) φ t w =
      φ (fun s => t ⟨s.1, s.2.trans ha⟩) ⟨w.1, w.2.trans hb.symm⟩ := by
  subst ha hb
  rfl

/-- The map of a layer is its operator on functions of words. -/
theorem layerValue_apply (l : TangleLayer) (f : List Bool → F)
    (w : Word (l.dom opposite PEmpty.elim).length) :
    layerValue (K := fun a b => Power F a →ₗ[F] Power F b) (capMap q) (cupMap q) (crossMap q) l
      (fun s => f s.1) w = layerOp q l f w.1 := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨a, m, b, rfl, ha, hm⟩ : ∃ a m b, w = a ++ m ++ b ∧ a.length = l.1.length ∧
      m.length = (l.2.1.dom Bool.not PEmpty.elim).length := by
    have hw : w.length = l.1.length + ((l.2.1.dom Bool.not PEmpty.elim).length + l.2.2.length) := by
      simpa [Layer.dom] using hw
    exact ⟨w.take l.1.length, (w.drop l.1.length).take (l.2.1.dom Bool.not PEmpty.elim).length,
      (w.drop l.1.length).drop (l.2.1.dom Bool.not PEmpty.elim).length, by simp, by simp; omega,
      by simp; omega⟩
  refine Eq.trans ?_ (layerOp_eq q l f a m b ha hm).symm
  rcases l with ⟨p, g | x | x | ⟨x, y, o⟩, r⟩
  · exact g.elim
  · obtain ⟨c, d, rfl⟩ := List.length_eq_two.1 hm
    refine (cast_apply (length_append_nil p r).symm (length_append_pair p r (!x) x).symm _ _
      _).trans ?_
    simp [capMap, Word.erase, pieceOp, ← show a.length = p.length from ha]
  · obtain rfl := List.length_eq_zero_iff.1 hm
    refine (cast_apply (length_append_pair p r x (!x)).symm (length_append_nil p r).symm _ _
      _).trans ?_
    simp [cupMap, Word.insert, pieceOp, cupForm, ← show a.length = p.length from ha]
  · obtain ⟨c, d, rfl⟩ := List.length_eq_two.1 hm
    refine (cast_apply (length_append_pair p r y x).symm (length_append_pair p r x y).symm _ _
      _).trans ?_
    cases x <;> cases y <;> cases o <;>
      simp [crossMap, crossingType, capMap, cupMap, Word.erase, Word.insert, pieceOp, cupForm,
        scale, ← show a.length = p.length from ha] <;> ring

/-- The map of a diagram is the operator of its layers. -/
theorem psi_apply {u v : List Bool} (D : TangleDiagram u v) (f : List Bool → F)
    (w : Word u.length) : psi q D (fun s => f s.1) w = pathOp q D.1 f w.1 := by
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = v := h
    rfl
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    refine Eq.trans ?_ (layerValue_apply l (pathOp q ls f) w)
    rw [← show psi q ⟨ls, h⟩ (fun s => f s.1) = fun s => pathOp q ls f s.1 from
      funext fun w => ih w h]
    rfl

/-- **The linear map of a tangle does not depend on its diagram.** -/
theorem psi_eq_of_isotopic (hq : q ≠ 0) {u v : List Bool} {D D' : TangleDiagram u v}
    (h : D.Isotopic D') : psi q D = psi q D' := by
  suffices key : ∀ f c, c.length = u.length → pathOp q D.1 f c = pathOp q D'.1 f c by
    refine LinearMap.ext fun t => funext fun w => ?_
    obtain ⟨f, rfl⟩ : ∃ f : List Bool → F, t = fun s => f s.1 :=
      ⟨fun s => if hs : s.length = v.length then t ⟨s, hs⟩ else 0, funext fun s => by simp [s.2]⟩
    rw [psi_apply, psi_apply, key f _ w.2]
  have inside : ∀ {B C M M' : List TangleLayer} {p r s t : List Bool} (f : List Bool → F)
      (c : List Bool), c.length = u.length →
      IsTanglePath u (B ++ M.map (Layer.whisker p r) ++ C) v → M ≠ [] → IsTanglePath s M t →
      IsTanglePath s M' t →
      (∀ (f : List Bool → F) (c : List Bool), c.length = s.length →
        pathOp q M f c = pathOp q M' f c) →
      pathOp q (B ++ M.map (Layer.whisker p r) ++ C) f c =
        pathOp q (B ++ M'.map (Layer.whisker p r) ++ C) f c := by
    intro B C M M' p r s t f c hc h hne hs ht hM
    obtain ⟨w, hw, -⟩ := (RegularIsotopySanity.isPath_append Bool.not PEmpty.elim PEmpty.elim).1 h
    obtain ⟨n, hB, hM'⟩ :=
      (RegularIsotopySanity.isPath_append Bool.not PEmpty.elim PEmpty.elim).1 hw
    obtain rfl : n = p ++ s ++ r := by
      cases M with
      | nil => exact absurd rfl hne
      | cons l M =>
        exact hM'.1.trans (RegularIsotopySanity.isPath_map_whisker Bool.not PEmpty.elim PEmpty.elim
          p r hs).1.symm
    simp only [List.append_assoc, pathOp_append]
    refine pathOp_congr q hB (fun w hw => ?_) hc
    simp only [List.length_append] at hw
    obtain ⟨a, m, b, rfl, ha, hm'⟩ : ∃ a m b, w = a ++ m ++ b ∧ a.length = p.length ∧
        m.length = s.length :=
      ⟨w.take p.length, (w.drop p.length).take s.length, (w.drop p.length).drop s.length,
        by simp, by simp; omega, by simp; omega⟩
    rw [pathOp_whisker q p r _ a m b hs ha hm', pathOp_whisker q p r _ a m b ht ha hm', hM _ m hm']
  induction h with
  | rel A A' hr =>
    intro f c hc
    rcases hr with ⟨B, C, M, M', p, r, hm, e, e'⟩ | ⟨B, C, M, p, r, hm, e, e'⟩
    · obtain ⟨hne, s, t, hs, ht⟩ := RegularIsotopySanity.exists_isPath_of_move _ _ _ hm
      rw [e, e']
      exact inside f c hc (e ▸ A.2) hne hs ht (pathOp_eq_of_move hq hm hs)
    · obtain ⟨x, o, hx⟩ := hm
      obtain ⟨-, -, -, h₁, h₂⟩ := isotopic_curl x o
      rw [e, e']
      rcases hx with rfl | rfl
      · simpa using inside (M' := []) f c hc (e ▸ A.2) (by simp) h₁ rfl fun f c hc => by
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
          exact (pathOp_curl hq x o a f).1
      · simpa using inside (M' := []) f c hc (e ▸ A.2) (by simp) h₂ rfl fun f c hc => by
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
          exact (pathOp_curl hq x o a f).2
  | refl => exact fun _ _ _ => rfl
  | symm _ _ _ ih => exact fun f c hc => (ih f c hc).symm
  | trans _ _ _ _ _ ih ih' => exact fun f c hc => (ih f c hc).trans (ih' f c hc)

/-- **The map of a composite is the composite of the maps.** -/
theorem psi_stack {u m v : List Bool} (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    psi q (T.stack T') = psi q T ∘ₗ psi q T' :=
  evaluate_stack (K := fun a b => Power F a →ₗ[F] Power F b) _ _ _ _ _ (fun _ _ _ => rfl)
    (fun _ => rfl) T T'

variable (q) in
/-- The number `ψ(D)(1)` of a diagram without ends. -/
def psiOne (D : TangleDiagram [] []) : F := psi q D (fun _ => 1) ⟨[], rfl⟩

/-- The number of the circle. -/
theorem psiOne_circle : psiOne q circle = -(q + q⁻¹) := by
  rw [psiOne, psi_apply circle fun _ => 1]
  simp only [circle, pathOp, List.foldr, layerOp_cup, layerOp_cap, capTensor]
  ring

/-- The numbers of the Hopf links with positive and with negative crossings. -/
theorem psiOne_hopf (hq : q ≠ 0) :
    psiOne q (hopf true) = 1 + q ^ 2 + q ^ 4 + q ^ 6 ∧
      psiOne q (hopf false) = 1 + q⁻¹ ^ 2 + q⁻¹ ^ 4 + q⁻¹ ^ 6 := by
  constructor
  all_goals
    rw [psiOne, psi_apply (hopf _) fun _ => 1]
    simp only [hopf, pathOp, List.foldr, layerOp_cup, layerOp_cap, layerOp_cross, layerOp_cons_cup,
      layerOp_cons_cap, capTensor, scale, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring

/-- Turning one circle of the negative Hopf link round gives the number of the positive one: the
types of the crossings count, and not only the picture. -/
theorem psiOne_hopfMixed (hq : q ≠ 0) : psiOne q hopfMixed = psiOne q (hopf true) := by
  rw [(psiOne_hopf hq).1, psiOne, psi_apply hopfMixed fun _ => 1]
  simp only [hopfMixed, pathOp, List.foldr, layerOp_cup, layerOp_cap, layerOp_cross,
    layerOp_cons_cup, layerOp_cons_cap, capTensor, scale, Bool.true_eq_false, Bool.false_eq_true,
    if_false]
  field_simp
  ring

/-- **The number of a trefoil is that of the circle times its Jones polynomial** in the variable
`t ^ (1 / 2) = q`. -/
theorem psiOne_braidClosure (hq : q ≠ 0) (o : Diagram.Example.trefoilLeft.Orientation)
    (o' : Diagram.Example.trefoilRight.Orientation) :
    psiOne q (braidClosure false) = psiOne q circle *
        LinkPoly.jonesAt (Units.mk0 q hq) Diagram.Example.trefoilLeft o ∧
      psiOne q (braidClosure true) = psiOne q circle *
        LinkPoly.jonesAt (Units.mk0 q hq) Diagram.Example.trefoilRight o' := by
  rw [← LinkPoly.JonesSanity.eval₂_jones, ← LinkPoly.JonesSanity.eval₂_jones,
    (LinkPoly.JonesSanity.jones_trefoilLeft o).2, (LinkPoly.JonesSanity.jones_trefoilRight o').2,
    psiOne_circle]
  constructor
  all_goals
    rw [psiOne, psi_apply (braidClosure _) fun _ => 1]
    simp only [braidClosure, pathOp, List.foldr, layerOp_cup, layerOp_cap, layerOp_cross,
      layerOp_cons_cup, layerOp_cons_cap, capTensor, scale, if_true, Bool.false_eq_true, if_false,
      map_add, map_sub, map_neg, LaurentPolynomial.eval₂_T]
    simp only [zpow_neg, Units.val_inv_eq_inv_val, zpow_ofNat, Units.val_pow_eq_pow_val,
      Units.val_mk0]
    field_simp
    ring

open CategoryTheory in
/-- **The functor of a trefoil**: the functors of its pieces are composed from the top down. -/
theorem evaluate_functor_braidClosure {C : ℕ → Type w} [∀ n, Category.{w} (C n)]
    (cap : ∀ k, Fin (k + 1) → C k ⥤ C (k + 2)) (cup : ∀ k, Fin (k + 1) → C (k + 2) ⥤ C k)
    (cross : Fin 4 → ∀ k, Fin (k + 1) → C (k + 2) ⥤ C (k + 2)) :
    (braidClosure false).evaluate (K := fun a b => C a ⥤ C b) (fun _ => 𝟭 _) (fun f g => g ⋙ f)
        cap cup cross =
      cap 0 0 ⋙ cap 2 1 ⋙ cross 1 2 0 ⋙ cross 1 2 0 ⋙ cross 1 2 0 ⋙ cup 2 1 ⋙ cup 0 0 :=
  rfl

end CautisKamnitzer.TangleSanity
