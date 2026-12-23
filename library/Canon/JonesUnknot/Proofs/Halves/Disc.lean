/-
A knot diagram cut into two discs.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Rim

/-!
# Knot diagrams cut in two

A closed curve that crosses the arcs of a knot diagram, and none of its crossings, cuts the diagram
into two discs.  Each disc has its crossings, the arcs between them, and the ends of arcs on its
rim.  This file records such a disc as a list, so that discs can be counted, and says what it means
that a knot has a diagram which is put together from two given discs.

The four ends of strands at a crossing are its darts, counterclockwise: the crossing with the number
`c` has the darts `4 * c`, `4 * c + 1`, `4 * c + 2` and `4 * c + 3`.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc`: the code of a disc.
* `RefinedNotions.JonesUnknot.Disc.attach`: a disc with one more crossing on its rim.
* `RefinedNotions.JonesUnknot.Disc.IsGrown`: a disc made from one crossing in this way.
* `RefinedNotions.JonesUnknot.Disc.join`: the code put together from two discs.
* `RefinedNotions.JonesUnknot.Disc.IsPlaced`, `RefinedNotions.JonesUnknot.Disc.IsPartOf`: a diagram has
  the crossings and arcs of the given code; they are all that lies in a disc.
* `RefinedNotions.JonesUnknot.Disc.AreHalves`: two discs make up a diagram.
* `RefinedNotions.JonesUnknot.Draws`: the diagrams of a knot with the least number of crossings are
  prime, and one of them is made up of two discs with the given codes.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

/-- The code of a disc of a diagram: its crossings have the numbers below `size`. -/
structure Disc where
  /-- The number of crossings. -/
  size : ℕ
  /-- Whether the strand through the darts `1` and `3` of a crossing is the upper one. -/
  over : List Bool
  /-- The arcs between two crossings of the disc, each with its two darts. -/
  edges : List (ℕ × ℕ)
  /-- The darts whose arcs leave the disc, counterclockwise. -/
  rim : List ℕ

namespace Disc

/-- The disc round a single crossing. -/
def single (b : Bool) : Disc := ⟨1, [b], [], [0, 1, 2, 3]⟩

/-- The same disc, with its rim read from the dart at the place `p`. -/
def rotate (A : Disc) (p : ℕ) : Disc := { A with rim := A.rim.rotate p }

/-- A disc with one more crossing on its rim.  The first `r` arcs that leave the disc lead to the
new crossing, which meets them in the darts `r - 1`, …, `1`, `0`; its other darts take their
place. -/
def attach (A : Disc) (r : ℕ) (b : Bool) : Disc where
  size := A.size + 1
  over := A.over ++ [b]
  edges := A.edges ++ (A.rim.take r).zip ((List.range' (4 * A.size) r).reverse)
  rim := List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r

/-- The disc is made from a single crossing by adding crossings on the rim, one after the other, and
it never has more than `m` arcs on its rim. -/
inductive IsGrown (m : ℕ) : Disc → Prop
  | single (b : Bool) : IsGrown m (single b)
  | rotate {A : Disc} (h : IsGrown m A) (p : ℕ) : IsGrown m (A.rotate p)
  | attach {A : Disc} (h : IsGrown m A) {r : ℕ} (h0 : 0 < r) (h4 : r < 4) (hr : r < A.rim.length)
      (b : Bool) (hm : (A.attach r b).rim.length ≤ m) : IsGrown m (A.attach r b)

/-- The diagram put together from two discs.  The arc that leaves the first disc at a place of its
rim enters the second one at the same place, counted clockwise. -/
def join (A B : Disc) : Disc where
  size := A.size + B.size
  over := A.over ++ B.over
  edges := A.edges ++ B.edges.map (Prod.map (4 * A.size + ·) (4 * A.size + ·)) ++
    A.rim.zip (B.rim.map (4 * A.size + ·)).reverse
  rim := []

/-- The code has a label for each of its crossings and names no darts but theirs. -/
structure IsWellFormed (A : Disc) : Prop where
  /-- There is a label for each crossing. -/
  length_over : A.over.length = A.size
  /-- The arcs of the code join darts of its crossings. -/
  edge_lt : ∀ e ∈ A.edges, e.1 < 4 * A.size ∧ e.2 < 4 * A.size
  /-- The rim of the code lists darts of its crossings. -/
  rim_lt : ∀ d ∈ A.rim, d < 4 * A.size

section WellFormed

variable {A : Disc}

theorem isWellFormed_single (b : Bool) : (single b).IsWellFormed :=
  ⟨rfl, by simp [single], by simp [single]⟩

theorem IsWellFormed.rotate (h : A.IsWellFormed) (p : ℕ) : (A.rotate p).IsWellFormed :=
  ⟨h.length_over, h.edge_lt, fun d hd => h.rim_lt d (List.mem_rotate.1 hd)⟩

theorem IsWellFormed.attach (h : A.IsWellFormed) {r : ℕ} (hr : r ≤ 4) (b : Bool) :
    (A.attach r b).IsWellFormed where
  length_over := by simp [Disc.attach, h.length_over]
  edge_lt := by
    rintro ⟨x, y⟩ he
    simp only [Disc.attach, List.mem_append] at he ⊢
    rcases he with he | he
    · have := h.edge_lt _ he
      omega
    · have h1 := List.of_mem_zip he
      have h2 := h.rim_lt _ (List.mem_of_mem_take h1.1)
      have h3 := List.mem_range'_1.1 (List.mem_reverse.1 h1.2)
      omega
  rim_lt := by
    intro d hd
    simp only [Disc.attach, List.mem_append, List.mem_range'_1] at hd ⊢
    rcases hd with hd | hd
    · omega
    · have := h.rim_lt _ (List.mem_of_mem_drop hd)
      omega

/-- The codes that arise by adding crossings are well-formed. -/
theorem IsGrown.isWellFormed {m : ℕ} (h : IsGrown m A) : A.IsWellFormed := by
  induction h with
  | single b => exact isWellFormed_single b
  | rotate _ p ih => exact ih.rotate p
  | attach _ _ h4 _ b _ ih => exact ih.attach h4.le b

end WellFormed

/-- The crossings and the arcs of the code `A` are crossings and arcs of the diagram `P`; `φ` gives
the places of the darts. -/
structure IsPlaced (A : Disc) (P : PD) (φ : ℕ → P.Dart) : Prop extends IsWellFormed A where
  /-- Different crossings of the code stand for different crossings of the diagram. -/
  injective : ∀ c < A.size, ∀ c' < A.size, (φ (4 * c)).1 = (φ (4 * c')).1 → c = c'
  /-- The darts of a crossing follow each other counterclockwise. -/
  turn : ∀ c < A.size, ∀ i < 4, φ (4 * c + i) = ((φ (4 * c)).1, (φ (4 * c)).2 + i)
  /-- The upper strands are those of the code. -/
  isOver : ∀ c b, A.over[c]? = some b → P.isOver (φ (4 * c + 1)) = b
  /-- The arcs of the code are arcs of the diagram. -/
  edge : ∀ e ∈ A.edges, P.edge (φ e.1) = φ e.2

/-- The diagram `P` has a disc with the code `A`, in which `φ` gives the places of the darts. -/
structure IsPartOf (A : Disc) (P : PD) (φ : ℕ → P.Dart) : Prop extends IsPlaced A P φ where
  /-- The rim of the code is the rim of the disc. -/
  isRim : P.IsRim {x | ∃ c < A.size, (φ (4 * c)).1 = x} (A.rim.map φ)

/-- The discs with the codes `A` and `B`, placed in the diagram `P` by `φ` and `ψ`, make up the
diagram: its crossings are those of the two discs, and the arc that leaves the first disc at a place
of its rim enters the second one at the same place, counted clockwise. -/
structure AreHalves (A B : Disc) (P : PD) (φ ψ : ℕ → P.Dart) : Prop where
  /-- The first disc is placed in the diagram. -/
  left : A.IsPlaced P φ
  /-- The second disc is placed in the diagram. -/
  right : B.IsPlaced P ψ
  /-- The discs have no crossing in common. -/
  ne : ∀ c < A.size, ∀ c' < B.size, (φ (4 * c)).1 ≠ (ψ (4 * c')).1
  /-- The arcs that leave one disc enter the other one. -/
  rim : B.rim.map ψ = ((A.rim.map φ).map P.edge).reverse
  /-- There are no other crossings. -/
  card : P.numCrossings = A.size + B.size

end Disc

/-- All diagrams of the knot `K` with the least number of crossings are prime, and one of them is
made up of two discs with the codes `A` and `B`. -/
def Draws (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (A B : Disc) : Prop :=
  ∃ (P : PD) (o : P.Orientation) (φ ψ : ℕ → P.Dart), P.IsDiagramOfSphere o K ∧
    A.AreHalves B P φ ψ ∧
    ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K → P.numCrossings ≤ Q.numCrossings ∧
      (Q.numCrossings = P.numCrossings → Q.IsPrime)

end RefinedNotions.JonesUnknot
