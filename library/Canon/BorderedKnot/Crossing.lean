/-
The type DA bimodules of a positive and of a negative crossing.
-/
import Canon.BorderedKnot.Bimodule
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Prod

/-!
# The bimodules of crossings

A crossing of the strands `i` and `i + 1` of a slice has four corners.  The generators of its
bimodule are the partial Kauffman states: a state `y` of the line above the crossing and a
corner, with the state of the line below determined by both.  The operations of a positive
crossing take at most two inputs and depend on their weights at the two positions of the
crossing; the negative crossing is the opposite bimodule.

## Main definitions

* `BorderedKnot.Corner`: the four corners.
* `BorderedKnot.positiveCrossing`, `BorderedKnot.negativeCrossing`: the two bimodules.
* `BorderedKnot.crossingArcs`: the one-manifold of a crossing.
-/

namespace BorderedKnot

/-- The corners of a crossing with one strand from bottom left to top right and one from bottom
right to top left: north, south, west and east. The states above and below a crossing that have
exactly one corner are those of the source's pairs of idempotents:
`BorderedKnot.existsUnique_corner_iff`; each corner lies in the region of its name:
`BorderedKnot.exists_crossingState_iff`. With them the generators of a crossing are its partial
Kauffman states (`BorderedKnot.exists_crossingState_iff`).

See more: ozsvath-szabo-kauffman-states-bordered p.52 -/
inductive Corner : Type
  | north
  | south
  | west
  | east
  deriving DecidableEq

instance : Fintype Corner :=
  ⟨{.north, .south, .west, .east}, fun q => by cases q <;> decide⟩

namespace Corner

/-- Four times the refined grading of a corner at the positions `i` and `i + 1`. The operations of a
positive crossing respect it, with the weights of the algebras on the two sides
(`BorderedKnot.refinedGrading_add_inputWeight`).  With these gradings and the weights the bimodule
of a crossing is graded as in the source (`BorderedKnot.positiveCrossing_isGradedBy`,
`BorderedKnot.negativeCrossing_isGradedBy`).

See more: ozsvath-szabo-kauffman-states-bordered p.53
Convention: the pair `(a, b)` stands for the vector of `ℚ^m` with coordinates `a / 4` at `i`, `b / 4` at `i + 1` and `0` elsewhere; the weight grading is recorded doubled, so the factor four keeps changes integral. -/
def grading : Corner → ℤ × ℤ
  | north => (1, 1)
  | west => (1, -1)
  | east => (-1, 1)
  | _ => (-1, -1)

/-- The corner between the two ends that point away from the crossing, for a crossing whose
outgoing line, below it, has the upward points `S`: a bottom end points away when it is not
upward, and the top end at the position `i` continues the bottom end at `i + 1`. -/
def betweenOutgoing (S : Finset ℕ) (i : ℕ) : Corner :=
  if i ∈ S then if i + 1 ∈ S then north else east else if i + 1 ∈ S then west else south

/-- The sign of a crossing drawn as the positive one: `+1` when its two strands run both upwards
or both downwards. -/
def positiveSign (S : Finset ℕ) (i : ℕ) : ℤ :=
  if (i ∈ S ↔ i + 1 ∈ S) then 1 else -1

/-- The Maslov contribution of a corner of a positive crossing: minus the sign of the crossing at
the corner between the two ends pointing away, zero at the others. With the Alexander contribution
it gives the term of the corner in the state sum of the Alexander polynomial
(`BorderedKnot.MarkedSlicedDiagram.finsum_prod_corner_eq_alexander`). The operations of the bimodule
of the crossing respect this grading (`BorderedKnot.positiveCrossing_isDABimodule`).

See more: ozsvath-szabo-kauffman-states-bordered p.53
Convention: `S` is the set of upward points of the line below the crossing. -/
def maslov (S : Finset ℕ) (i : ℕ) (q : Corner) : ℤ :=
  if q = betweenOutgoing S i then -positiveSign S i else 0

/-- The Alexander contribution of a corner of a positive crossing: the refined grading summed
over the two strands, upward ones counted negatively. It is the value of the refined grading on the
two oriented strands, by `BorderedKnot.alexander_eq_sum_crossingGrading`. Between two ends that
point away from the crossing it is minus half the sign of the crossing, between two that point
towards it half the sign, and at the other corners zero (`BorderedKnot.Corner.alexander_maslov_eq`).
With the Maslov contribution it gives the term of the corner in the state sum of the Alexander
polynomial (`BorderedKnot.MarkedSlicedDiagram.finsum_prod_corner_eq_alexander`).

See more: ozsvath-szabo-kauffman-states-bordered p.53
Convention: `S` is the set of upward points of the line below the crossing. -/
def alexander (S : Finset ℕ) (i : ℕ) (q : Corner) : ℚ :=
  ((if i ∈ S then -(q.grading.1 : ℚ) else q.grading.1) +
    (if i + 1 ∈ S then -(q.grading.2 : ℚ) else q.grading.2)) / 4

/-- The occupied intervals below a crossing at the strands `i`, `i + 1`, from those above it and
the corner of the crossing: east and west move an occupied outer interval to the middle. -/
def lowerState (i : ℕ) (y : Finset ℕ) : Corner → Finset ℕ
  | west => insert i (y.erase (i - 1))
  | east => insert i (y.erase (i + 1))
  | _ => y

/-- The corner `q` completes the state `y` above the crossing to a partial Kauffman state. -/
def Fits (i : ℕ) (y : Finset ℕ) : Corner → Prop
  | north => i ∈ y
  | south => i ∉ y
  | west => i ∉ y ∧ i - 1 ∈ y
  | _ => i ∉ y ∧ i + 1 ∈ y

theorem lowerState_mem {m k i : ℕ} (hi : i + 1 ≤ m) (y : IdemState m k) {q : Corner}
    (h : q.Fits i y.1) : q.lowerState i y.1 ∈ (Finset.range (m + 1)).powersetCard k := by
  have key : ∀ a, a ∈ y.1 → i ∉ y.1 →
      insert i (y.1.erase a) ∈ (Finset.range (m + 1)).powersetCard k := by
    intro a ha hn
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_range.2 (by omega))
        ((Finset.erase_subset _ _).trans (Finset.mem_powersetCard.1 y.2).1)
    · have := Finset.card_pos.2 ⟨a, ha⟩
      rw [Finset.card_insert_of_notMem (by simp [hn]), Finset.card_erase_of_mem ha, y.card]
      rw [y.card] at this
      omega
  cases q with
  | north => exact y.2
  | south => exact y.2
  | west => exact key _ h.2 h.1
  | east => exact key _ h.2 h.1

end Corner

/-- A partial Kauffman state of a crossing of the strands `i` and `i + 1` of a slice with `m`
points and `k` occupied intervals above it: a corner and a state above that fit. These are the
partial Kauffman states of the source for a piece with one crossing
(`BorderedKnot.exists_crossingState_iff`). Each is determined by its two states, and these are the
pairs of idempotents that the source takes as generators: equal ones, and those that differ by
moving `i - 1` or `i + 1` to `i` (`BorderedKnot.existsUnique_corner_iff`).

See more: ozsvath-szabo-kauffman-states-bordered p.52
Convention: there are none unless `1 ≤ i` and `i + 1 ≤ m`. -/
def CrossingState (m k i : ℕ) : Type :=
  {p : Corner × IdemState m k // (1 ≤ i ∧ i + 1 ≤ m) ∧ p.1.Fits i p.2.1}

namespace CrossingState

variable {m k i : ℕ}

noncomputable instance : Fintype (CrossingState m k i) := by
  classical exact Subtype.fintype _

/-- The corner. -/
def corner (g : CrossingState m k i) : Corner := g.1.1

/-- The state above the crossing. -/
def upper (g : CrossingState m k i) : IdemState m k := g.1.2

/-- The state below the crossing. -/
def lower (g : CrossingState m k i) : IdemState m k :=
  ⟨g.1.1.lowerState i g.1.2.1, Corner.lowerState_mem g.2.1.2 g.1.2 g.2.2⟩

end CrossingState

open SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The output of an operation of a positive crossing from `X` to `Y` with inputs of doubled
weights `T` and exterior generators `J`, of which those in `drop` are consumed: the two
positions change places and the weight there changes by the difference of the refined
gradings. -/
noncomputable def crossingOutput (i : ℕ) (X Y : CrossingState m k i) (T : ℕ → ℕ)
    (J drop : Finset ℕ) : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  pureOf X.lower Y.lower
    (fun t => (T (Equiv.swap i (i + 1) t) : ℤ) +
      if t = i then (X.corner.grading.1 - Y.corner.grading.1) / 2
      else if t = i + 1 then (X.corner.grading.2 - Y.corner.grading.2) / 2 else 0)
    ((J \ drop).image (Equiv.swap i (i + 1)))

/-- Whether an input with monomial doubled weights `p`, `q` at the two positions gives an
operation between two corners other than south. -/
def crossingMoves (p q : ℕ) : Corner → Corner → Prop
  | .north, .south => False
  | .north, _ => True
  | .west, .west => q ≤ p
  | .west, .east => q + 2 ≤ p
  | .west, .north => q < p
  | .east, .east => p ≤ q
  | .east, .west => p + 2 ≤ q
  | .east, .north => p < q
  | _, _ => False

open Classical in
/-- The operations with one input of a positive crossing. -/
noncomputable def crossingOne (i : ℕ) (X : CrossingState m k i) (a : PureElement m k S)
    (Y : CrossingState m k i) : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  let p := a.weight i
  let q := a.weight (i + 1)
  let out := fun drop => crossingOutput (S := S) i X Y a.totalWeight a.gens drop
  if X.corner = .south then
    if Y.corner = .south then if p = q then out ∅ else 0
    else
      (if i + 1 ∈ a.gens ∧ ((Y.corner = .west ∧ p = q) ∨ (Y.corner = .north ∧ p = q + 1) ∨
          (Y.corner = .east ∧ p = q + 2)) then out {i + 1} else 0) +
      (if i ∈ a.gens ∧ ((Y.corner = .east ∧ q = p) ∨ (Y.corner = .north ∧ q = p + 1) ∨
          (Y.corner = .west ∧ q = p + 2)) then out {i} else 0)
  else if crossingMoves p q X.corner Y.corner then out ∅ else 0

open Classical in
/-- The operations with two inputs of a positive crossing. -/
noncomputable def crossingTwo (i : ℕ) (X : CrossingState m k i) (a b : PureElement m k S)
    (Y : CrossingState m k i) : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  let first := compare (a.weight i) (a.weight (i + 1))
  let both := compare (a.weight i + b.weight i) (a.weight (i + 1) + b.weight (i + 1))
  if X.corner = .south ∧ Y.corner ≠ .south ∧ Disjoint a.gens b.gens ∧ first ≠ .eq ∧
      ((both ≠ .eq ∧ both ≠ first) ∨ (both = .eq ∧
        ((first = .gt ∧ Y.corner = .east) ∨ (first = .lt ∧ Y.corner = .west)))) then
    crossingOutput (S := S) i X Y (fun t => a.totalWeight t + b.totalWeight t)
      (a.gens ∪ b.gens) ∅
  else 0

open Classical in
/-- The type DA bimodule of a positive crossing of the strands `i` and `i + 1`: the incoming
line, above it, has the upward points `S`, the outgoing one their images under the exchange of
the two positions.  The operations have the terms that the source gives them.  For two strands
these are the arrows of its diagram, the lines of its tables and what the extension rules make of
them, all written down in `SourceCrossing.Action`
(`BorderedKnot.SourceCrossing.coeff_positiveCrossing_two`). For more strands they are the terms of
the right weight whose type is a term for two strands, which is the source's definition of `D`
(`BorderedKnot.SourceCrossing.coeff_positiveCrossing_op`).

The definition gives these terms by closed rules.  Without input, west and east map to south with
coefficient of weight one half; with one or two inputs the operations are those of the local
bimodule, which depend on the weights at the two positions.

See more: ozsvath-szabo-kauffman-states-bordered p.54
See more: ozsvath-szabo-kauffman-states-bordered p.56
See more: ozsvath-szabo-kauffman-states-bordered p.61
Convention: there are no generators unless `1 ≤ i` and `i + 1 ≤ m`. -/
noncomputable def positiveCrossing (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    DAOperations m k (S.image (Equiv.swap i (i + 1))) m k S where
  Gen := CrossingState m k i
  fintype := inferInstance
  left := CrossingState.lower
  right := CrossingState.upper
  maslov g := g.corner.maslov (S.image (Equiv.swap i (i + 1))) i
  alexander g := g.corner.alexander (S.image (Equiv.swap i (i + 1))) i
  op X as Y :=
    if DAOperations.Composable X.upper as Y.upper then
      match as with
      | [] =>
        if (X.corner = .west ∨ X.corner = .east) ∧ Y.corner = .south then
          crossingOutput (S := S) i X Y (fun _ => 0) ∅ ∅
        else 0
      | [a] => crossingOne i X a Y
      | [a, b] => crossingTwo i X a b Y
      | _ => 0
    else 0

/-- The type DA bimodule of a negative crossing of the strands `i` and `i + 1`: the opposite of
the positive crossing, with the same generators, the operations turned round and both gradings
of the opposite sign.  An arrow from `X` to `Y` with inputs `a₁, …, aₗ` and output `b` of the
positive crossing gives one from `Y` to `X` with inputs `aₗ, …, a₁` and output `b`, each of them
turned round.  That it is the positive crossing turned round is
`BorderedKnot.negativeCrossing_eq_turnedRound`.  These maps form a type DA bimodule
(`BorderedKnot.negativeCrossing_isDABimodule`), which respects both gradings
(`BorderedKnot.negativeCrossing_isGradedBy`).

The three rules of p.67 are `BorderedKnot.negativeCrossing_op_turn` (in the hypothesis of the second
rule `b` is meant for the printed `Opposite(b)`, as the sample action from east to north shows), and
its sample actions `BorderedKnot.negativeCrossing_south_west`,
`BorderedKnot.negativeCrossing_south_east`, `BorderedKnot.negativeCrossing_east_north` and
`BorderedKnot.negativeCrossing_west_south`.

See more: ozsvath-szabo-kauffman-states-bordered p.67
See more: ozsvath-szabo-kauffman-states-bordered p.98
Convention: there are no generators unless `1 ≤ i` and `i + 1 ≤ m`; as in the proposition of p.67 and for the opposite of p.98, it is over the two algebras of the positive crossing on the same sides with the same idempotents, though the displayed identification of p.67 prints the indices in the other order. -/
noncomputable def negativeCrossing (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    DAOperations m k (S.image (Equiv.swap i (i + 1))) m k S where
  Gen := CrossingState m k i
  fintype := inferInstance
  left := CrossingState.lower
  right := CrossingState.upper
  maslov g := -g.corner.maslov (S.image (Equiv.swap i (i + 1))) i
  alexander g := -g.corner.alexander (S.image (Equiv.swap i (i + 1))) i
  op Y as X :=
    opposite ((positiveCrossing m k S i).op X (as.reverse.map PureElement.opposite) Y)

/-- The one-manifold of a crossing: each point of either line is joined to the point of the
other line at the exchanged position. The arcs match the ends of the two lines and respect the
directions of the strands (`BorderedKnot.crossing_isOrientedMatching`). The bimodules of the two
crossings are adapted to it, as in the source: `BorderedKnot.positiveCrossing_isAdapted`,
`BorderedKnot.negativeCrossing_isAdapted`.

See more: ozsvath-szabo-kauffman-states-bordered p.53
Convention: for a slice of `m` strands only its values on the `2 m` ends `1, …, m` of the two lines (`DAOperations.boundaryPoints m m`) are read; it maps them to themselves for `1 ≤ i`, `i + 1 ≤ m`, and its values at other numbers are harmless. -/
def crossingArcs (i : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim (fun t => Sum.inr (Equiv.swap i (i + 1) t)) fun t => Sum.inl (Equiv.swap i (i + 1) t)

end BorderedKnot
