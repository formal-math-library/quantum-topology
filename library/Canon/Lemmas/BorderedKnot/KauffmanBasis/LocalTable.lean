/-
The local gradings on diagrams of the unknot with one crossing.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue

/-!
# The local table of gradings

Four words with one crossing, each in both directions and with both kinds of crossing, are
sixteen diagrams of the unknot.  In each of them a different kind of corner is the only Kauffman
state, its gradings vanish, and between them they show every corner with every pair of directions.

## Main results

* `BorderedKnot.LocalTable.table_up_up` and the three others: the gradings of all corners.
* `BorderedKnot.LocalTable.gradings_neg`: a negative crossing has the opposite gradings.
* `BorderedKnot.LocalTable.unknot`: the states and their gradings.
-/

namespace BorderedKnot

open Diagram

namespace LocalTable

/-- A crossing of the given kind. -/
def piece (pos : Bool) : Elementary := if pos then .crossPos else .crossNeg

/-- For each corner a word in which it is the state. -/
def word : Corner → Bool → List (List Elementary)
  | .east, p => [[.max], [.id, .max, .id], [piece p, .id, .id], [.id, .min, .id], [.min]]
  | .west, p => [[.max], [.id, .max, .id], [.id, .id, piece p], [.id, .min, .id], [.min]]
  | .north, p => [[.max], [.id, .id, .max], [piece p, .id, .id], [.id, .min, .id], [.min]]
  | .south, p => [[.max], [.id, .id, .max], [.id, piece p, .id], [.id, .min, .id], [.min]]

/-- The directions when the first strand below the upper maximum has direction `a`. -/
def dirs : Corner → Bool → List (List Bool)
  | .east, a => [[], [a, !a], [a, a, !a, !a], [a, a, !a, !a], [a, !a], []]
  | .west, a => [[], [a, !a], [a, a, !a, !a], [a, a, !a, !a], [a, !a], []]
  | .north, a => [[], [a, !a], [a, !a, !a, a], [!a, a, !a, a], [!a, a], []]
  | .south, a => [[], [a, !a], [a, !a, a, !a], [a, a, !a, !a], [a, !a], []]

/-- The sixteen diagrams. -/
def diagram (q : Corner) (pos a : Bool) : MarkedSlicedDiagram :=
  ⟨word q pos, dirs q a, by cases q <;> cases pos <;> decide,
    by cases q <;> cases pos <;> cases a <;> decide, by cases q <;> cases pos <;> decide⟩

/-- Two upward strands: `-1` and `-1/2` at north, `1/2` at south. -/
theorem table_up_up (p : Corner) :
    (diagram .east true true).stateMaslov [p] = (if p = .north then -1 else 0) ∧
      (diagram .east true true).stateAlexander [p] =
        (if p = .north then -1 / 2 else if p = .south then 1 / 2 else 0) := by
  cases p <;> decide +kernel

/-- Two downward strands: `-1` and `-1/2` at south, `1/2` at north. -/
theorem table_down_down (p : Corner) :
    (diagram .east true false).stateMaslov [p] = (if p = .south then -1 else 0) ∧
      (diagram .east true false).stateAlexander [p] =
        (if p = .south then -1 / 2 else if p = .north then 1 / 2 else 0) := by
  cases p <;> decide +kernel

/-- A downward and an upward strand below: `1` and `1/2` at west, `-1/2` at east. -/
theorem table_down_up (p : Corner) :
    (diagram .north true true).stateMaslov [p] = (if p = .west then 1 else 0) ∧
      (diagram .north true true).stateAlexander [p] =
        (if p = .west then 1 / 2 else if p = .east then -1 / 2 else 0) := by
  cases p <;> decide +kernel

/-- An upward and a downward strand below: `1` and `1/2` at east, `-1/2` at west. -/
theorem table_up_down (p : Corner) :
    (diagram .north true false).stateMaslov [p] = (if p = .east then 1 else 0) ∧
      (diagram .north true false).stateAlexander [p] =
        (if p = .east then 1 / 2 else if p = .west then -1 / 2 else 0) := by
  cases p <;> decide +kernel

/-- A negative crossing has the opposite gradings at every corner. -/
theorem gradings_neg (q p : Corner) (a : Bool) :
    (diagram q false a).stateMaslov [p] = -(diagram q true a).stateMaslov [p] ∧
      (diagram q false a).stateAlexander [p] = -(diagram q true a).stateAlexander [p] := by
  cases q <;> cases p <;> cases a <;> decide +kernel

end LocalTable

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The interval at a corner of the crossing in the row `j`. -/
def cornerInterval (j : ℕ) : Corner → ℕ × ℕ
  | .north => (j, pieceIndex (Sliced.layer D.word j))
  | .south => (j + 1, pieceIndex (Sliced.layer D.word j))
  | .west => (j, pieceIndex (Sliced.layer D.word j) - 1)
  | .east => (j, pieceIndex (Sliced.layer D.word j) + 1)

/-- With one crossing, a corner whose winding number differs from those at the marked edge and at
the other corners is the only Kauffman state. -/
theorem isKauffmanState_iff_of_winding (h1 : D.numCrossings = 1) (q : Corner)
    (hv : ∀ p, (D.cornerInterval (D.crossingRows.getD 0 0) p).1 ≤ D.word.length ∧
      (D.cornerInterval (D.crossingRows.getD 0 0) p).2 ≤
        simpleEnds (Sliced.layer D.word (D.cornerInterval (D.crossingRows.getD 0 0) p).1) true)
    (hq : D.winding (D.cornerInterval (D.crossingRows.getD 0 0) q) ≠ 0 ∧
      D.winding (D.cornerInterval (D.crossingRows.getD 0 0) q) ≠
        D.winding (D.word.length - 1, 1))
    (hp : ∀ p, p ≠ q → D.winding (D.cornerInterval (D.crossingRows.getD 0 0) p) ≠
      D.winding (D.cornerInterval (D.crossingRows.getD 0 0) q))
    (l : List Corner) : D.IsKauffmanState l ↔ l = [q] := by
  classical
  set j := D.crossingRows.getD 0 0
  let G : D.Region → ℚ :=
    Quot.lift (fun p : D.LineInterval => D.winding p.1) fun p r h => D.winding_eq_of_isGlued h
  have hreg : ∀ p, D.cornerRegion j p = D.regionOf (D.cornerInterval j p) := fun p => by
    cases p <;> rfl
  have hG : ∀ p, G (D.cornerRegion j p) = D.winding (D.cornerInterval j p) := fun p => by
    rw [hreg, regionOf_eq_mk (hv p)]
  have hinner : G (D.regionOf (D.word.length - 1, 1)) = D.winding (D.word.length - 1, 1) := by
    rw [regionOf_eq_mk ⟨Nat.sub_le .., le_of_le_of_eq one_le_two
      (Regions.last_row D.isRowDiagram).2.2.symm⟩]
  have houter : G (D.regionOf (0, 0)) = 0 := by
    rw [regionOf_eq_mk ⟨Nat.zero_le _, Nat.zero_le _⟩]
    exact Finset.sum_range_zero _
  -- three regions, two of them at the marked edge
  have hfin : Finite D.Region := (Nat.card_pos_iff.1 (by rw [D.nat_card_region]; omega)).2
  have hone : D.markedRegionsᶜ.ncard = 1 := by
    have := Set.ncard_add_ncard_compl D.markedRegions
    rw [D.ncard_markedRegions, D.nat_card_region, h1] at this
    omega
  obtain ⟨r₀, hr₀⟩ := Set.ncard_eq_one.1 hone
  have hiff : ∀ r, r ∉ D.markedRegions ↔ r = r₀ := fun r => by
    rw [← Set.mem_compl_iff, hr₀, Set.mem_singleton_iff]
  have hq₀ : D.cornerRegion j q = r₀ := (hiff _).1 fun hm => by
    rcases hm with e | e
    · exact hq.1 (by rw [← hG, e, houter])
    · exact hq.2 (by rw [← hG, Set.mem_singleton_iff.1 e, hinner])
  constructor
  · rintro ⟨hlen, hout, -⟩
    rw [h1] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    refine congrArg (fun c => [c]) (by_contra fun hne => hp p hne ?_)
    have h := (hiff _).1 (hout ⟨0, by omega⟩)
    rw [← hG, ← hG, show D.cornerRegion j p = r₀ from h, hq₀]
  · rintro rfl
    refine ⟨h1.symm, fun i => ?_, fun r hr => ⟨⟨0, by omega⟩, ?_, fun i _ => Fin.ext ?_⟩⟩
    · have hi : i.1 = 0 := by omega
      rw [hi]
      exact (hiff _).2 hq₀
    · exact hq₀.trans ((hiff r).1 hr).symm
    · show i.1 = 0
      omega

end MarkedSlicedDiagram

namespace LocalTable

/-- **The unknot value**: each diagram has one Kauffman state, of bidegree zero. -/
theorem unknot (q : Corner) (pos a : Bool) :
    (∀ l, (diagram q pos a).IsKauffmanState l ↔ l = [q]) ∧
      (diagram q pos a).stateMaslov [q] = 0 ∧ (diagram q pos a).stateAlexander [q] = 0 := by
  refine ⟨(diagram q pos a).isKauffmanState_iff_of_winding ?_ q ?_ ?_ ?_, ?_, ?_⟩ <;>
    cases q <;> cases pos <;> cases a <;> decide +kernel

end LocalTable

end BorderedKnot
