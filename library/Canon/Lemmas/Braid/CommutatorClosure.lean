/-
The short-circuit closure of the commutator of two full twists is a non-trivial knot.
-/
import Canon.Lemmas.Braid.Serpentine
import Canon.Lemmas.Braid.ShortCircuitDiagram
import Canon.Lemmas.Knot.FoxColouringKnotted

/-!
# The closure of the commutator of two full twists

The commutator `[σ_0 ^ 2, σ_1 ^ 2]` of the full twists of the first two and of the next two
strands is a pure braid on any number `n ≥ 3` of strands. A knot made of the geometric braid of
its word and of the closing arcs of the short-circuit closure runs down the first strand, up the
second and down the third, and passes through each of the eight crossings twice. Read in this
order, the sixteen passages give a diagram of the knot with eight crossings. The diagram has a Fox
colouring modulo `13` with several colours, so the knot is not trivial.

## Main definitions

* `Braid.CommutatorClosure.word n hn`: the word of the commutator on `n ≥ 3` strands.
* `Braid.CommutatorClosure.diagram`, `Braid.CommutatorClosure.orientation`: the diagram of the
  closure and its direction.
* `Braid.CommutatorClosure.colouring`: a Fox colouring of the diagram modulo `13`.

## Main results

* `Braid.CommutatorClosure.isDiagramOf`: the diagram is a diagram of every knot in short-circuit
  position for the word.
* `Braid.CommutatorClosure.not_isotopic_unknot`: such a knot is not isotopic to the unknot.
* `Braid.CommutatorClosure.not_isotopic_serpentine_unknot`: the case of the serpentine closure on
  three strands.
-/

open scoped Manifold
open Set

namespace Braid

namespace CommutatorClosure

open Traversal Diagram

/-- The word of the commutator `[σ_0 ^ 2, σ_1 ^ 2]` on `n ≥ 3` strands. -/
def word (n : ℕ) (hn : 3 ≤ n) : List (Fin (n - 1) × Bool) :=
  [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨1, by omega⟩, true), (⟨1, by omega⟩, true),
    (⟨0, by omega⟩, false), (⟨0, by omega⟩, false), (⟨1, by omega⟩, false),
    (⟨1, by omega⟩, false)]

/-- The letters of the commutator word, numbered by natural numbers. -/
def letters : List (ℕ × Bool) :=
  [(0, true), (0, true), (1, true), (1, true), (0, false), (0, false), (1, false), (1, false)]

theorem natWord_word (n : ℕ) (hn : 3 ≤ n) : natWord (word n hn) = letters :=
  rfl

theorem letters_lt : ∀ x ∈ letters, x.1 + 1 < 3 := by
  decide

/-- The commutator word does not permute the strands. -/
theorem strandPerm_word (n : ℕ) (hn : 3 ≤ n) : strandPerm (word n hn) = 1 := by
  ext j
  rw [strandPerm_val, natWord_word]
  show natPos letters j.val = j.val
  generalize j.val = i
  rcases lt_or_ge i 3 with h | h
  · interval_cases i <;> decide
  · exact natPos_eq_self fun x hx => lt_of_lt_of_le (letters_lt x hx) h

/-! ### The passages through the crossings -/

/-- The strand of each of the sixteen passages of the closure through a crossing, in the order in
which the knot makes them. -/
def passStrand : Fin 16 → ℕ :=
  ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]

/-- The letter of each passage. -/
def passLetter : Fin 16 → ℕ :=
  ![0, 1, 4, 5, 7, 6, 5, 4, 3, 2, 1, 0, 2, 3, 6, 7]

/-- The other passage through the same crossing. -/
def partner : Fin 16 → Fin 16 :=
  ![11, 10, 7, 6, 15, 14, 3, 2, 13, 12, 1, 0, 9, 8, 5, 4]

/-- Whether a passage is on the strand in front. -/
def passOver : Fin 16 → Bool :=
  ![false, true, true, false, false, true, true, false,
    true, false, false, true, true, false, false, true]

/-- Whether the crossing of a passage is positive. -/
def passSign : Fin 16 → Bool :=
  ![false, false, true, true, true, true, true, true,
    false, false, false, false, false, false, true, true]

/-! ### The diagram -/

/-- The arcs of the diagram of the closure. -/
def edge : Fin 8 × ZMod 4 → Fin 8 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (2, 3)
  | (0, 2) => (7, 0)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (4, 2)
  | (1, 2) => (2, 0)
  | (1, 3) => (0, 0)
  | (2, 0) => (1, 2)
  | (2, 1) => (3, 2)
  | (2, 2) => (3, 1)
  | (2, 3) => (0, 1)
  | (3, 0) => (6, 3)
  | (3, 1) => (2, 2)
  | (3, 2) => (2, 1)
  | (3, 3) => (4, 1)
  | (4, 0) => (5, 3)
  | (4, 1) => (3, 3)
  | (4, 2) => (1, 1)
  | (4, 3) => (5, 0)
  | (5, 0) => (4, 3)
  | (5, 1) => (7, 3)
  | (5, 2) => (6, 0)
  | (5, 3) => (4, 0)
  | (6, 0) => (5, 2)
  | (6, 1) => (7, 2)
  | (6, 2) => (7, 1)
  | (6, 3) => (3, 0)
  | (7, 0) => (0, 2)
  | (7, 1) => (6, 2)
  | (7, 2) => (6, 1)
  | (7, 3) => (5, 1)

instance : Fact (Diagram.IsPlanarPairing edge) := ⟨by decide +kernel⟩

/-- The diagram of the closure of the commutator word: its crossings are the letters of the word,
the darts `0` and `2` of a crossing lie on the strand that comes to the letter from the left and
the darts `1` and `3` on the strand that comes from the right. -/
def diagram : PD :=
  ⟨8, edge, by decide, by decide,
    PD.overOfOdd ![true, true, true, true, false, false, false, false],
    PD.overOfOdd_rot _, 0⟩

/-- The direction of the diagram: every strand leaves its crossing at the darts `0` and `1`. -/
def orientation : diagram.Orientation :=
  ⟨fun d => decide (d.2 = 0 ∨ d.2 = 1), by decide, by decide, fun i => i.elim0⟩

/-- The passage of each dart of the diagram. -/
def slot (d : diagram.Dart) : Fin 16 :=
  if d.2 = 0 ∨ d.2 = 2 then (![0, 10, 9, 13, 2, 6, 5, 15] : Fin 8 → Fin 16) d.1
  else (![11, 1, 12, 8, 7, 3, 14, 4] : Fin 8 → Fin 16) d.1

/-- The colours of a Fox colouring of the diagram modulo `13`. -/
def colour : Fin 8 × ZMod 4 → ZMod 13
  | (0, 0) => 4
  | (0, 1) => 9
  | (0, 2) => 1
  | (0, 3) => 9
  | (1, 0) => 9
  | (1, 1) => 4
  | (1, 2) => 12
  | (1, 3) => 4
  | (2, 0) => 12
  | (2, 1) => 9
  | (2, 2) => 6
  | (2, 3) => 9
  | (3, 0) => 3
  | (3, 1) => 6
  | (3, 2) => 9
  | (3, 3) => 6
  | (4, 0) => 4
  | (4, 1) => 6
  | (4, 2) => 4
  | (4, 3) => 2
  | (5, 0) => 2
  | (5, 1) => 0
  | (5, 2) => 2
  | (5, 3) => 4
  | (6, 0) => 2
  | (6, 1) => 1
  | (6, 2) => 2
  | (6, 3) => 3
  | (7, 0) => 1
  | (7, 1) => 2
  | (7, 2) => 1
  | (7, 3) => 0

theorem colour_edge : ∀ d : Fin 8 × ZMod 4, colour (edge d) = colour d := by
  decide

theorem colour_opp : ∀ d : Fin 8 × ZMod 4,
    PD.overOfOdd ![true, true, true, true, false, false, false, false] d = true →
      colour (d.1, d.2 + 2) = colour d := by
  decide

theorem colour_add : ∀ d : Fin 8 × ZMod 4,
    PD.overOfOdd ![true, true, true, true, false, false, false, false] d = false →
      colour d + colour (d.1, d.2 + 2) = 2 * colour (d.1, d.2 + 1) := by
  decide

/-- A Fox colouring of the diagram modulo `13` with several colours. -/
def colouring : diagram.FoxColouring 13 :=
  ⟨colour, fun i => i.elim0, colour_edge, colour_opp, colour_add⟩

/-- **The diagram of the closure of the commutator.** A knot that meets the box in the geometric
braid of the commutator word on `2 * k + 1 ≥ 3` strands, lies outside the box in the plane of the
picture, and runs there from the top of the strand `2 * j + 1` to the top of the strand
`2 * j + 2`, from the bottom of the strand `2 * j` to the bottom of the strand `2 * j + 1`, for
`j < k`, and from the bottom of the last strand to the top of the first, has the diagram
`Braid.CommutatorClosure.diagram` when seen from the front. -/
theorem isDiagramOf {k : ℕ} (hk : 3 ≤ 2 * k + 1)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hbox : K.carrier ∩ braidBox (2 * k + 1) = geometricBraid (word (2 * k + 1) hk))
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox (2 * k + 1) → p 1 = 0)
    (hT : ∀ j : ℕ, j < k → ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * j + 1 : ℝ), 0, 1] ∧
      K 0 t = !₂[(2 * j + 2 : ℝ), 0, 1] ∧ ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1))
    (hB : ∀ j : ℕ, j < k → ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * j : ℝ), 0, 0] ∧
      K 0 t = !₂[(2 * j + 1 : ℝ), 0, 0] ∧ ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1))
    (hback : ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * k : ℝ), 0, 0] ∧ K 0 t = !₂[(0 : ℝ), 0, 1] ∧
      ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1)) :
    diagram.IsDiagramOf orientation (K.mapEquiv (Knot.rotX (-(Real.pi / 2)))) := by
  obtain ⟨a, b, htr⟩ := exists_isTraversal (strandPerm_word _ hk) hbox hT hB hback
  exact isDiagramOf_of_table (by omega) hbox hplane htr (natWord_word _ hk) hk letters_lt
    (sj := passStrand) (sl := passLetter) (τ := partner) (ov := passOver) (sgn := passSign)
    (slot := slot) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **The closure of the commutator of two full twists is knotted.** A knot in short-circuit
position for the commutator word on `2 * k + 1 ≥ 3` strands is not isotopic to the unknot. -/
theorem not_isotopic_unknot {k : ℕ} (hk : 3 ≤ 2 * k + 1)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hbox : K.carrier ∩ braidBox (2 * k + 1) = geometricBraid (word (2 * k + 1) hk))
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox (2 * k + 1) → p 1 = 0)
    (hT : ∀ j : ℕ, j < k → ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * j + 1 : ℝ), 0, 1] ∧
      K 0 t = !₂[(2 * j + 2 : ℝ), 0, 1] ∧ ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1))
    (hB : ∀ j : ℕ, j < k → ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * j : ℝ), 0, 0] ∧
      K 0 t = !₂[(2 * j + 1 : ℝ), 0, 0] ∧ ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1))
    (hback : ∃ s t : ℝ, s < t ∧ K 0 s = !₂[(2 * k : ℝ), 0, 0] ∧ K 0 t = !₂[(0 : ℝ), 0, 1] ∧
      ∀ u ∈ Ioo s t, K 0 u ∉ braidBox (2 * k + 1)) :
    ¬ K.IsotopicB Knot.unknot := fun h =>
  (isDiagramOf hk hbox hplane hT hB hback).not_isotopic_unknot_of_foxColouring colouring
    (d := ((0 : Fin 8), (0 : ZMod 4))) (d' := ((0 : Fin 8), (1 : ZMod 4))) (by decide)
    ((K.isotopic_mapEquiv_rotX _).symm.trans h)

/-- The serpentine closure of the commutator word on three strands is knotted. -/
theorem not_isotopic_serpentine_unknot (hw : strandPerm (word 3 le_rfl) = 1) :
    ¬ (Serpentine.serpentine (word 3 le_rfl) hw).IsotopicB Knot.unknot :=
  not_isotopic_unknot (k := 1) le_rfl (Serpentine.serpentine_carrier_inter_braidBox _ hw)
    (fun p hp hbox => by
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      exact Serpentine.curve_apply_one_of_notMem hw hbox)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using Serpentine.serpentine_arc_top _ hw)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using Serpentine.serpentine_arc_bottom _ hw)
    (by simpa using Serpentine.serpentine_arc_back _ hw)

end CommutatorClosure

end Braid
