/-
The combinatorial Kontsevich integral of a decomposed parenthesised diagram.
-/
import Canon.ChordDiagram.Completion
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.StrandChord.ClosuresRational
import Canon.Lemmas.StrandChord.GlueLinear
import Canon.StrandChord.Completion

/-!
# The combinatorial Kontsevich integral

Every level of a decomposed parenthesised diagram carries an element of the completed algebra of
chord diagrams, computed as if all strands were parallel: the exponential of half a chord at a
crossing, no chord at a maximum or a minimum, a cabled associator at a move of brackets.  The
chords of a level are drawn on short strands at the upper cut of the level.  The strands are joined
into the components along their directions, those directed upwards turned over, with the sign `-1`
for each end of a chord on them.

## Main definitions

* `Kontsevich.Level.Shape.value`: the element of a level.
* `Kontsevich.ParenthesizedDiagram.combinatorialIntegral D Φ`: the integral `Z_Φ(D)`.
* `Kontsevich.ParenthesizedDiagram.humpValue Φ`: the value `Z_Φ(H)` at the hump.
* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral D Φ`: the normalised integral.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (rMatrix pull glue)

noncomputable section

namespace Kontsevich

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace Level.Shape

/-- The cabling of three strands over consecutive words of `a`, `b` and `c` points that begin at
the place `i`: the point `p` lies over the strand of its word, and over none outside the
three words. -/
def cabling {n : ℕ} (i a b c : ℕ) (p : Fin n) : Option (Fin 3) :=
  if (p : ℕ) < i then none
  else if (p : ℕ) < i + a then some 0
  else if (p : ℕ) < i + a + b then some 1
  else if (p : ℕ) < i + a + b + c then some 2
  else none

/-- The element of a level with all strands directed the same way, on the strands through its upper
cut: `exp(u / 2)` or `exp(-u / 2)` at a crossing, `u` the chord of its two strands; no chord at
a maximum or a minimum; at a move the associator `Φ`, for `A (B C)` above, or its inverse, for
`(A B) C` above, cabled over the points of `A`, `B`, `C`. -/
def value (Φ : CompletedChordAlgebra R (Fin 3)) :
    (l : Level.Shape) → CompletedChordAlgebra R (Fin l.width)
  | crossing pos t i =>
    if h : i + 1 < (crossing pos t i).width then
      (if pos then rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, h⟩
        else (rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, h⟩)⁻¹).val
    else 1
  | cap _ _ => 1
  | cup _ _ => 1
  | move rev _ i A B C =>
    pull R (cabling i A.length B.length C.length) (if rev then Ring.inverse Φ else Φ)

end Level.Shape

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- A point of a walk is a point of a cut. -/
theorem mem_cutPoints_of_mem_walk {c : Fin k} {x : ℕ × ℕ} (hx : x ∈ D.walk c) :
    x ∈ Level.cutPoints D.dirs D.levels.length :=
  D.covers.mem_iff.1 (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨c, rfl⟩, hx⟩)

/-- Every point of a cut lies on a walk. -/
theorem findIdx_walk_lt (s : D.Strand) :
    (List.ofFn D.walk).findIdx (fun l => decide (s.1 ∈ l)) < k := by
  obtain ⟨l, hl, hs⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 s.2)
  exact (List.findIdx_lt_length_of_exists (xs := List.ofFn D.walk)
    ⟨l, hl, decide_eq_true hs⟩).trans_eq List.length_ofFn

/-- The component through a point of a cut. -/
def componentOf (s : D.Strand) : Fin k :=
  ⟨(List.ofFn D.walk).findIdx fun l => decide (s.1 ∈ l), D.findIdx_walk_lt s⟩

/-- The strands of the component `c` in the order of its direction. -/
def strandsAlong (c : Fin k) : List D.Strand :=
  (D.walk c).pmap Subtype.mk fun _ hx => D.mem_cutPoints_of_mem_walk hx

/-- The element of the level `j` on the strands of the whole diagram. -/
def levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin D.levels.length) :
    CompletedChordAlgebra R D.Strand :=
  pull R (fun s : D.Strand =>
    if h : s.1.1 = (j : ℕ) ∧ s.1.2 < D.levels[j].width then some ⟨s.1.2, h.2⟩ else none)
    (Level.Shape.value Φ D.levels[j])

/-- The elements of all levels composed, the strands directed upwards turned over with the sign
`-1` for each end of a chord on them. -/
def composite (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R D.Strand :=
  glue R (fun s => (s, 0)) (fun s => D.isUp s.1) (List.ofFn (D.levelValue Φ)).prod

/-- The **combinatorial integral** `Z_Φ(D)` of a decomposed parenthesised diagram, with any
associator `Φ` where the Kontsevich integral has `Φ_KZ`, in the completed space of chord diagrams
on `k` circles modulo the four-term relations only.

With all strands taken parallel, a crossing gives `exp(u / 2)` if it is then positive and
`exp(-u / 2)` if negative, a maximum or a minimum gives no chord, and a move gives `Φ` for
`A (B C)` above `(A B) C` and `Φ⁻¹` the other way, cabled over the three words.  The levels are
composed, the strands directed upwards are turned over, with the sign `-1` for each end of a chord
on them, and all strands are joined along their directions.  Every chord has two ends, so the signs
are those of the operations `S_k` of the book on the strands directed downwards: `-1` for each chord
between strands of opposite directions.

Parenthesised tangles with end points have
`StandardForms.AssociatorIndependence.TangleDiagram.integral`.

See more: cdm-vassiliev-book p.301
See more: le-murakami-universal-vk p.10
See more: cdm-vassiliev-book p.315
See more: le-murakami-universal-vk p.6
Convention: knots and links: outer words empty, other q-tangles have no value; `Φ` any element, a reverse move takes `Ring.inverse Φ` (`0` if not a unit); any commutative `ℚ`-algebra; framed: 4T relations only; `-1` per end on upward strands (Le–Murakami p.10), by parity the same as `S_k` on downward ones. -/
def combinatorialIntegral (Φ : CompletedChordAlgebra R (Fin 3)) :
    ChordDiagram.Space.Completed R k := fun d =>
  ⟨ChordAlgebra.closures R D.componentOf D.strandsAlong
      (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d (D.composite Φ)), by
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (GradedCompletion.component_mem d (D.composite Φ))
    · rintro _ ⟨E, hE, rfl⟩
      exact hE ▸ ChordAlgebra.closures_of_mem_degree R D.componentOf D.strandsAlong E
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro z a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ z ha⟩

/-- The **number of maxima** `m_c` of the component `c` of a decomposed diagram: the levels with a
maximum whose feet lie on `c`.  These numbers are the exponents of the normalisation.

See more: cdm-vassiliev-book p.304
See more: le-murakami-universal-vk p.10 -/
def numMaxima (c : Fin k) : ℕ :=
  (List.finRange D.levels.length).countP fun j =>
    match D.levels[j] with
    | .cap _ i => decide (((j : ℕ) + 1, i) ∈ D.walk c)
    | _ => false

/-- The value `Z_Φ(H)` of the combinatorial integral at the fixed decomposed diagram of
the hump.

See more: cdm-vassiliev-book p.304
See more: le-murakami-universal-vk p.10
See more: cdm-vassiliev-book p.315
Convention: `H` is `Kontsevich.ParenthesizedDiagram.hump`: two maxima, two minima and the one move of brackets `1 ⊗ Φ`, from `x (x (x x))` to `x ((x x) x)`; `Φ` is any element on three strands. -/
def humpValue (Φ : CompletedChordAlgebra R (Fin 3)) : ChordDiagram.Space.Completed R 1 :=
  hump.combinatorialIntegral Φ

/-- The **normalised combinatorial integral** `Ẑ_Φ(D)`: the integral `Z_Φ(D)` with the power
`Z_Φ(H) ^ (-mᵢ)` joined to the `i`-th circle by connected sum, `mᵢ` the number of maxima of the
component `i` of `D`.  It is the case without end points of the normalised integral of parenthesised
tangles, `StandardForms.AssociatorIndependence.TangleDiagram.normalizedIntegral`.

See more: cdm-vassiliev-book p.304
See more: le-murakami-universal-vk p.10
See more: cdm-vassiliev-book p.315
See more: le-murakami-ohtsuki p.9
Convention: knots and links, which are the parenthesised tangles without end points; `Φ` is any element on three strands; `Z_Φ(H)⁻¹` is `Ring.inverse`: the inverse whenever `Φ` has constant term `1`, `0` if there is none; framed: 4T relations only. -/
def normalizedCombinatorialIntegral (Φ : CompletedChordAlgebra R (Fin 3)) :
    ChordDiagram.Space.Completed R k :=
  (List.finRange k).foldr
    (fun c x => ChordDiagram.Space.Completed.connectedSum c
      (Ring.inverse (humpValue Φ) ^ D.numMaxima c) x)
    (D.combinatorialIntegral Φ)

end ParenthesizedDiagram

end Kontsevich

end
