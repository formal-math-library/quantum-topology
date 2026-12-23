/-
The cost of the part of a placed pattern selected by a colour.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Splice

/-!
# The cost of a colour

A colour selects the points and the gaps between neighbouring crossings where it is one. Its cost
is their number of points, then their lengths and barriers, then the number of the gaps. A
candidate is a colour of a locus, normalised to vanish on the rim when the locus is a circle.

## Main definitions

* `SmithConjecture.Exchange.colourWeight`, `SmithConjecture.Exchange.colourEnergy`,
  `SmithConjecture.Exchange.colourGaps`, `SmithConjecture.Exchange.colourCost`: the cost.
* `SmithConjecture.Exchange.IsCandidate`, `SmithConjecture.Exchange.IsInnermost`: candidates.

## Main results

* `SmithConjecture.Exchange.IsInnermost.splice`: an innermost candidate and the complement of
  another at its locus form a splice.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- The height of the first crossing on the arc at `y`, or of its far end. -/
def firstGap (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (F : Finset V) (y : Finset V × ℤ) : ℝ :=
  (insert 1 ((onChord P t Q s F y).image (meetParam P t Q s))).min' (insert_nonempty _ _)

/-- The height of the next crossing on the arc of a crossing, or of its far end. -/
def nextGap (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (c : ArcPair V) : ℝ :=
  (insert 1 (({d ∈ onChord P t Q s c.1 c.2.1 | meetParam P t Q s c < meetParam P t Q s d}).image
    (meetParam P t Q s))).min' (insert_nonempty _ _)

/-- The total length of the gaps where a colour is one. -/
def colourLength (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (f : Finset V × ℤ → ZMod 2) (J : ArcPair V → ZMod 2) : ℝ :=
  ∑ q ∈ P.arcs, chordAt t q.1 q.2 (P.partner q.1 q.2) *
    ((if f q.2 = 1 then firstGap P t Q s q.1 q.2 else 0) +
      ∑ c ∈ onChord P t Q s q.1 q.2,
        if before P t Q s f J c + J c = 1 then nextGap P t Q s c - meetParam P t Q s c else 0)

/-- The number of points where a colour is one. -/
def colourWeight (P : K.Pattern) (f : Finset V × ℤ → ZMod 2) : ℕ :=
  {x ∈ P.pts | f x = 1}.card

/-- The lengths and barriers where a colour is one. -/
def colourEnergy (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (f : Finset V × ℤ → ZMod 2) (J : ArcPair V → ZMod 2) : ℝ :=
  colourLength P t Q s f J + ∑ x ∈ P.pts with f x = 1, barrier (t x)

/-- The number of the gaps where a colour is one. -/
def colourGaps (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (f : Finset V × ℤ → ZMod 2) (J : ArcPair V → ZMod 2) : ℕ :=
  {q ∈ P.arcs | f q.2 = 1}.card +
    {c ∈ crossings P t Q s | before P t Q s f J c + J c = 1}.card

/-- The cost of a colour: weight, energy, number of gaps. -/
def colourCost (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (f : Finset V × ℤ → ZMod 2) (J : ArcPair V → ZMod 2) : ℕ ×ₗ ℝ ×ₗ ℕ :=
  toLex (colourWeight P f, toLex (colourEnergy P t Q s f J, colourGaps P t Q s f J))

/-- A colour of a locus, zero on the rim if the locus meets no boundary triangle. -/
structure IsCandidate (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) (γ : Finset (ArcPair V)) (f : Finset V × ℤ → ZMod 2) : Prop where
  isLocus : IsLocus P t Q s γ
  isColour : IsColour P t Q s f (jumpOf γ)
  rim : (∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1) →
    ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → f x = 0

/-- A candidate of the second pattern that costs no more than any of the first at its locus and
selects no other crossing. -/
structure IsInnermost (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) (γ : Finset (ArcPair V)) (b : Finset V × ℤ → ZMod 2) : Prop where
  isLocus : IsLocus P t Q s γ
  isCandidate : IsCandidate Q s P t (γ.image flipPair) b
  cost_le : ∀ f, IsCandidate P t Q s γ f →
    colourCost Q s P t b (jumpOf (γ.image flipPair)) ≤ colourCost P t Q s f (jumpOf γ)
  before_eq_zero : ∀ d ∈ crossings P t Q s, d ∉ γ →
    before Q s P t b (jumpOf (γ.image flipPair)) (flipPair d) = 0

/-- An innermost candidate and the complement of a colour at its locus form a splice. -/
theorem IsInnermost.splice {P Q : K.Pattern} {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)}
    {f b : Finset V × ℤ → ZMod 2} (hb : IsInnermost P t Q s γ b) (h : Setting P t Q s)
    (hf : IsColour P t Q s f (jumpOf γ)) : Splice P t Q s γ (fun x => f x + 1) b :=
  ⟨h, hb.isLocus, hf.add_const 1, hb.isCandidate.isColour,
    fun d hd hn _ => hb.before_eq_zero d hd hn⟩

end SmithConjecture.Exchange
