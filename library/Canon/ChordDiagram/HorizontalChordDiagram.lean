/-
Horizontal chord diagrams on vertical strands and their equivalence under deformations that keep
every chord horizontal.
-/
import Canon.ChordDiagram.Horizontal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Horizontal chord diagrams

A horizontal chord diagram on `n` strands consists of finitely many level segments in the box,
each with its two ends on two of the `n` upward vertical intervals, and no point of an interval
carries two of these ends.  Each segment is given by its two strands and its height.  Moving
the heights continuously, without ever making two ends meet, deforms one diagram into another.

## Main definitions

* `ChordDiagram.HorizontalChordDiagram n`: horizontal chord diagrams on `n` strands.
* `ChordDiagram.HorizontalChordDiagram.IsEquivalent`: equivalence by deformations through
  horizontal diagrams.
* `ChordDiagram.HorizontalChordDiagram.ofWord w`: the diagram with one chord on each level that
  a list of chords describes from the top.

The criterion for equivalence by the order of the chords on each strand, the resulting setoid and
the link with the algebra of horizontal chord diagrams are in
`Canon.Lemmas.ChordDiagram.HorizontalDeformation`.
-/

noncomputable section

open Set

namespace ChordDiagram

variable {n : ℕ}

/-- The two chords have a strand in common. -/
def Chord.Meets (c d : Chord n) : Prop := ∃ i, i ∈ c.1 ∧ i ∈ d.1

/-- Chords with the strands `σ`, placed at the heights `h`, form a diagram: the heights are in
the open interval `(0, 1)`, and two chords with a common strand have different heights, so that
their ends on that strand are different. -/
def IsSeparated {m : ℕ} (σ : Fin m → Chord n) (h : Fin m → ℝ) : Prop :=
  (∀ a, h a ∈ Ioo (0 : ℝ) 1) ∧ ∀ a b, a ≠ b → (σ a).Meets (σ b) → h a ≠ h b

/-- A horizontal chord diagram on `n` strands: a tangle chord diagram whose skeleton is formed by
`n` vertical intervals, all oriented upwards, and whose chords are all horizontal.  The intervals
are numbered by `Fin n` and are parametrised by the height in `[0, 1]`; the chord `a` joins the
two distinct strands `strands a` at the height `height a`, strictly between the ends of the
intervals, and no two chords have an end in common.

See more: cdm-vassiliev-book p.161
See more: cdm-vassiliev-book p.161
Convention: a chord is given by its height in `(0, 1)` and its two strands, so it is horizontal by construction; the chords carry numbers, which equivalence forgets. -/
structure HorizontalChordDiagram (n : ℕ) where
  /-- The number of chords. -/
  numChords : ℕ
  /-- The two strands that a chord joins. -/
  strands : Fin numChords → Chord n
  /-- The height of a chord. -/
  height : Fin numChords → ℝ
  /-- The chords lie inside the box and their ends are distinct. -/
  isSeparated : IsSeparated strands height

namespace HorizontalChordDiagram

/-- Two horizontal chord diagrams on `n` strands are equivalent: the first is deformed into the
second, the chord `a` becoming the chord `e a` on the same strands, by moving the heights
continuously for the times in `[0, 1]` in such a way that at every moment they form a horizontal
chord diagram.

See more: cdm-vassiliev-book p.161
See more: cdm-vassiliev-book p.161
Convention: a deformation is a continuous motion of the heights over `[0, 1]`; the strands of a chord cannot change. -/
def IsEquivalent (D E : HorizontalChordDiagram n) : Prop :=
  ∃ (e : Fin D.numChords ≃ Fin E.numChords) (H : ℝ → Fin D.numChords → ℝ),
    (∀ a, E.strands (e a) = D.strands a) ∧ ContinuousOn H (Icc 0 1) ∧ H 0 = D.height ∧
      (∀ a, H 1 a = E.height (e a)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsSeparated D.strands (H s)

/-- The diagram with one chord on each level whose chords, read from the top level to the bottom
level, are the entries of the list `w`. -/
def ofWord (w : List (Chord n)) : HorizontalChordDiagram n where
  numChords := w.length
  strands := w.get
  height a := ((w.length : ℝ) - a) / (w.length + 1)
  isSeparated := by
    refine ⟨fun a => ?_, fun a b hne _ h => hne (Fin.ext ?_)⟩
    · have ha : (a : ℝ) + 1 ≤ (w.length : ℝ) := mod_cast a.isLt
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_one (by positivity)]
      constructor <;> linarith
    · rw [div_left_inj' (by positivity)] at h
      exact Nat.cast_injective (R := ℝ) (sub_right_inj.1 h)

end HorizontalChordDiagram

end ChordDiagram

end
