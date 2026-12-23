/-
Every even tangle has a plane diagram with a code.
-/
import Canon.Lemmas.Tangle.EraseArc
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.PresentsPlanar

/-!
# Every even tangle has a diagram code

An `(m, n)`-tangle in any position is isotopic, with fixed end points, to an `(m, n)`-tangle in
generic position, and this one is presented by a code with `2 n` bottom and `2 m` top end points.

## Main results

* `Checks.TangleCodes.exists_fixedEndIsotopic_presents`: every even tangle has a code up to isotopy.
-/

namespace Checks.TangleCodes

open TangleB

variable {k l m n : ℕ} {T T' : TangleB k l}

/-- A tangle that is isotopic to an `(m, n)`-tangle with fixed end points, and has vertical ends, is
an `(m, n)`-tangle. -/
theorem isEvenTangle_of_fixedEndIsotopic (hT : T.IsEvenTangle m n) (h : T.FixedEndIsotopic T')
    (hT' : T'.HasVerticalEnds) : T'.IsEvenTangle m n := by
  refine ⟨?_, h.range_endPoint_eq ▸ hT.2.1, hT'⟩
  obtain ⟨F, hF, -, ⟨_, _, _, _, h0⟩, ⟨_, _, _, _, h1⟩⟩ := h
  rw [← h1.2.1, hF.2.1, ← h0.2.1, hT.1]

/-- **Every even tangle has a diagram code**, after an isotopy that fixes its end points. -/
theorem exists_fixedEndIsotopic_presents (hT : T.IsEvenTangle m n) :
    ∃ T' : TangleB k l, T.FixedEndIsotopic T' ∧ T'.IsEvenTangle m n ∧ T'.HasGenericProjection ∧
      ∃ (P : PD (2 * n) (2 * m)) (o : P.Orientation), P.Presents o T' := by
  obtain ⟨T', h, hM, hv⟩ := exists_fixedEndIsotopic_isMorseAt T hT.2.2
  have hT' := isEvenTangle_of_fixedEndIsotopic hT h hv
  exact ⟨T', h, hT', hM.generic, PD.exists_presents_of_isEvenTangle T' hT' hM.generic⟩

end Checks.TangleCodes
