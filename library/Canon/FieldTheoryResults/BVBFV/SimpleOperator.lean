/-
The simple operators on functionals of composite boundary fields.
-/
import Canon.FieldTheoryResults.BVBFV.SideForm
import Mathlib.RingTheory.LaurentSeries

/-!
# Simple operators

A simple operator on functionals of composite boundary fields replaces some fields at a point of one
part of the boundary by one composite field, multiplied by a smooth form.  Without derivative it is
the `•`-multiplication with a local functional.

## Main definitions

* `FieldTheoryResults.BVBFV.simpleOperator`: the simple operators.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The ways to divide a word with letters of degree `c` into two words, with the sign of moving
the letters of the first one to the front. -/
def wordSplits (R : Type) [Ring R] (c : ℤ) : List ι → List (List ι × List ι × R)
  | [] => [([], [], 1)]
  | i :: I => (wordSplits R c I).flatMap fun s =>
      [(i :: s.1, s.2.1, s.2.2), (s.1, i :: s.2.1, koszulSign R c (c * s.1.length) * s.2.2)]

/-- The ways to take some letters `K`, but not all, out of one of the words `Is`, with the sign of
moving them to the right of the composite fields of these words. -/
def lettersOut (R : Type) [Ring R] (n : ℕ) (inA : Bool) :
    List (List ι) → List (List (List ι) × List ι × R)
  | [] => []
  | I :: Is =>
      let c : ℤ := if inA then (n : ℤ) - 1 else 1
      (((wordSplits R c I).filter fun s => s.1 ≠ [] ∧ s.2.1 ≠ []).map fun s =>
        (s.1 :: Is, s.2.1, koszulSign R (c * s.2.1.length)
          (Is.map fun I' => compositeDegree n inA I'.length).sum * s.2.2)) ++
        (lettersOut R n inA Is).map fun s => (I :: s.1, s.2)

variable [T2Space N] [CompactSpace N]

/-- The value of a simple operator when the composite fields `S` are multiplied and `rest` is left
to `F`: that of `F` with the product of the coefficient and these fields in the place of the field
of `J`.  Without derivative the terms on the diagonals are added, in which one of the fields of `S`
is put together from one of the operator and one of `F`. -/
def multipliedValue (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (S rest : List (compositeSpace n N ι ρ aPart deg).Point) : LaurentSeries ℂ :=
  valueAtField oN inA J (S.foldl timesField (1, L (S.map fieldWord))) F rest +
    if J = [] then ((lettersOut (LaurentSeries ℂ) n inA (S.map fieldWord)).map fun d =>
      valueAtField oN inA d.2.1 (S.foldl timesField (d.2.2, L d.1)) F rest).sum
    else 0

/-- **A simple operator**, `∫ L^J_{I¹ … Iʳ} [𝔸^{I¹}] ⋯ [𝔸^{Iʳ}] δ^{|J|}/δ𝔸^J` summed over the words
`I¹, …, Iʳ`, on the part of the boundary where `𝔸` is fixed, or the same with `𝔹` on the other part;
the coefficients `L` are smooth forms there.  The derivative is paired with the composite field of
the word `J`.  Without derivative `F` is `•`-multiplied by `∫ L_{I¹ … Iʳ} [𝔸^{I¹}] ⋯ [𝔸^{Iʳ}]`:
besides their graded product there are the terms on the diagonals, in which one of these composite
fields is put together with one of `F`.  For instance `∫ [𝔸^I] δ/δ𝔸^I` counts the fields `[𝔸^I]`
(`FieldTheoryResults.BVBFV.simpleOperator_count`), and for `n > 0` a derivative after a simple operator obeys
the Leibniz rule (`FieldTheoryResults.BVBFV.derivative_simpleOperator`).  Because of the terms on the
diagonals, for `i ≠ j` and `n > 0` the operator `∫ f δ²/δ𝔸^iδ𝔸^j` acts on the product of `∫ u [𝔸^i]`
and a formal functional `F` as expected: it hits each factor once, or `F` alone
(`FieldTheoryResults.BVBFV.secondDerivative_simpleOperator`).

See more: cmr-perturbative-quantum-gauge p.56
See more: cmr-perturbative-quantum-gauge p.57
See more: cmr-perturbative-quantum-gauge p.52
Convention: `F` may be any function of lists of fields, not only a state; the product `•` of p.52 has terms on the diagonals; `L` is a real Taylor coefficient, which counts each set of composite fields once, and not once for each order of factors and letters; the parameters of the fields stand to its left. -/
def simpleOperator (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) : LaurentSeries ℂ :=
  ((splits (LaurentSeries ℂ) l).map fun s => s.2.2 *
    if ∀ x ∈ s.1, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then
      multipliedValue oN inA J L F s.1 s.2.1
    else 0).sum

end FieldTheoryResults.BVBFV
