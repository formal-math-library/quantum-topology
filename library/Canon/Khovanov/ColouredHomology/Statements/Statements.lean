/-
Coloured Khovanov homology is an invariant of framed links and tangles that categorifies the
coloured Jones polynomial.
-/
import Canon.BarNatan.OrientedTangle
import Canon.Diagram.BlackboardDiagram
import Canon.Khovanov.ColouredHomology.KauffmanLins
import Canon.Khovanov.ColouredTangle
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Logic.Relation

/-!
# The theorem on coloured Khovanov homology
-/

open BarNatan

namespace Diagram

namespace PD

/-- **Coloured Khovanov homology from categorified Jones–Wenzl projectors.**  Over the rationals,
with differentials of degree `+1`, `categorifiedProjector ℚ _ n` is, on every number `n ≥ 1` of
strands, a categorified Jones–Wenzl projector.  It is unique up to homotopy equivalence: every
complex is homotopy equivalent to it that is zero in positive degrees, has the unshifted identity
tangle as a summand in degree `0` and a turnback in every other summand, and is contractible under
turnbacks.

For a colour `m ≥ 1` on all strands, the coloured complex of an oriented tangle diagram, which has
Cooper and Krushkal's projectors, zero in negative degrees, on its arcs, is an invariant of framed
tangles up to homotopy equivalence: it is the same for any two diagrams that are joined by
Reidemeister moves of all three kinds and have the same writhe.  Two diagrams of one framed tangle,
which has the blackboard framing of both, are always such diagrams.  As all strands have one colour,
the writhe of the whole diagram is enough: strand by strand it may differ.

Let `L` be a framed oriented link with a colour `n i ≥ 1` on each component, `(P, o)` a diagram
of it with the blackboard framing and `cut` a choice of cut points, the projector of its colour
being glued into each cut.
Then:

* the bigraded homology does not change when the link is replaced by one isotopic to it as a
  framed oriented link, or the diagram or the cut points by other choices;
* every `H^{i,j}` is finite-dimensional, for every `j` only finitely many of them are nonzero,
  and the `j` with a nonzero one are bounded above;
* the Kauffman–Lins evaluation is a Laurent polynomial with integer coefficients, and its
  coefficient at `q ^ j` is the alternating sum over `i` of the dimensions of the `H^{i,j}`.

Catalogue: qt-thm-w-coloured-khovanov-homology-from-categorified-jon

First proved or stated (we believe): Cooper, Krushkal (2012), Categorification of the Jones–Wenzl projectors; Rozansky (2014), An infinite torus braid yields a categorified Jones–Wenzl projector (bounded-above projector, high-twist approximation).
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16 -/
theorem coloured_khovanov_homology :
    (∀ n : ℕ, 0 < n →
      IsCategorifiedProjector (Or.inl rfl)
          (categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) n) ∧
        ∀ (C : CochainComplex (CategoryTheory.Mat_ (ShiftedDotted ℚ (n + n))) ℤ)
          (hC : ∀ p : ℤ, 0 < p → CategoryTheory.Limits.IsZero (C.X p)) (x : (C.X 0).ι),
          ((C.X 0).X x).shift = 0 → IsIdentityTangle ((C.X 0).X x) →
          (∀ y : Σ p, (C.X p).ι, y ≠ ⟨0, x⟩ → IsTurnbackTangle ((C.X y.1).X y.2)) →
          IsContractibleUnderTurnbacks (Or.inl rfl) C ⟨0, hC⟩ →
            Nonempty (HomotopyEquiv C
              (categorifiedProjector ℚ (c := ComplexShape.up ℤ) (Or.inl rfl) n))) ∧
    (∀ m : ℕ, 0 < m → ∀ (s : List Bool) (T T' : OrientedTangleDiagram s),
      Relation.EqvGen (fun U U' => U.Iso U' ∨ OrientedTangleDiagram.RMove U U') T T' →
        (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative →
        Nonempty (HomotopyEquiv (T.colouredTangleComplex ℚ m) (T'.colouredTangleComplex ℚ m))) ∧
    ∀ (k : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (n : Fin k → ℕ)
      (hn : ∀ i, 0 < n i) (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k)
      (cut : P.CutPoints o),
      P.IsBlackboardDiagramOf o L e →
        (∀ (L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (P' : PD) (o' : P'.Orientation)
            (e' : P'.Component ≃ Fin k) (cut' : P'.CutPoints o'),
            L.IsotopicB L' → P'.IsBlackboardDiagramOf o' L' e' → ∀ i j,
              Nonempty
                (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j ≃ₗ[ℚ]
                  colouredHomology ℚ e' n hn cut' (c := ComplexShape.up ℤ) (Or.inl rfl) i j)) ∧
        (∀ i j, Module.Finite ℚ
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)) ∧
        (∀ j, {i | Nontrivial
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)}.Finite) ∧
        BddAbove {j | ∃ i, Nontrivial
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j)} ∧
        ∃ p : LaurentPolynomial ℤ,
          (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
            ∀ j, p.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ
              (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j) := sorry

end PD

end Diagram
