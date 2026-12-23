/-
The Jones polynomial, the all-A ribbon graph and the Turaev genus.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.ConnectedSumClosure
import Canon.Diagram.Prime
import Canon.Diagram.Reduced
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Diagram.TuraevGenus.Genus
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.LinkPoly.Jones
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Jones polynomial, the all-A ribbon graph and the Turaev genus

The theorems of Dasbach, Futer, Kalfagianni, Lin and Stoltzfus: the Kauffman bracket of a link
diagram is an evaluation of the Bollobás–Riordan polynomial of its all-`A` ribbon graph, the
Turaev genus bounds the span of the Jones polynomial with equality for adequate diagrams, and
genus zero characterises connected sums of alternating diagrams.

Link diagrams are codes `Diagram.PD`; the Jones polynomial `LinkPoly.jones` is a Laurent
polynomial in `t ^ (1 / 2)`, so its span in `t` is half of its breadth.
-/

namespace Diagram

namespace PD

open LinkPoly LaurentPolynomial

/-- Let `D` be a non-empty link diagram, possibly without crossings or in several pieces, and let
`G` be its all-`A` ribbon graph, with `V` vertices, `E` edges and `k` components; the diagram has
a checkerboard colouring, and any one serves to build `G`.  In the field `ℚ(A)`, the field of
fractions of `ℤ[A, A⁻¹]`, the bracket with `⟨○⟩ = 1` is
`A ^ (E - 2 V + 2 k) * δ ^ (k - 1) * C(G; -A ^ 4, A ^ (-2) * δ, δ ^ (-2))` with
`δ = -A ^ 2 - A ^ (-2)`; for a connected diagram this is the formula with `k = 1`.  The exponent
of the last variable of `C` is the genus, so this is `R(G; -A ^ 4, A ^ (-2) * δ, δ⁻¹)` for the
polynomial `R` written with the exponent `k - bc + n`, twice the genus.

Catalogue: qt-thm-w-kauffman-bracket-as-a-specialisation-of-the-boll
First proved or stated (we believe): Dasbach, Futer, Kalfagianni, Lin, Stoltzfus (2008), The Jones polynomial and graphs on surfaces. -/
theorem unitCircleBracket_eq_bollobasRiordan (D : PD) (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
      ∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
        let G := D.allARibbonGraph χ hχ
        let V : ℤ := (Nat.card (D.Circle fun _ : Fin D.numCrossings => false) : ℤ)
        let E : ℤ := (Nat.card G.Edge : ℤ)
        let k : ℤ := (G.underlyingGraph.numComponentsB : ℤ)
        let A : FractionRing ℤ[T;T⁻¹] := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)
        let δ : FractionRing ℤ[T;T⁻¹] := -A ^ 2 - A ^ (-2 : ℤ)
        let R : FractionRing ℤ[T;T⁻¹] :=
          MvPolynomial.aeval ![-A ^ 4, A ^ (-2 : ℤ) * δ, δ⁻¹ ^ 2] G.bollobasRiordan
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (unitCircleBracket D) =
            A ^ (E - 2 * V + 2 * k) * δ ^ (k - 1) * R ∧
          (D.IsConnected →
            algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (unitCircleBracket D) =
              A ^ (E - 2 * V + 2) * R) :=
  sorry

/-- Let `D` be a non-empty link diagram with an orientation `o`.  The Jones polynomial of the
link that it draws is not zero, and its span is unchanged by another choice of orientations and
by passing to the mirror image.  When `D` is connected, its Turaev surface, the all-`A` ribbon
graph with every boundary circle capped, is connected of genus `g_T(D)`, where
`2 g_T(D) = 2 + c - s_A - s_B`, and the span in `t` of the Jones polynomial is at most
`c - g_T(D)`.

Catalogue: qt-thm-w-turaev-genus-bound-on-the-span-of-the-jones-poly
First proved or stated (we believe): Turaev (1987), A simple proof of the Murasugi and Kauffman theorems on alternating links (span bound); Dasbach, Futer, Kalfagianni, Lin, Stoltzfus (2008), The Jones polynomial and graphs on surfaces (ribbon graph description of the Turaev genus). -/
theorem breadth_jones_le_numCrossings_sub_turaevGenus (D : PD)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) (o : D.Orientation) :
    jones D o ≠ 0 ∧
      (∀ o' : D.Orientation, (jones D o').breadth = (jones D o).breadth) ∧
      (∀ o' : D.mirror.Orientation, (jones D.mirror o').breadth = (jones D o).breadth) ∧
      (D.IsConnected →
        2 * D.turaevGenus =
            2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
              D.numCircles (fun _ : Fin D.numCrossings => true) ∧
          (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
          (∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
            (D.allARibbonGraph χ hχ).underlyingGraph.numComponentsB = 1 ∧
              ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
          ∀ s : ℕ, (jones D o).breadth = (s : WithBot ℕ) →
            (s : ℚ) / 2 ≤ (D.numCrossings : ℚ) - (D.turaevGenus : ℚ)) :=
  sorry

/-- Let `D` be a connected diagram of an oriented link, with `c` crossings, and let `s_A`, `s_B`
be the numbers of circles of its all-`A` and all-`B` states.  Its Turaev genus `g_T(D)` is
`(2 + c - s_A - s_B) / 2`, the genus of the Turaev surface, and the Jones polynomial of the link
is not zero.  In the bracket with `⟨○⟩ = 1` the greatest exponent `M` of `A` is at most
`c + 2 s_A - 2`, and equal to it when `D` is `A`-adequate; the least exponent `m` is at least
`-c - 2 s_B + 2`, and equal to it when `D` is `B`-adequate.  So for an adequate `D` the span of
the bracket is `M - m = 2 c + 2 s_A + 2 s_B - 4`, and the span in `t` of the Jones polynomial,
which is half of the breadth of `LinkPoly.jones`, is `c - g_T(D)`, that is
`(c + s_A + s_B - 2) / 2`.

Catalogue: qt-thm-w-span-of-the-jones-polynomial-for-adequate-diagra
First proved or stated (we believe): Kauffman (1987), State models and the Jones polynomial [bounds on the extreme exponents]; Lickorish, Thistlethwaite (1988), Some links with non-trivial polynomials and their crossing-numbers [equality for adequate diagrams]. -/
theorem breadth_jones_of_isAdequate (D : PD) (o : D.Orientation) (hc : D.IsConnected) :
    2 * D.turaevGenus =
        2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
          D.numCircles (fun _ : Fin D.numCrossings => true) ∧
      (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
      (∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
        ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
      jones D o ≠ 0 ∧
      (∃ M m : ℤ,
        IsGreatest {n : ℤ | (unitCircleBracket D).coeff n ≠ 0} M ∧
        IsLeast {n : ℤ | (unitCircleBracket D).coeff n ≠ 0} m ∧
        M ≤ (D.numCrossings : ℤ) + 2 * D.numCircles (fun _ : Fin D.numCrossings => false) - 2 ∧
        (D.IsAAdequate →
          M = (D.numCrossings : ℤ) + 2 * D.numCircles (fun _ : Fin D.numCrossings => false) - 2) ∧
        -(D.numCrossings : ℤ) - 2 * D.numCircles (fun _ : Fin D.numCrossings => true) + 2 ≤ m ∧
        (D.IsBAdequate →
          m = -(D.numCrossings : ℤ) - 2 * D.numCircles (fun _ : Fin D.numCrossings => true) + 2) ∧
        (D.IsAdequate →
          M - m = 2 * (D.numCrossings : ℤ) +
            2 * D.numCircles (fun _ : Fin D.numCrossings => false) +
              2 * D.numCircles (fun _ : Fin D.numCrossings => true) - 4)) ∧
      (D.IsAdequate → ∃ s : ℕ, (jones D o).breadth = (s : WithBot ℕ) ∧
        (s : ℚ) / 2 = (D.numCrossings : ℚ) - (D.turaevGenus : ℚ) ∧
        (s : ℚ) / 2 = ((D.numCrossings : ℚ) + D.numCircles (fun _ : Fin D.numCrossings => false) +
          D.numCircles (fun _ : Fin D.numCrossings => true) - 2) / 2) :=
  sorry

/-- For a connected link diagram `D` the Turaev genus `(2 + c - s_A - s_B) / 2` is a non-negative
integer, the genus of the Turaev surface.  It is zero if `D` is alternating; conversely a prime
diagram of genus zero is alternating, so for prime `D` genus zero is the same as alternating; in
general `D` has genus zero exactly when it is a diagrammatic connected sum of alternating
diagrams.

Catalogue: qt-thm-w-turaev-genus-zero-characterises-alternating-diag
First proved or stated (we believe): Turaev (1987), A simple proof of the Murasugi and Kauffman theorems on alternating links. -/
theorem turaevGenus_eq_zero_iff (D : PD) (hc : D.IsConnected) :
    (0 ≤ D.turaevGenus ∧
      2 * D.turaevGenus =
        2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
          D.numCircles (fun _ : Fin D.numCrossings => true) ∧
      (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
      ∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
        ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
      (D.IsAlternating → D.turaevGenus = 0) ∧
      (D.IsPrime → D.turaevGenus = 0 → D.IsAlternating) ∧
      (D.IsPrime → (D.turaevGenus = 0 ↔ D.IsAlternating)) ∧
      (D.turaevGenus = 0 ↔
        D.IsConnectedSumOf fun D' => D'.IsConnected ∧ D'.IsAlternating) :=
  sorry

end PD

end Diagram
