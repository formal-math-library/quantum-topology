/-
The combinatorial Kontsevich integral of framed links: statements.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Kontsevich.FramedLink

/-!
# The combinatorial Kontsevich integral of framed links: statements

* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_invariant`: for an even
  Drinfeld associator the normalised combinatorial integral depends only on the framed oriented
  link that a diagram presents, and every framed link is presented by a diagram.
* `Kontsevich.ParenthesizedDiagram.combinatorialIntegral_associator_independent`: any two
  associators give the same integral, and the same normalised integral.
* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_framedLinkIntegral`: over
  the complex numbers the normalised integral is the framed Kontsevich integral.
-/

open scoped Manifold

namespace Kontsevich.ParenthesizedDiagram

/-- **Invariance of the combinatorial Kontsevich integral for framed links.**  Let `φ` be an
even Drinfeld associator over a field of characteristic zero and `Φ = φ(t₁₂, t₂₃)`.  Two
decomposed parenthesised diagrams that present framed oriented links which are isotopic as
framed links, component by component, have the same normalised combinatorial integral; and every
framed oriented link is presented by such a diagram, so that the normalised integral is an
invariant of framed oriented links.

Catalogue: qt-thm-w-invariance-of-the-combinatorial-kontsevich-integ
First proved or stated (we believe): Cartier (1993), Construction combinatoire des invariants de Vassiliev-Kontsevich des nœuds [Knizhnik–Zamolodchikov associator, outline]; Le, Murakami (1995), Representation of the category of tangles by Kontsevich's iterated integral [Knizhnik–Zamolodchikov associator]; Le, Murakami (1996), The universal Vassiliev-Kontsevich invariant for framed oriented links [other associators]. -/
theorem normalizedCombinatorialIntegral_invariant {K : Type*} [Field K] [CharZero K]
    (φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)))
    (hφ : Associator.IsDrinfeldSeries φ) (heven : Associator.IsEven φ) (k : ℕ) :
    (∀ (D D' : ParenthesizedDiagram k)
        (L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      D.Presents L → D'.Presents L' → L.toLink.IsotopicB L'.toLink → L.framing = L'.framing →
        D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries K φ) =
          D'.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries K φ)) ∧
      ∀ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
        ∃ D : ParenthesizedDiagram k, D.Presents L := by
  sorry

/-- **Associator independence of the combinatorial Kontsevich integral.**  Any two associators
give every framed oriented link `L` the same combinatorial integral.  The link has decomposed
diagrams, and for any two of them, `D` and `D'`, the values `Z_Φ(D)` and `Z_Φ'(D')` agree when `D`
and `D'` have equally many maxima on every component, in particular on one and the same diagram;
the normalised values agree for any two diagrams of `L`.

Catalogue: qt-thm-w-associator-independence-of-the-combinatorial-kon

First proved or stated (we believe): Le, Murakami (1996), The universal Vassiliev-Kontsevich invariant for framed oriented links.
See more: cdm-vassiliev-book p.315
Convention: without normalisation the value depends on the numbers of maxima of the diagram, for every single associator, so two diagrams are compared when these agree. -/
theorem combinatorialIntegral_associator_independent {K : Type*} [Field K] [CharZero K]
    (Φ Φ' : StrandChord.CompletedChordAlgebra K (Fin 3))
    (hΦ : StrandChord.IsAssociator K Φ) (hΦ' : StrandChord.IsAssociator K Φ') (k : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (∃ D : ParenthesizedDiagram k, D.Presents L) ∧
      ∀ D D' : ParenthesizedDiagram k, D.Presents L → D'.Presents L →
        ((∀ c, D.numMaxima c = D'.numMaxima c) →
          D.combinatorialIntegral Φ = D'.combinatorialIntegral Φ') ∧
        D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' := by
  sorry

/-- **The combinatorial Kontsevich integral from an even associator equals the Kontsevich
integral.**  For every even Drinfeld associator over `ℂ` and every framed oriented link, the
normalised combinatorial integral of any diagram of the link is the normalised framed Kontsevich
integral of the link.

Catalogue: qt-thm-w-combinatorial-kontsevich-integral-from-an-even-a
First proved or stated (we believe): Le, Murakami (1995), Representation of the category of tangles by Kontsevich's iterated integral [for the Knizhnik–Zamolodchikov associator]; Le, Murakami (1996), The universal Vassiliev-Kontsevich invariant for framed oriented links [other associators, via associator independence; preprint 1994]. -/
theorem normalizedCombinatorialIntegral_eq_framedLinkIntegral
    (φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))
    (hφ : Associator.IsDrinfeldSeries φ) (heven : Associator.IsEven φ) (k : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (∃ D : ParenthesizedDiagram k, D.Presents L) ∧
      ∀ D : ParenthesizedDiagram k, D.Presents L →
        D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ) =
          Kontsevich.framedLinkIntegral L := by
  sorry

end Kontsevich.ParenthesizedDiagram
