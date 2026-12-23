/-
For framed links, the universal Vassiliev–Kontsevich invariant has rational coefficients.
-/
import Canon.ChordDiagram.Completion
import Canon.Kontsevich.FramedLink

/-!
# Rationality for framed links

Le and Murakami prove that their invariant `Ẑ_f(L)` of framed oriented links, a series of chord
diagrams with complex coefficients, has rational coefficients.
-/

open scoped Manifold

namespace FurtherTheorems.LeMurakami

/-- **Rationality of the universal Vassiliev–Kontsevich invariant of framed links.** Let `L` be a
framed oriented link in `ℝ³` with any number `k` of components. Its universal
Vassiliev–Kontsevich invariant `Ẑ_f(L)`, which is the framed Kontsevich integral corrected by a
power of `ν` on each component, is an element of `ChordDiagram.Space.Completed ℂ k`, the graded
completion of the complex vector space of chord diagrams on `k` oriented circles modulo the
four-term relations alone. It belongs to the subset of the series with rational coefficients: for
every `n` its term of degree `n` is a linear combination, with rational coefficients, of classes of
chord diagrams with `n` chords.

Catalogue: qt-thm-w-part-kontsevich-integral-lmo-1 -/
theorem framedLinkIntegral_isRational {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    Kontsevich.framedLinkIntegral L ∈ {Z : ChordDiagram.Space.Completed ℂ k | Z.IsRational} :=
  sorry

end FurtherTheorems.LeMurakami
