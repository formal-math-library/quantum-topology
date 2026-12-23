/-
The combinatorial Kontsevich integral of a link is its Kontsevich integral: statement.
-/
import Canon.ChordDiagram.Deframing
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Kontsevich.Integral
import Canon.StrandChord.KZAssociator
import Mathlib.LinearAlgebra.SModEq.Basic

/-!
# The combinatorial and the analytic Kontsevich integral

* `FurtherTheorems.CombinatorialKontsevich.combinatorialIntegral_sModEq_integral`: computed with the
  Knizhnik–Zamolodchikov associator, the combinatorial integral of a link is the Kontsevich
  integral, modulo the chord diagrams with an isolated chord.
-/

open scoped Manifold

namespace FurtherTheorems.CombinatorialKontsevich

open Kontsevich ChordDiagram

/-- **The combinatorial Kontsevich integral is the Kontsevich integral.**  Let `L` be an oriented
link in `ℝ³` with `n` components, in Morse position with respect to the height.  It has a
decomposed parenthesised diagram `D` with as many maxima on every component, and for every such
diagram the combinatorial integral of `D`, built from the Knizhnik–Zamolodchikov associator, is the
Kontsevich integral `Z(L)`.

Both are series of chord diagrams on `n` circles, and their terms are compared in each degree.  The
term of `Z(L)` is given modulo the diagrams with an isolated chord, and is represented here by its
deframing.

Convention: `Z(L)` is unframed, so the equality is read modulo the diagrams with an isolated chord; `D` presents `L` up to isotopy, with as many maxima on each component, since both sides change when a maximum is added.

Catalogue: qt-thm-w-part-le-murakami-combinatorial-kontsevich-1 -/
theorem combinatorialIntegral_sModEq_integral {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsMorse) :
    (∃ (D : ParenthesizedDiagram n) (f : Fin n → ℤ), D.Presents ⟨L, f⟩ ∧
      ∀ c, numCritical L c = 2 * D.numMaxima c) ∧
    ∀ (D : ParenthesizedDiagram n) (f : Fin n → ℤ), D.Presents ⟨L, f⟩ →
      (∀ c, numCritical L c = 2 * D.numMaxima c) →
      ∀ m, (D.combinatorialIntegral StrandChord.kzAssociator m : Space ℂ n) ≡
        unframedSection ℂ n (integral L m) [SMOD Submodule.span ℂ
          {x : Space ℂ n | ∃ E : OnCircles n, E.HasIsolatedChord ∧
            x = Submodule.Quotient.mk (Finsupp.single E 1)}] := sorry

end FurtherTheorems.CombinatorialKontsevich
