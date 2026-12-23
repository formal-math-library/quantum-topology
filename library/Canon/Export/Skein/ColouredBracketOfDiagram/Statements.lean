/-
The coloured bracket of a blackboard diagram is the bracket of the threaded framed link.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Diagram.Linking
import Canon.Export.Skein.ColouredLink
import Canon.Knot.LinkingNumber
import Canon.Knot.SelfLinking
import Canon.LinkPoly.MultiBracket
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coloured brackets of diagrams

The statement that the coloured Kauffman bracket of a diagram with blackboard framing is the
skein value of the framed link threaded with Chebyshev polynomials of the second kind.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

/-- **The coloured bracket of a diagram is the bracket of the threaded link.**  Let the oriented
diagram `D` represent, with its blackboard framing, the framed link `L` of space with `n`
components.  Then a bijection `κ` from the components of `D` to those of `L` has two properties.
Twice the linking numbers and framings of `L` are read off `D`: the signed crossings between two
components add up to twice the linking number of their images, and the writhe of a component is
the self-linking number of its image with its field.  And for all colours `c : {1, …, n} → ℤ` the
multi-bracket of `D` at the polynomials `S_(c (κ x))`, evaluated at `A`, is the bracket at `A` of
`L` with `S_(c i)` threaded along its component `i`: the threaded link is that multiple of the
empty link in the skein module of space, for the bands of any width along the field of `L`.

Catalogue: qt-thm-w-export-representsframed-exists-evalat-coloredbracket-eq -/
theorem RepresentsFramed.exists_evalAt_coloredBracket_eq {R : Type*} [CommRing R] (A : Rˣ)
    {D : Diagram.PD} {o : D.Orientation} {n : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hD : ∃ e, D.IsBlackboardDiagramOf o L e) :
    ∃ κ : D.Component ≃ Fin n,
      (∀ x y, x ≠ y → D.linking o x y + D.linking o y x =
        2 * L.toLink.linkingNumber (κ x) (κ y)) ∧
      (∀ (x : D.Component) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
        K.toFun 0 = L.toFun (κ x) → K.framing 0 = L.framing (κ x) →
          K.IsSelfLinkingNumber (D.linking o x x)) ∧
      ∀ (c : Fin n → ℤ) (w : ℝ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (B : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
        0 < w →
        (∀ i p, b i p = L.toFun i (2 * Real.pi * p.1) +
          (w * p.2) • L.framing i (2 * Real.pi * p.1)) →
        IsBandParametrisation B b →
          colouredLink (Manifold.Orientation.euclidean 3) A (fun i => Chebyshev.S R (c i)) b =
            LaurentPolynomial.eval₂ (Int.castRingHom R) A
                (LinkPoly.multiBracket D fun x => Chebyshev.S (LaurentPolynomial ℤ) (c (κ x))) •
              Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
  sorry

end Export
