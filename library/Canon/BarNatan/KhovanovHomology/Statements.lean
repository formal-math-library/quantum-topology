/-
Khovanov homology and link cobordisms: the integer of a closed surface in four-space.
-/
import Canon.BarNatan.KhovanovGroup
import Canon.BarNatan.MovieHomology
import Canon.BarNatan.MovieCode

/-!
# Khovanov homology and closed surfaces in four-space

The statement that the homomorphism which a movie presentation of a link cobordism from the
empty link to itself, a closed surface in `ℝ³ × [0, 1]`, induces on Khovanov homology is the
multiplication by an integer whose absolute value is an isotopy invariant of the surface.  The
functoriality up to sign for all link cobordisms is stated in
`Canon.BarNatan.GradedHomology.Statements`.
-/

open CategoryTheory

namespace BarNatan

/-- **The numerical invariant of closed surfaces in four-space.**  Let `E` be the empty oriented
link diagram: no crossings and no closed curves.  A link cobordism from the empty link to itself
is a closed oriented surface in `ℝ³ × [0, 1]`; the homomorphism that Khovanov homology attaches
to it is the one induced on homology by the chain map of a movie that presents it.

1. The Khovanov homology of the empty link is `ℤ`: its group in degree `0` is isomorphic to `ℤ`
   and its groups in the other degrees vanish.
2. There is a function `n` from the closed surfaces to the natural numbers such that for every
   movie from `E` to `E` that presents the surface `S`, the induced endomorphism of the homology
   in degree `0` is the multiplication by `n S` or the multiplication by `-n S`, whatever
   auxiliary orders of the states of the diagrams of the movie are used to form the complexes.
3. Every closed surface is presented by some movie, so that the number `n S` is determined.
4. Surfaces that are isotopic have the same number.

Catalogue: qt-cor-khovanov-homology-functoriality-yields-a-numerical-invariant
Convention: a closed surface is a link cobordism between two placements `F₀`, `F₁` of the empty code, both of which show the empty link; the homomorphism of a cobordism is that of a movie presenting it through some frames (`Knot.Movie.Represents`); isotopies are those of `Knot.LinkCobordism.IsotopicB`.
First proved or stated (we believe): Jacobsson (2004), An invariant of link cobordisms from Khovanov homology; Khovanov (2006), An invariant of tangle cobordisms [independent proof, preprint 2002]. -/
theorem exists_natAbs_khovanovHomology_of_closed_surface (E : OrientedTangleDiagram [])
    (hc : E.numCrossings = 0) (hl : E.arcs.loops = 0) :
    (∀ so : LinearOrder (Fin E.numCrossings → Bool),
      Nonempty ((khovanovHomology E Fin.instLinearOrder so 0).carrier ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero (khovanovHomology E Fin.instLinearOrder so i).carrier) ∧
    ∀ F₀ F₁ : Knot.Frame E.toCode, ∃ n : Knot.LinkCobordism F₀.link F₁.link → ℕ,
      (∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
          (S : Knot.LinkCobordism F₀.link F₁.link) (m : Movie E E)
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S →
          (∀ x, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so 0 x =
                (n S : ℤ) • x) ∨
            ∀ x, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so 0 x =
                -((n S : ℤ) • x)) ∧
      (∀ S : Knot.LinkCobordism F₀.link F₁.link,
        ∃ (m : Movie E E) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents F₀ J F₁ S) ∧
      ∀ S S' : Knot.LinkCobordism F₀.link F₁.link, S.IsotopicB S' → n S = n S' :=
  sorry

end BarNatan
