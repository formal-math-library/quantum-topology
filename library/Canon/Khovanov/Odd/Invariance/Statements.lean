/-
Odd Khovanov homology is an invariant of oriented links: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Odd.SignAssignment

/-!
# Odd Khovanov homology is a link invariant

The theorem of Ozsváth, Rasmussen and Szabó: the bigraded homology of the odd Khovanov complex
depends only on the oriented link, and not on the diagram, the numbering of its crossings, the
arrows, or the sign assignment of either type.
-/

open scoped Manifold

namespace OddKhovanov

/-- **Odd Khovanov homology is a link invariant.**  Let `L` be an oriented link in the 3-sphere.

1. For every oriented diagram `D`, with any arrows: on a split edge the collapse is surjective and
   the value `(a₁ - a₂) ∧ ω'` of the edge map is the same for every preimage `ω'` of `ω`; every square face
   is of one of the types `A`, `C`, `X`, `Y`, and on the faces of types `X` and `Y` both
   composites vanish; sign assignments of both types exist; for each of them the differential
   squares to zero and has bidegree `(1, 0)`.
2. `L` has a diagram.  For any diagram of `L` and any diagram of a link isotopic to `L`, with any
   arrows and any sign assignments of either type on the two, the homology groups of each
   bidegree are isomorphic.

The numbering of the crossings is part of a diagram code, so the second clause covers its
change.

Catalogue: qt-thm-w-odd-khovanov-homology-is-a-link-invariant

First proved or stated (we believe): Ozsváth, Rasmussen, Szabó (2013), Odd Khovanov homology [invariance]; Putyra (2013), A 2-category of chronological cobordisms and odd Khovanov homology [types X and Y agree]; Migdail, Wehrli (2024), Functoriality of odd and generalized Khovanov homology in R^3 × I [another proof that types agree].
See more: ors-odd-khovanov-homology p.7
Convention: the faces of types X and Y are told apart by the right-pair ladybug matching, as in `OddKhovanov.IsTypeX`; a link is a smooth link in the 3-sphere and isotopy is smooth isotopy. -/
theorem nonempty_homology_addEquiv_of_isDiagramOfSphere (n : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∀ (D : Diagram.PD) (o : D.Orientation) (a : Arrows D),
      (∀ (e : Edge D) (h : e.IsSplit), Function.Surjective (collapseHom ℤ e h) ∧
        ∀ ω', edgeMap ℤ a e (collapseHom ℤ e h ω') = splitDifference ℤ a e * ω') ∧
      (∀ f : Face D, IsTypeA a f ∨ IsTypeC a f ∨ IsTypeX a f ∨ IsTypeY a f) ∧
      (∀ f : Face D, IsTypeX a f ∨ IsTypeY a f → f.path ℤ a = 0 ∧ f.path' ℤ a = 0) ∧
      (∃ ε, IsTypeXAssignment a ε) ∧ (∃ ε, IsTypeYAssignment a ε) ∧
      ∀ ε, IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
        differential ℤ a ε ∘ₗ differential ℤ a ε = 0 ∧
          ∀ i j : ℤ, (chainPiece ℤ D o i j).map (differential ℤ a ε) ≤
            chainPiece ℤ D o (i + 1) j) ∧
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
    ∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, L.IsotopicB L' →
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' →
          ∀ (a : Arrows D) (a' : Arrows D') (ε : Edge D → ℤˣ) (ε' : Edge D' → ℤˣ),
            IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
              IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε' →
                ∀ i j : ℤ,
                  Nonempty (homology ℤ D o a ε i j ≃+ homology ℤ D' o' a' ε' i j) :=
  sorry

end OddKhovanov
