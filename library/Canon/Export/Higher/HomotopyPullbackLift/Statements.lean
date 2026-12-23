import Canon.HigherCat.HomotopyPullback

/-!
# Homotopy pullbacks over a weakly contractible base
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Export

/-- In a homotopy pullback square over a weakly contractible Kan complex `Z`, with the other two
lower corners `P`, `Q` Kan complexes, the map of the corner `W` to `P × Q` is a weak homotopy
equivalence.

Catalogue: qt-thm-w-export-ishomotopypullback-isweakequivalence-lift -/
theorem isWeakEquivalence_lift_of_isHomotopyPullback {W P Q Z : SSet.{u}} [SSet.KanComplex P]
    [SSet.KanComplex Q] [SSet.KanComplex Z] {f : P ⟶ Z} {g : Q ⟶ Z} {p : W ⟶ P} {q : W ⟶ Q}
    (sq : HigherCat.IsHomotopyPullback p q f g)
    (hZ : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from Z : Z ⟶ Δ[0])) :
    HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.lift p q : W ⟶ P ⊗ Q) :=
  sorry

end Export
