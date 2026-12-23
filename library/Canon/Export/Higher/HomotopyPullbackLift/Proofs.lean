import Canon.Export.Higher.HomotopyPullbackLift.Statements
import Canon.Lemmas.HigherCat.ContractibleBase

/-!
# Homotopy pullbacks over a weakly contractible base: proof
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat

namespace Export

/-- A homotopy pullback square over a weakly contractible Kan complex is a product up to weak
homotopy equivalence.

Route: the published proof replaces the base by a point and uses homotopy invariance of homotopy
fibre products; here this is
`HigherCat.isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit`, the counterpart of `Canon.IsHomotopyPullback.isWeakEquivalence_lift`.
Departure: any universe, and the map to the point `Δ[0]` is followed by its isomorphism with the
monoidal unit. -/
theorem isWeakEquivalence_lift_of_isHomotopyPullback_proved {W P Q Z : SSet.{u}}
    [SSet.KanComplex P] [SSet.KanComplex Q] [SSet.KanComplex Z] {f : P ⟶ Z} {g : Q ⟶ Z}
    {p : W ⟶ P} {q : W ⟶ Q} (sq : HigherCat.IsHomotopyPullback p q f g)
    (hZ : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from Z : Z ⟶ Δ[0])) :
    HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.lift p q : W ⟶ P ⊗ Q) := by
  refine isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit ?_ sq
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      toUnit_unique _ _⟩
  rw [← toUnit_unique (SSet.stdSimplex.isTerminalObj₀.from Z ≫ toUnit _) (toUnit Z)]
  exact hZ.comp (isWeakEquivalence_of_isIso _)

end Export
