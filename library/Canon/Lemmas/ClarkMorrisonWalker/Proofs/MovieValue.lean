/-
The value of a movie that presents a link cobordism.
-/
import Canon.ClarkMorrisonWalker.MoveThree.Proofs.ThirdMoveComposites
import Canon.Lemmas.ClarkMorrisonWalker.ChainMapClasses

/-!
# The value of a movie that presents a link cobordism

## Main results

* `ClarkMorrisonWalker.existsUnique_isMovieValue`: it exists and is unique if `ω ^ 2 = -1`.
-/

open CategoryTheory BarNatan

namespace ClarkMorrisonWalker

/-- **A movie that presents a link cobordism has exactly one value** over every ring with
`ω ^ 2 = -1`. -/
theorem existsUnique_isMovieValue {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)
    {X Y : OrientedTangleDiagram []} {m : Movie X Y} {F : Knot.Frame X.toCode}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} {G : Knot.Frame Y.toCode}
    {S : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S) :
    ∃! Φ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω Y), IsMovieValue m Φ := by
  obtain ⟨φ, hφ⟩ := FurtherTheory.exists_isMovieMap hω hm
  exact ⟨_, isMovieValue_iff.2 ⟨φ, hφ, rfl⟩, fun Φ hΦ => (hΦ.2 φ hφ).symm⟩

end ClarkMorrisonWalker
