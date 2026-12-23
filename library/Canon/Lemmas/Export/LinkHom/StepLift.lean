/-
Lifts up to a unit of the entries of a step, as lifts of its chain map.
-/
import Canon.BarNatan.MovieMap
import Canon.Export.LinkHom.ScalarLift

/-!
# Lifts of the chain map of a step

A lift up to a unit of the entries of a step of a movie is a unit times the lift of the chain map
of the movie of that one step, whatever orders the states have.

## Main result

* `Export.IsLiftUpToUnit.exists_isScalarLift_map`.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A lift up to a unit of the entries of a step is a unit times the lift of its chain map. -/
theorem IsLiftUpToUnit.exists_isScalarLift_map {X Y : OrientedTangleDiagram []}
    {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {σ : MovieStep X Y}
    (hφ : IsLiftUpToUnit κ κ' φ σ.entry) :
    ∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
      IsScalarLift κ κ' (u : R) φ (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ σ)) := by
  obtain ⟨u, hu⟩ := hφ
  exact ⟨u, fun so => ⟨σ.entry, MovieStep.isChainMap_entry σ, Category.id_comp _,
    fun a a' => hu a a'⟩⟩

end Export
