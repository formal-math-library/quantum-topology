import Canon.BarNatan.TangleMovie

/-!
# Movies of tangle diagrams without ends

Between oriented tangle diagrams without ends the steps and the movies are those of link diagrams.
-/

namespace BarNatan

/-- **The steps between tangle diagrams without ends** are the steps of movies of link diagrams. -/
theorem MovieStep.bijective_toTangle (X Y : OrientedTangleDiagram []) :
    Function.Bijective (toTangle : MovieStep X Y → TangleStep X Y) :=
  Function.bijective_iff_has_inverse.2 ⟨fun
    | .act D σ T J ν hJ J' ν' hJ' => .act D σ T J ν hJ J' ν' hJ'
    | .relabel e r π h => .relabel e r π h, fun σ => by cases σ <;> rfl, fun σ =>
      by cases σ <;> rfl⟩

/-- **The movies between tangle diagrams without ends** are the movies of link diagrams. -/
theorem Movie.bijective_toTangle (X Y : OrientedTangleDiagram []) :
    Function.Bijective (toTangle : Movie X Y → TangleMovie X Y) := by
  let e (X Y : OrientedTangleDiagram []) := Equiv.ofBijective _ (MovieStep.bijective_toTangle X Y)
  let back {Y : OrientedTangleDiagram []} (m : TangleMovie X Y) : Movie X Y :=
    @Quiver.Path.rec _ (tangleMovieQuiver []) X (fun Y _ => Movie X Y) (.nil X)
      (fun _ σ m => m.snoc ((e _ _).symm σ)) Y m
  refine Function.bijective_iff_has_inverse.2 ⟨back, fun m => ?_, fun m => ?_⟩
  · induction m with
    | nil => rfl
    | cons m σ ih => exact congrArg₂ Movie.snoc ih ((e _ _).symm_apply_apply σ)
  · induction m with
    | nil => rfl
    | cons m σ ih => exact congrArg₂ TangleMovie.snoc ih ((e _ _).apply_symm_apply σ)

end BarNatan
