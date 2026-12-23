/-
Frames between the ends of a movie that show the plane diagrams of its records.
-/
import Canon.ClarkMorrisonWalker.Presentation

/-!
# Frames of the diagrams between the ends of a movie

A movie with at most one step has no diagram between its ends, and one more step adds the last
diagram of the movie before it.

## Main results

* `BarNatan.Movie.hasPlaneFrames_nil`, `BarNatan.Movie.hasPlaneFrames_single`,
  `BarNatan.Movie.hasPlaneFrames_snoc_snoc`.
-/

namespace BarNatan.Movie

variable {W X Y Z : OrientedTangleDiagram []}

/-- A movie without a step has no diagram between its ends. -/
@[simp]
theorem hasPlaneFrames_nil {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} :
    (Movie.nil X).HasPlaneFrames J ↔ J = [] := by
  refine ⟨?_, fun h => ⟨[], by simp, by simp [h], by simp⟩⟩
  rintro ⟨K, hK, rfl, -⟩
  simpa using hK

/-- A movie of one step has no diagram between its ends. -/
@[simp]
theorem hasPlaneFrames_single (s : MovieStep X Y)
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} :
    ((Movie.nil X).snoc s).HasPlaneFrames J ↔ J = [] := by
  refine ⟨?_, fun h => ⟨[], by simp, by simp [h], by simp⟩⟩
  rintro ⟨K, hK, rfl, -⟩
  simpa using hK

/-- One more step adds the last diagram of the movie before it. -/
theorem hasPlaneFrames_snoc_snoc (m : Movie W X) (s' : MovieStep X Y) (s : MovieStep Y Z)
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} :
    ((m.snoc s').snoc s).HasPlaneFrames J ↔
      ∃ J' G, J = J' ++ [⟨Y.toCode, G⟩] ∧ Y.IsPlaneRecord G ∧
        (m.snoc s').HasPlaneFrames J' := by
  have hne := @Quiver.Path.vertices_ne_nil _ movieQuiver _ _ m
  have hv : ∀ {L : List (OrientedTangleDiagram [])}, L ≠ [] → ((L ++ [Y]) ++ [Z]).tail.dropLast =
      (L ++ [Y]).tail.dropLast ++ [Y] := fun hL => by
    rw [List.tail_append_of_ne_nil (by simp), List.dropLast_concat,
      List.tail_append_of_ne_nil hL, List.dropLast_concat]
  simp only [HasPlaneFrames, Quiver.Path.vertices_cons, List.concat_eq_append, hv hne]
  constructor
  · rintro ⟨K, hK, rfl, hp⟩
    obtain ⟨K', p, rfl⟩ := (List.eq_nil_or_concat' K).resolve_left (by rintro rfl; simp at hK)
    rw [List.map_append, List.map_singleton] at hK
    obtain ⟨hK', hpY⟩ := List.append_inj' hK rfl
    obtain ⟨V, G⟩ := p
    obtain rfl : V = Y := List.singleton_inj.1 hpY
    exact ⟨_, G, by simp, hp _ (List.mem_append_right _ (List.mem_singleton_self _)), K', hK',
      rfl, fun p h => hp p (List.mem_append_left _ h)⟩
  · rintro ⟨_, G, rfl, hG, K, hK, rfl, hp⟩
    refine ⟨K ++ [⟨Y, G⟩], by simp [hK], by simp, fun p h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact hp p h
    · obtain rfl := List.mem_singleton.1 h
      exact hG

end BarNatan.Movie
