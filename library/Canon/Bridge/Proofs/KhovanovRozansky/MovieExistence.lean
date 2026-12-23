import Canon.Bridge.Proofs.Knot.Movie.RepresentsComp
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl

/-!
# Every cobordism between frames is presented by a movie

The property of being presented by some movie is closed under the steps of movies, so it holds of
every cobordism between frames.

## Main results

* `Knot.Movie.exists_represents`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Knot

/-- Every cobordism between frames is presented by a movie between their codes. -/
theorem Movie.exists_represents {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X)
    (G : Frame Y) (S : LinkCobordism F.link G.link) :
    ∃ (z : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)),
      z.Represents F J G S := by
  have hP : IsMovieClosed (fun {X Y} (F : Frame X) (G : Frame Y)
      (S : LinkCobordism F.link G.link) => ∃ (z : Movie X Y)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)), z.Represents F J G S) :=
    { isotopic := fun hS ⟨z, J, h⟩ => ⟨z, J, h.of_isotopicB hS⟩
      step := fun {X Y F G E s} h _ _ =>
        ⟨(Movie.nil X).snoc s, [],
          (Movie.represents_single s F [] G E).2 ⟨rfl, MovieStep.isShownBy_of_isRealizedBy h⟩⟩
      stack := fun {X Y Z F G H S S'} ⟨z, J, h⟩ ⟨z', J', h'⟩ =>
        ⟨_, h.comp z' h'⟩ }
  exact hP.all F G S

end Knot

end
