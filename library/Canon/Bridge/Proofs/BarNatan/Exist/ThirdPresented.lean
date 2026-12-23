/-
Elementary cobordisms are presented by movies of records of frames.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.StepCases
import Canon.Bridge.Proofs.BarNatan.Exist.TrianglePicture
import Canon.Bridge.Proofs.BarNatan.Exist.TriangleStep

/-!
# Third moves are presented, and so is every step

A Reidemeister step that keeps the number of crossings and carries every dart is a third move,
whose picture gives a triangle change of the drawings of its frames.  So its elementary cobordism
is presented by a movie of records, and with it that of every step of a movie.

## Main results

* `BarNatan.IsPresentedByRecords.of_isReidemeisterStep_triangle`.
* `BarNatan.IsPresentedByRecords.of_step`.
-/

noncomputable section

namespace BarNatan.IsPresentedByRecords

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} {deaths : Prop}

/-- An elementary cobordism of a third move is presented. -/
theorem of_isReidemeisterStep_triangle (h : Knot.IsReidemeisterStep F G E s)
    (hn : X.1.numCrossings = Y.1.numCrossings) (hall : ∀ d, ∃ d', s.dart d d') :
    IsPresentedByRecords F G E deaths := by
  intro T U hT hU
  have key : ∀ {A B : Σ P : Diagram.PD, P.Orientation} (a : T.toCode = A) (b : U.toCode = B)
      (F₁ : Knot.Frame A) (G₁ : Knot.Frame B) (S : Knot.LinkCobordism F₁.link G₁.link)
      (t : Knot.MovieStep A B), Knot.IsReidemeisterStep F₁ G₁ S t →
      A.1.numCrossings = B.1.numCrossings → (∀ d, ∃ d', t.dart d d') →
      ∃ (m : Movie (T.ofFrame (a ▸ F₁)) (U.ofFrame (b ▸ G₁)))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a b m.toKnot)
          F₁ J G₁ S ∧
          m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree) := by
    intro A B a b F₁ G₁ S t ht hn hall
    subst a b
    obtain ⟨W, hmix, hover, hdart, hloop, hloopDart, hdartLoop⟩ :=
      OrientedTangleDiagram.exists_triangleChange_of_isReidemeisterStep ht hn hall
    obtain ⟨m, J, hm, hp, hd⟩ := OrientedTangleDiagram.exists_movie_of_triangleChange W hover
      ht hmix hdart hloop hloopDart hdartLoop
    exact ⟨m, J, hm, hp, Or.inr hd⟩
  exact key hT hU (normFrame F) (normFrame G) E s h hn hall

/-- **Every elementary cobordism is presented by a movie of records**, one without deaths if it
is no death. -/
theorem of_step (h : s.IsRealizedBy F G E) (hdeath : s.kind = .death → deaths)
    (htot : s.kind = .reidemeister → X.1.numCrossings = Y.1.numCrossings →
      ∀ d, ∃ d', s.dart d d') : IsPresentedByRecords F G E deaths :=
  of_isRealizedBy of_isReidemeisterStep_triangle h hdeath htot

end BarNatan.IsPresentedByRecords

end
