/-
Elementary cobordisms of isotopy steps are presented by movies of records of frames.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.IsotopyStep
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl

/-!
# Elementary cobordisms and movies of records

An isotopy step between frames is the step of codes of a relabelling of their records, so its
elementary cobordism is presented by a movie of one relabelling.

## Main results

* `BarNatan.IsPresentedByRecords.of_isIsotopyStep`.
-/

noncomputable section

namespace BarNatan

open OrientedTangleDiagram (ofFrame)

namespace IsPresentedByRecords

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {deaths : Prop}

/-- An elementary cobordism of an isotopy step is presented. -/
theorem of_isIsotopyStep {s : Knot.MovieStep X Y} (hk : s.kind = .isotopy)
    (h : Knot.IsIsotopyStep F G E s) : IsPresentedByRecords F G E deaths := by
  intro T U hT hU
  have key : ∀ {A B : Σ P : Diagram.PD, P.Orientation} (a : T.toCode = A) (b : U.toCode = B)
      (F₁ : Knot.Frame A) (G₁ : Knot.Frame B) (S : Knot.LinkCobordism F₁.link G₁.link)
      (t : Knot.MovieStep A B), t.kind = .isotopy → t.IsRealizedBy F₁ G₁ S →
      ∃ m : Movie (T.ofFrame (a ▸ F₁)) (U.ofFrame (b ▸ G₁)),
        Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a b m.toKnot)
          F₁ [] G₁ S ∧ m.HasPlaneFrames [] ∧ m.IsDeathFree := by
    intro A B a b F₁ G₁ S t ht hr
    subst a b
    have hi : Knot.IsIsotopyStep F₁ G₁ S t := by
      unfold Knot.MovieStep.IsRealizedBy at hr
      rw [ht] at hr
      exact hr
    obtain ⟨e, r, π, hrel, hstep⟩ :=
      OrientedTangleDiagram.exists_relabel_of_isIsotopyStep ht hi
    refine ⟨@Quiver.Path.cons _ movieQuiver _ _ _ (Movie.nil (T.ofFrame F₁))
      (MovieStep.relabel (X := T.ofFrame F₁) (Y := U.ofFrame G₁) e r π hrel), ?_⟩
    refine ⟨(Knot.Movie.represents_single _ F₁ [] G₁ S).2 ⟨rfl, ?_⟩,
      (Movie.hasPlaneFrames_single _).2 rfl, trivial, fun h => nomatch h⟩
    show (MovieStep.relabel (X := T.ofFrame F₁) (Y := U.ofFrame G₁) e r π hrel).toKnot.IsShownBy
      F₁ G₁ S
    rw [hstep]
    exact Knot.MovieStep.isShownBy_of_isRealizedBy hr
  obtain ⟨m, hm⟩ := key hT hU (normFrame F) (normFrame G) E s hk (by
    show Knot.MovieStep.IsRealizedBy (X := normCode X) (Y := normCode Y) s _ _ _
    unfold Knot.MovieStep.IsRealizedBy
    rw [show (Knot.MovieStep.kind (X := normCode X) (Y := normCode Y) s) = .isotopy from hk]
    exact h)
  exact ⟨m, [], hm.1, hm.2.1, Or.inr hm.2.2⟩

end IsPresentedByRecords

end BarNatan

end
