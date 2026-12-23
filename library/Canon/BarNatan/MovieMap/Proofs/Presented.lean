/-
Every link cobordism between frames is presented by a movie of records, given the elementary ones.
-/
import Canon.BarNatan.MovieMap.Proofs.Functoriality
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence

/-!
# Existence of movies of records

If the elementary cobordisms are presented by movies of records of frames, then so is every link
cobordism, which is the first clause of the theorem on the functoriality of the bracket.

## Main results

* `BarNatan.exists_presenting_records`: the clause.
-/

noncomputable section

namespace BarNatan

/-- **Every link cobordism is presented by a movie of records** between the records of its
frames, if the elementary cobordisms are. -/
theorem exists_presenting_records
    (hstep : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
      {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}, s.IsRealizedBy F G E →
      (s.kind = .reidemeister → X.1.numCrossings = Y.1.numCrossings →
        ∀ d, ∃ d', s.dart d d') → IsPresentedByRecords F G E) :
    ∃ (R : ∀ X : OrientedTangleDiagram [], Knot.Frame X.toCode → OrientedTangleDiagram [])
        (Φ : ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
          Knot.Frame (R X F).toCode),
      (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
        (⟨(R X F).toCode, Φ X F⟩ : Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) =
          ⟨X.toCode, F⟩) ∧
      ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S : Knot.LinkCobordism (Φ X F₀).link (Φ Y F₁).link),
        ∃ (m : Movie (R X F₀) (R Y F₁))
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents (Φ X F₀) J (Φ Y F₁) S := by
  refine ⟨fun X F => X.ofFrame F, fun X F => X.frameOfFrame F, fun X F => X.mk_frameOfFrame F,
    fun X Y F₀ F₁ S => ?_⟩
  have hP : Knot.IsMovieClosed fun F G S => IsPresentedByRecords F G S :=
    { isotopic := fun hS h => h.of_isotopicB hS
      step := fun h _ htot => hstep h htot
      stack := fun h h' => h.stack h' }
  obtain ⟨m, J, hm, -⟩ := (hP.all F₀ F₁ S : IsPresentedByRecords F₀ F₁ S) X Y rfl rfl
  exact ⟨m, J, hm⟩

end BarNatan

end
