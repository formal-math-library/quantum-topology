/-
The elementary cobordisms are presented by movies of records, given those of third moves.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.BigonStep
import Canon.Bridge.Proofs.BarNatan.Exist.KinkStep
import Canon.Bridge.Proofs.BarNatan.Exist.SaddlePresented
import Canon.Bridge.Proofs.BarNatan.Exist.StepPresented

/-!
# Elementary cobordisms and movies of records, by kind

Isotopies, births, deaths and saddles are presented by movies of records; so are Reidemeister
steps that change the number of crossings, by one for a kink and by two for a bigon.  The steps
that keep it, the third moves, are left as a hypothesis.

## Main results

* `BarNatan.IsPresentedByRecords.of_isReidemeisterStep_kink`.
* `BarNatan.IsPresentedByRecords.of_isRealizedBy`.
-/

noncomputable section

open Diagram

namespace BarNatan.IsPresentedByRecords

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} {deaths : Prop}

/-- An elementary cobordism of a Reidemeister step that changes the number of crossings by one
is presented. -/
theorem of_isReidemeisterStep_kink (h : Knot.IsReidemeisterStep F G E s)
    (hn : Y.1.numCrossings = X.1.numCrossings + 1 ∨ X.1.numCrossings = Y.1.numCrossings + 1) :
    IsPresentedByRecords F G E deaths := by
  intro T U hT hU
  have key : ∀ {A B : Σ P : Diagram.PD, P.Orientation} (a : T.toCode = A) (b : U.toCode = B)
      (F₁ : Knot.Frame A) (G₁ : Knot.Frame B) (S : Knot.LinkCobordism F₁.link G₁.link)
      (t : Knot.MovieStep A B), Knot.IsReidemeisterStep F₁ G₁ S t →
      (B.1.numCrossings = A.1.numCrossings + 1 ∨ A.1.numCrossings = B.1.numCrossings + 1) →
      ∃ (m : Movie (T.ofFrame (a ▸ F₁)) (U.ofFrame (b ▸ G₁)))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a b m.toKnot)
          F₁ J G₁ S ∧
          m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree) := by
    intro A B a b F₁ G₁ S t ht hn
    subst a b
    obtain ⟨m, J, hm, hp, hd⟩ := OrientedTangleDiagram.exists_movie_of_kink ht hn
    exact ⟨m, J, hm, hp, Or.inr hd⟩
  exact key hT hU (normFrame F) (normFrame G) E s h hn

/-- **Every elementary cobordism is presented**, if those of the Reidemeister steps that keep the
number of crossings and carry every dart are. -/
theorem of_isRealizedBy
    (hthird : Knot.IsReidemeisterStep F G E s → X.1.numCrossings = Y.1.numCrossings →
      (∀ d, ∃ d', s.dart d d') → IsPresentedByRecords F G E deaths)
    (h : s.IsRealizedBy F G E) (hdeath : s.kind = .death → deaths)
    (htot : s.kind = .reidemeister → X.1.numCrossings = Y.1.numCrossings →
      ∀ d, ∃ d', s.dart d d') : IsPresentedByRecords F G E deaths := by
  unfold Knot.MovieStep.IsRealizedBy at h
  split at h <;> rename_i hk
  · exact of_isIsotopyStep hk h
  · have h' := h
    obtain ⟨Φ, e, D, c, r, t₀, htr, hD, -, -, -, -, hmove, -⟩ := h'
    have hDG : ∀ i t, D i t = G.diagram (e i) t := fun i t => by
      rw [hD.1, G.isProjectionOf.1, htr.2.2.1]
    have hX : X.1.numCrossings = F.diagram.crossingNumber := F.isMarking.numCrossings_eq
    have hY : Y.1.numCrossings = D.crossingNumber := by
      rw [PlaneDiagram.crossingNumber, PlaneDiagram.crossings_eq_of_equiv e hDG]
      exact G.isMarking.numCrossings_eq
    rcases hmove with ⟨i, a, b, u, v, hm | hm⟩ | ⟨i, j, a, b, a', b', p, q, hm | hm⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hm⟩
    · have := hm.crossingNumber_eq; exact of_isReidemeisterStep_kink h (by omega)
    · have := hm.crossingNumber_eq; exact of_isReidemeisterStep_kink h (by omega)
    · have := hm.crossingNumber_eq; exact of_isReidemeisterStep_bigon h (by omega)
    · have := hm.crossingNumber_eq; exact of_isReidemeisterStep_bigon h (by omega)
    · have := hm.crossingNumber_eq
      have heq : X.1.numCrossings = Y.1.numCrossings := by omega
      exact hthird h heq (htot hk heq)
  · exact of_isBirthStep hk h
  · exact of_isDeathStep hk (hdeath hk) h
  · exact of_isSaddleStep hk h

end BarNatan.IsPresentedByRecords

end
