/-
Being pruned is closed under movies without deaths.
-/
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.Bridge.Proofs.LevineZemke.BirthStep

/-!
# Being pruned is closed under movies without deaths

Being pruned by a graph of births and saddles passes along isotopies and to stacks, where the
graphs compose, and holds of every elementary cobordism but the deaths.

## Main results

* `Knot.IsPruned.of_isotopicB`, `Knot.IsPruned.stack`;
* `Knot.isMovieClosed_isPruned`.
-/

noncomputable section

open scoped Manifold

namespace Knot

open Canon.ClarkMorrisonWalker Canon.LinkHomology

variable {κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
  {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}
  {S S' : LinkCobordism F.link G.link} {T : LinkCobordism G.link H.link}

/-- Being pruned passes along isotopies. -/
theorem IsPruned.of_isotopicB (hS : S.IsotopicB S') (h : IsPruned κ F G S) :
    IsPruned κ F G S' := by
  obtain ⟨g, hlab, he, hpull⟩ := h
  exact ⟨g, hlab.of_isotopicB hS,
    (LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS).symm.trans he, hpull.of_isotopicB hS⟩

/-- Being pruned passes to stacks. -/
theorem IsPruned.stack (h : IsPruned κ F G S) (h' : IsPruned κ G H T) :
    IsPruned κ F H (S.stack T) := by
  obtain ⟨g, hlab, he, hpull⟩ := h
  obtain ⟨g', hlab', he', hpull'⟩ := h'
  exact ⟨g.comp g', hlab.stack hlab',
    by rw [LinkCobordism.eulerCharacteristic_stack, he, he', SaddleGraph.euler_comp],
    hpull.stack hpull'⟩

/-- Being pruned is closed under movies without deaths if it holds of saddles. -/
theorem isMovieClosed_isPruned
    (hκ : ∀ Z : Canon.DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
      (κ Z).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
        (windingCycle Z).colour)
    (hsaddle : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
      {E : LinkCobordism F.link G.link} {s : MovieStep X Y},
      s.kind = .saddle → IsSaddleStep F G E s → IsPruned κ F G E) :
    IsMovieClosed (fun F G S => IsPruned κ F G S) False where
  isotopic h hp := hp.of_isotopicB h
  stack h h' := h.stack h'
  step {X Y F G E s} h hdeath _ := by
    unfold MovieStep.IsRealizedBy at h
    rcases hk : s.kind with _ | _ | _ | _ | _ <;> rw [hk] at h
    exacts [IsIsotopyStep.isPruned hκ h, IsReidemeisterStep.isPruned hκ h,
      IsBirthStep.isPruned hκ h, (hdeath hk).elim, hsaddle hk h]

end Knot

end
