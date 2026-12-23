/-
Movies between chosen diagrams that present a cobordism.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PresentingMovies
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds

/-!
# Presenting movies

Every cobordism between links with chosen diagrams has a presenting movie, and what a movie
presents is an isotopy class.

## Main results

* `ClarkMorrisonWalker.DiagramChoice.exists_presentingMovie`;
* `ClarkMorrisonWalker.IsPresentedBy.congr`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace ClarkMorrisonWalker

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}

/-- Between chosen diagrams a movie presents any given cobordism. -/
theorem DiagramChoice.exists_presentingMovie (A : DiagramChoice L) (B : DiagramChoice L')
    (C : Knot.LinkCobordism L L') : ∃ m, IsPresentedBy A B C m := by
  have hA : A.track.IsTrack := ⟨_, A.isotopy, Knot.Link.Isotopy.isTrackOf_track _ _ _⟩
  obtain ⟨T, hT⟩ := hA.exists_stack_isotopicB (C.stack B.track)
  have hrec := fun {K : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) K}
    (D : DiagramChoice M) => (OrientedTangleDiagram.isPlaneRecord_iff _ _).1 D.showsFrame
  obtain ⟨m, J, hJ, hframes⟩ := exists_movie_represents A.frame B.frame (hrec A) (hrec B) T
  exact ⟨m, J, T, hframes, hJ, hT⟩

variable {A : DiagramChoice L} {B : DiagramChoice L'} {C : Knot.LinkCobordism L L'}
  {m m' : Movie A.diagram B.diagram}

/-- Presentation by a movie depends only on the isotopy class of the cobordism. -/
theorem IsPresentedBy.congr {C' : Knot.LinkCobordism L L'} (h : IsPresentedBy A B C m)
    (hC : C.IsotopicB C') : IsPresentedBy A B C' m :=
  h.imp fun _ ⟨T, hp, hm, hT⟩ => ⟨T, hp, hm, hT.comp (hC.stack_left _)⟩

end ClarkMorrisonWalker

end
