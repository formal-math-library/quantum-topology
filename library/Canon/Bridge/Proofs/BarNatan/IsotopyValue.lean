import Canon.Bridge.Proofs.BarNatan.ShownStep
import Canon.Bridge.Proofs.Knot.Movie.Isotopy

/-!
# Values of isotopies of the plane

A planar isotopy, along which every dart and free loop remains itself, moves the drawing by the
identity relabelling.

## Main results

* `Knot.IsPlanarIsotopy.isPlainIsotopy`.
-/

noncomputable section

open Canon Canon.LinkHomology
open scoped Manifold

namespace Canon.LinkDiagram.Relabelling

variable {D D' : LinkDiagram}

/-- A relabelling is fixed by its two bijections. -/
theorem eq_of_crossing_circle {M N : D.Relabelling D'} (hc : M.crossing = N.crossing)
    (hk : M.circle = N.circle) : M = N := by
  cases M; cases N; cases hc; cases hk; rfl

end Canon.LinkDiagram.Relabelling

namespace Knot

open Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}

/-- A planar isotopy is swept out by the identity relabelling. -/
theorem IsPlanarIsotopy.isPlainIsotopy {F F' : Frame X} {I : LinkCobordism F.link F'.link}
    (h : IsPlanarIsotopy F F' I) : IsPlainIsotopy F F' I := by
  obtain ⟨M, hw, hdart, hloop, -, -⟩ := IsIsotopyStep.exists_relabelling h
  refine ⟨I.toSlab, .refl _, ?_⟩
  have hc : M.crossing = Equiv.refl _ := Equiv.ext fun c => by
    have := (hdart (c, 0) (M.crossing c, 0)).2 rfl
    exact (congrArg Prod.fst this).symm
  have hk : M.circle = Equiv.refl _ := Equiv.ext fun k => ((hloop k (M.circle k)).2 rfl).symm
  rw [show identityRelabelling (X.1.toLinkDiagram X.2) = M from
    LinkDiagram.Relabelling.eq_of_crossing_circle hc.symm hk.symm]
  exact hw

end Knot

end
