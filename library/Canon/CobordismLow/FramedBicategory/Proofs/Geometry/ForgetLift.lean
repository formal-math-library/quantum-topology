import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBordism
import Canon.Lemmas.CobordismLow.Pushforward

/-!
# Framings moved along oriented diffeomorphisms

A framing carried along a diffeomorphism of oriented surfaces induces the orientation of the
target.

## Main results

* `CobordismLow.FramedSurface.orientation_pushforward`: a framing carried along a signed map onto an
  oriented surface gives its orientation.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A submanifold of the signed model is a submanifold. -/
theorem IsSubmanifold.ofSignedModel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {S : Set V} (h : Canon.IsSubmanifold d S) : IsSubmanifold d S :=
  fun p hp ↦ (h p hp).elim fun c hc ↦ ⟨{ c with }, hc⟩

namespace FramedSurface

/-- A framing carried along a signed map onto an oriented surface gives its orientation. -/
theorem orientation_pushforward {S : FramedSurface}
    {M : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace} {f g : SurfaceSpace → SurfaceSpace}
    (hsf : Canon.SignedSubmanifold.IsSignedMap f S.orientation M)
    (hg : MapsTo g M.carrier S.carrier) (hfg : InvOn g f S.carrier M.carrier)
    (hgs : ContDiffOn ℝ ∞ g M.carrier) :
    (S.pushforward (.ofSignedModel M.isSubmanifold) hsf.1 hg hfg hsf.2.1 hgs).orientation = M := by
  classical
  refine orientation_eq rfl fun q hq ↦ ?_
  have h := hsf.2.2 _ _ _ (hasSign_frame (S := S) (hg hq))
  rw [hfg.2 hq] at h
  change M.HasSign q (if q ∈ M.carrier then S.pushFrame f g q else 0) 1
  rw [if_pos (show q ∈ M.carrier from hq)]
  exact h

end FramedSurface

end CobordismLow
