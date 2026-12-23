/-
The torus with the structure of its invariant frames is isomorphic to its opposite.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Evaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ObjectIso
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Model

/-!
# The torus and its opposite

Negating one vector keeps coordinates constant, so the spin structure of the opposite of the torus
is trivial on frames with constant coordinates, and the exchange of the coordinates identifies the
two spin surfaces.

## Main results

* `Canon.SpinTQFT.isTrivialOnConstantFrames_reverseSpin`
* `Canon.SpinTQFT.nonempty_iso_lieTorus_reverse`
-/

open scoped Manifold ContDiff
open CategoryTheory Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.SpinTQFT

open _root_.Manifold

/-- The structure of the opposite torus is trivial on constant frames. -/
theorem isTrivialOnConstantFrames_reverseSpin :
    FlatTorus.IsTrivialOnConstantFrames (o := -FlatTorus.orientation 2)
      (BordismB.reverseSpin (M := torusSurface) FlatTorus.lieSpin) := fun p γ h => by
  refine FlatTorus.isTrivialOnConstantFrames_lieSpin (BordismB.reverseFrame torusSurface p)
    (γ.map (BordismB.reverseFrame torusSurface).continuous) fun t i => ?_
  show vec (BordismB.reverseFrame torusSurface (γ t)) i =
    vec (BordismB.reverseFrame torusSurface p) i
  refine (vec_negSingle _ _ (γ t) i).trans (Eq.trans ?_ (vec_negSingle _ _ p i).symm)
  split_ifs
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => -v) (h t i)
  · exact h t i

/-- **The torus with the structure of its invariant frames is isomorphic to its opposite.** -/
theorem nonempty_iso_lieTorus_reverse :
    Nonempty (lieTorus ≅ BordismB.ExtendedSpinSurface.reverse lieTorus) :=
  BordismB.ExtendedSpinSurface.nonempty_iso_of_isPullback (T := BordismB.ExtendedSpinSurface.reverse lieTorus)
    FlatTorus.coordSwap FlatTorus.preserves_coordSwap
    (FlatTorus.isPullback_coordSwap isTrivialOnConstantFrames_reverseSpin)

end Canon.SpinTQFT

end
