/-
The closed four-ball with its product bundle.
-/
import Canon.Gauge.MatrixBundle
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The product bundle on the closed four-ball

A compact four-manifold with boundary on which the weighted spaces are tested.

## Main definitions

* `KapustinWitten.BallModel.bundle`: the product bundle on the closed four-ball.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BallModel

/-- The closed four-ball. -/
abbrev Ball : Type := Manifold.ClosedBall 4

theorem nonempty_ball : Nonempty Ball := ⟨Manifold.ClosedBall.mk 0 (by simp)⟩

/-- The product bundle on the closed four-ball. -/
def bundle {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸) :
    Gauge.MatrixBundle.{0} (𝓡∂ 4) Ball G where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, trivial⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := G.one_mem
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

end KapustinWitten.BallModel

end
