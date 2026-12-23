/-
The double of a bordism from the empty manifold, and its fold.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Glue
import Canon.Bordism.Reverse

/-!
# The double of a bordism

A bordism `W` from the empty manifold to `L` is a compact oriented manifold with boundary `L`.
Gluing `W` to its reverse along `L` gives a closed oriented manifold, the double of `W`.  The
first piece includes `W` in the double, and the fold, which is the identity on both pieces,
retracts the double onto `W`.

## Main results

* `BordismB.exists_double_retraction`: a bordism from the empty manifold is a retract of a
  bordism from the empty manifold to itself.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {L : ClosedOrientedManifold m}

/-- **The double and its fold.**  A bordism `W` from the empty manifold is a retract of a closed
oriented manifold, its double: the gluing of `W` and `W.reverse`, with the inclusion of the first
piece and the fold, which is the identity on both pieces. -/
theorem exists_double_retraction (W : BordismB (ClosedOrientedManifold.empty m) L) :
    ∃ (D : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
      (i : C(W.carrier, D.carrier)) (r : C(D.carrier, W.carrier)),
      r.comp i = ContinuousMap.id W.carrier := by
  -- the two pieces of the double have the same points, and the seam is the same map into both
  have hseam : ∀ y : L.carrier, id (W.outCollar (Manifold.halfLineMk 0, y)) =
      id (W.reverse.inCollar (Manifold.halfLineMk 0, y)) := fun _ => rfl
  refine ⟨glue W W.reverse, ⟨glueInl W W.reverse, continuous_glueInl W W.reverse⟩,
    ⟨GluedSpace.desc (id : W.carrier → W.carrier) (id : W.reverse.carrier → W.carrier) hseam,
      GluedSpace.continuous_desc hseam continuous_id continuous_id⟩, ?_⟩
  ext w
  exact GluedSpace.desc_inl _ _ hseam w

end BordismB
