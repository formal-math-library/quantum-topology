/-
The two oriented manifolds with one point.
-/
import Canon.Bordism.PositivePoint
import Canon.Bordism.Reverse
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The two oriented points

## Main results

* `BordismB.xor_diffeomorphic_point`: a closed oriented manifold of dimension zero with one point is
  the positive point or the negative one, and not both.
-/

open Manifold
open scoped ContDiff

namespace BordismB

/-- **There are exactly two oriented points**: a closed oriented manifold of dimension zero with one
point is diffeomorphic, as an oriented manifold, either to the positive point or to its reverse. -/
theorem xor_diffeomorphic_point (M : ClosedOrientedManifold 0) (hM : Nat.card M.carrier = 1) :
    Xor (M.orientation.Diffeomorphic point.orientation)
      (M.orientation.Diffeomorphic point.reverse.orientation) := by
  have := discreteTopology_of_chartedSpace_euclidean_zero M.carrier
  have := discreteTopology_of_chartedSpace_euclidean_zero point.carrier
  have : Subsingleton M.carrier := (Nat.card_eq_one_iff_unique.1 hM).1
  obtain ⟨x⟩ := (Nat.card_eq_one_iff_unique.1 hM).2
  have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  let f : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ point.carrier :=
    { toFun _ := (0 : EuclideanSpace ℝ (Fin 0))
      invFun _ := x
      left_inv _ := Subsingleton.elim _ _
      right_inv _ := Subsingleton.elim _ _
      contMDiff_toFun := contMDiff_of_discreteTopology
      contMDiff_invFun := contMDiff_of_discreteTopology }
  have hf : ContMDiff (𝓡 0) (𝓡 0) 1 f := contMDiff_of_discreteTopology
  have hf' (y : M.carrier) : Function.Bijective (mfderiv (𝓡 0) (𝓡 0) f y) :=
    (f.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have heq (g : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ point.carrier) : (g : M.carrier → point.carrier) = f :=
    funext fun _ => Subsingleton.elim _ _
  have h := M.orientation.eq_or_eq_neg (point.orientation.comap f hf hf')
  rw [← Orientation.comap_neg] at h
  refine (xor_iff_or_and_not_and _ _).2 ⟨h.imp (fun h => ⟨f, ?_⟩) fun h => ⟨f, ?_⟩, ?_⟩
  · exact (Orientation.preserves_iff_eq_comap hf hf').2 h
  · exact (Orientation.preserves_iff_eq_comap hf hf').2 h
  · rintro ⟨⟨g, hg⟩, k, hk⟩
    exact (heq g ▸ hg x).not_neg (heq k ▸ hk x)

end BordismB
