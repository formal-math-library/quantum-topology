/-
The Hennings algorithm gives a value on every framed link: proof.
-/
import Canon.Bridge.Proofs.Hennings.CodeExists
import Canon.Bridge.Proofs.Hennings.DiagramExists
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Export.Invariant.HenningsAlgorithmValueExists.Statements

/-!
# The algorithm applies to every framed link: proof

The image of a framed link in the sphere has a diagram with blackboard framing, and every diagram
has a rotational Gauss code from any base points.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Export

/-- Every framed link in space has a value of the Hennings algorithm.

Route: the algorithm needs a blackboard-framed diagram (`Hennings.exists_selfWrithe_eq_framing`,
from the general position and curls of the other part of the library) and a code for its base points
(`Hennings.exists_isRotationalGaussCode`). No departure. -/
theorem isRightIntegral_exists_isHenningsAlgorithmValue_proved (k : Type*) [Field k] (H : Type*)
    [Ring H] [HopfAlgebra k H] [Module.Finite k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        ∃ T, IsHenningsAlgorithmValue lam G s t v L.toSphere T := by
  have hg := hv.isPivotalElem_balancingElement.isGroupLikeElem
  let G : Hˣ := ⟨Hopf.balancingElement k R v, _, hg.mul_antipode_cancel, hg.antipode_mul_cancel⟩
  refine ⟨G, rfl, fun n L => ?_⟩
  obtain ⟨K, D, hK, hD, hf⟩ := Hennings.exists_selfWrithe_eq_framing L.toSphere
  obtain ⟨m, pos, W, code, hc⟩ := Hennings.exists_isRotationalGaussCode D 0
  exact ⟨_, hR ▸ hv, hR ▸ rfl, hlam, K, D, 0, m, pos, W, code, hK, hD, hf, hc, rfl⟩

end Export

end
