/-
The subspaces of cohomology carried back through a bordism identified with a cylinder.
-/
import Canon.Lemmas.CGP.CylinderLagrangian

/-!
# Subspaces carried back through a cylinder

A bordism identified with the cylinder over `N` whose incoming end is read through a
diffeomorphism `f : M ≃ N` carries a subspace `L` of the first real cohomology of `N` back to the
pull-backs along `f` of the classes of `L`.  This is the companion of
`CGP.IsCylinderMap.pushLagrangian_eq` for the other direction.

## Main results

* `CGP.IsBordismEquiv.pullLagrangian_eq`: identified bordisms carry the same subspaces back.
* `CGP.IsCylinderMap.pullLagrangian_eq`: the subspace carried back through a bordism identified
  with a cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Two identified collared bordisms carry every subspace of the first real cohomology of the
outgoing end back to the same subspace of the cohomology of the incoming end. -/
theorem IsBordismEquiv.pullLagrangian_eq {W W' : BordismB M N}
    {e : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier} (h : IsBordismEquiv W W' e)
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pullLagrangian L = W'.pullLagrangian L := by
  have hin : W'.inEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd :=
    ContinuousMap.ext fun x => (h.apply_inEnd x).symm
  have hout : W'.outEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd :=
    ContinuousMap.ext fun y => (h.apply_outEnd y).symm
  unfold BordismB.pullLagrangian
  rw [hin, hout, singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp,
    Submodule.map_comap_eq_of_surjective (surjective_map_of_leftInverse ⟨e, e.continuous⟩
      ⟨e.symm, e.symm.continuous⟩ e.symm_apply_apply)]

/-- A bordism identified with the cylinder over `N` whose incoming end is read through the
diffeomorphism `f` carries a subspace `L` of the first real cohomology of `N` back to the
pull-backs along `f` of the classes of `L`. -/
theorem IsCylinderMap.pullLagrangian_eq {W : BordismB M N}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pullLagrangian L = L.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
  rw [(h.isBordismEquiv (isCylinderMap_relabelIn_cylinder f h.preserves)).pullLagrangian_eq L]
  exact map_comap_map_outEnd_relabelIn_cylinder f h.preserves L

end CGP
