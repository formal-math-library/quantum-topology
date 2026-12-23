/-
The subspaces of cohomology carried through a bordism identified with a cylinder.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Subspaces carried through a cylinder

A bordism identified with the cylinder over `N` whose incoming end is read through a
diffeomorphism `f : M ≃ N` carries a subspace `L` of the first real cohomology of `M` to the
classes of `N` whose pull-back along `f` lies in `L`: the subspace `f_*(L)` of the source, for
the Poincaré dual classes.  For the identity it carries every subspace to itself.

## Main results

* `CGP.IsBordismEquiv.pushLagrangian_eq`: identified bordisms carry the same subspaces.
* `CGP.IsCylinderMap.pushLagrangian_eq`, `CGP.IsCylinderMap.pushLagrangian_eq_iff`: the subspace
  carried through a bordism identified with a cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The pull-back of cohomology classes along a continuous map which has a continuous left
inverse is surjective. -/
theorem surjective_map_of_leftInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (h : ∀ x, g (f x) = x) :
    Function.Surjective (singularCohomologyB.map ℝ ℝ 1 f) := by
  intro c
  refine ⟨singularCohomologyB.map ℝ ℝ 1 g c, ?_⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  have hgf : g.comp f = ContinuousMap.id X := ContinuousMap.ext h
  rw [hgf, singularCohomologyB.map_id, LinearMap.id_apply]

/-- Two identified collared bordisms carry every subspace of the first real cohomology of the
incoming end to the same subspace of the cohomology of the outgoing end. -/
theorem IsBordismEquiv.pushLagrangian_eq {W W' : BordismB M N}
    {e : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier} (h : IsBordismEquiv W W' e)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    W.pushLagrangian L = W'.pushLagrangian L := by
  have hin : W'.inEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd :=
    ContinuousMap.ext fun x => (h.apply_inEnd x).symm
  have hout : W'.outEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd :=
    ContinuousMap.ext fun y => (h.apply_outEnd y).symm
  unfold BordismB.pushLagrangian
  rw [hin, hout, singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp,
    Submodule.map_comap_eq_of_surjective (surjective_map_of_leftInverse ⟨e, e.continuous⟩
      ⟨e.symm, e.symm.continuous⟩ e.symm_apply_apply)]

/-- A bordism identified with the cylinder over `N` whose incoming end is read through the
diffeomorphism `f` carries a subspace `L` of the first real cohomology of `M` to the classes of
`N` whose pull-back along `f` lies in `L`. -/
theorem IsCylinderMap.pushLagrangian_eq {W : BordismB M N}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    W.pushLagrangian L = L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
  rw [(h.isBordismEquiv (isCylinderMap_relabelIn_cylinder f h.preserves)).pushLagrangian_eq L]
  exact map_comap_map_inEnd_relabelIn_cylinder f h.preserves L

/-- A bordism identified with the cylinder over `N` whose incoming end is read through the
diffeomorphism `f` carries the subspace `L` to the subspace `L'` exactly when the pull-backs
along `f` of the classes of `L'` form `L`. -/
theorem IsCylinderMap.pushLagrangian_eq_iff {W : BordismB M N}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pushLagrangian L = L' ↔
      L'.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = L := by
  rw [h.pushLagrangian_eq L]
  have hs : Function.Surjective
      (singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(M.carrier, N.carrier))) :=
    surjective_map_of_leftInverse ⟨f, f.continuous⟩ ⟨f.symm, f.symm.continuous⟩
      f.symm_apply_apply
  have hi : Function.Injective
      (singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(M.carrier, N.carrier))) := by
    intro a b hab
    have h1 := congrArg
      (singularCohomologyB.map ℝ ℝ 1 (⟨f.symm, f.symm.continuous⟩ : C(N.carrier, M.carrier))) hab
    have h2 : (⟨f, f.continuous⟩ : C(M.carrier, N.carrier)).comp ⟨f.symm, f.symm.continuous⟩ =
        ContinuousMap.id N.carrier := ContinuousMap.ext f.apply_symm_apply
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h2,
      singularCohomologyB.map_id, LinearMap.id_apply, LinearMap.id_apply] at h1
  constructor
  · rintro rfl
    exact Submodule.map_comap_eq_of_surjective hs L
  · rintro rfl
    exact Submodule.comap_map_eq_of_injective hi L'

end CGP
