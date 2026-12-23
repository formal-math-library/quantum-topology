/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.BraidRep.Homological.Bigelow

/-!
# The lifts and the orientation in Bigelow's pairing are determined

## Main results

* `Braid.PlatDisc.eq_liftFun_iff`: the lift of a homeomorphism of the disc.
* `Braid.PlatDisc.eq_torusLift_iff`: the lift of the torus of figure eights.
* `Braid.PlatDisc.eq_orientationFunctional_iff`: the functional on `H_n(ℝ^n, ℝ^n ∖ 0)`.
-/

open Set

namespace Braid.PlatDisc

variable {n : ℕ} {D : PlatDisc n} {c : D.BaseLift}

/-- `Braid.PlatDisc.liftFun` is the only lift of a homeomorphism that fixes the point over the
boundary points. -/
theorem eq_liftFun_iff {h : discHomeoGroup D.marked} {F : D.Cover → D.Cover} :
    F = D.liftFun c h ↔ D.IsLift c h F :=
  ⟨fun e => e ▸ D.isLift_liftFun c h, fun hF => hF.unique (D.isLift_liftFun c h)⟩

/-- `Braid.PlatDisc.torusLift` is the only map of the torus to the covering space that lies over the
product of the figure eights and sends the origin to the end of the handles. -/
theorem eq_torusLift_iff {T : C(Manifold.FlatTorus n, D.Cover)} :
    T = D.torusLift c ↔
      (∀ θ, LogCover.proj (T θ) = UnorderedConfigurationSpace.mk (D.torusTuple θ)) ∧
        T 0 = D.handleEnd c := by
  have h := Classical.choose_spec (D.exists_torusLift c)
  refine ⟨fun e => e ▸ h, fun hT => ?_⟩
  have : PathConnectedSpace (Manifold.FlatTorus n) :=
    Function.Surjective.pathConnectedSpace (f := Manifold.FlatTorus.proj)
      (fun x => ⟨_, Manifold.FlatTorus.proj_lift x⟩) Manifold.FlatTorus.continuous_proj
  exact DFunLike.coe_injective ((LogCover.isCoveringMap_proj Config.continuous_funs
    Config.funs_ne_zero).eq_of_comp_eq T.continuous (D.torusLift c).continuous
      (funext fun θ => (hT.1 θ).trans (h.1 θ).symm) 0 (hT.2.trans h.2.symm))

/-- `Braid.PlatDisc.orientationFunctional` is the only linear functional on `H_n(ℝ^n, ℝ^n ∖ 0)` with
the value `1` on the class of the standard orientation. -/
theorem eq_orientationFunctional_iff {f : AlgebraicTopology.relativeHomology ℤ
    (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n →ₗ[ℤ] ℤ} :
    f = orientationFunctional n ↔ f ((intersectionClass (torusCoord n)
      (Manifold.FlatTorus.isOpenEmbedding_param 0).isOpen_range (isClosed_zero_torusCoord n) n).hom
        (Manifold.FlatTorus.torusClass n)) = 1 := by
  let ε := Classical.choose (exists_orientationFunctional n)
  have h := Classical.choose_spec (exists_orientationFunctional n)
  refine ⟨fun e => e ▸ h, fun hf => LinearMap.ext fun x => ?_⟩
  rw [← ε.symm_apply_apply x, ← mul_one (ε x), ← smul_eq_mul, map_zsmul, map_zsmul, map_zsmul,
    (ε.symm_apply_eq.2 h.symm : ε.symm 1 = _), hf]
  exact congrArg _ h.symm

end Braid.PlatDisc
