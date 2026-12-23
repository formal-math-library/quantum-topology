/-
Lagrangian subspaces carried through bordisms, and the weight of a gluing, in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism

/-!
# The weight of a gluing in the two parts of the library

The subspaces carried through a bordism from one end to the other correspond along the
isomorphisms of first real cohomology, so the Maslov correction of the weight of a gluing is the
same in the two parts of the library.

## Main results

* `BordismB.map_pushLagrangian_other`, `BordismB.map_pullLagrangian_other`: carried subspaces.
* `BordismB.ExtendedBordismB.toOtherWeighted`: an extended bordism in the other part of the library.
* `BordismB.ExtendedBordismB.IsGluing.weight_eq_other`: the weight of a gluing is that of the
  composite of the other part of the library.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {S T : ClosedOrientedManifold 2}

/-- The inclusion of the incoming end, through the collar of the other part of the library. -/
def otherInEnd (W : BordismB S T) : C(S.carrier, W.toOther.carrier) :=
  ⟨fun x => W.toOther.inCollar (x, 0),
    W.toOther.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The inclusion of the outgoing end, through the collar of the other part of the library. -/
def otherOutEnd (W : BordismB S T) : C(T.carrier, W.toOther.carrier) :=
  ⟨fun y => W.toOther.outCollar (y, 0),
    W.toOther.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The zero of the half line is its point of coordinate zero. -/
theorem halfLineMk_zero_eq : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  simp [Manifold.halfLineMk]
  rfl

/-- The bordism of the other part of the library as a space, mapped to by the bordism of this one. -/
def toOtherMap (W : BordismB S T) : C(W.carrier, W.toOther.carrier) :=
  ⟨fun x => x, continuous_id⟩

/-- The map to this library's copy of the space. -/
def ofOtherMap (W : BordismB S T) : C(W.toOther.carrier, W.carrier) :=
  ⟨fun x => x, continuous_id⟩

/-- The two inclusions of the incoming end agree. -/
theorem otherInEnd_eq (W : BordismB S T) : W.otherInEnd = W.toOtherMap.comp W.inEnd :=
  ContinuousMap.ext fun x => congrArg (fun t => W.inCollar (t, x)) halfLineMk_zero_eq.symm

/-- The two inclusions of the outgoing end agree. -/
theorem otherOutEnd_eq (W : BordismB S T) : W.otherOutEnd = W.toOtherMap.comp W.outEnd :=
  ContinuousMap.ext fun x => congrArg (fun t => W.outCollar (t, x)) halfLineMk_zero_eq.symm

/-- Classes of the copy of a bordism restrict to every class of the bordism. -/
theorem map_toOtherMap_surjective (W : BordismB S T) :
    Function.Surjective (singularCohomologyB.map ℝ ℝ 1 W.toOtherMap) := fun c => by
  refine ⟨singularCohomologyB.map ℝ ℝ 1 W.ofOtherMap c, ?_⟩
  refine Eq.trans (LinearMap.congr_fun
    (singularCohomologyB.map_comp (R := ℝ) (A := ℝ) 1 W.ofOtherMap W.toOtherMap) c).symm ?_
  exact LinearMap.congr_fun (singularCohomologyB.map_id (R := ℝ) (A := ℝ) (X := W.carrier) 1) c

/-- Restrictions along maps into a space factor through a copy of it. -/
theorem map_comap_toOtherMap (W : BordismB S T) {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (a : C(A, W.carrier)) (b : C(B, W.carrier))
    (L : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)) :
    (L.comap (singularCohomologyB.map ℝ ℝ 1 (W.toOtherMap.comp a))).map
        (singularCohomologyB.map ℝ ℝ 1 (W.toOtherMap.comp b)) =
      (L.comap (singularCohomologyB.map ℝ ℝ 1 a)).map (singularCohomologyB.map ℝ ℝ 1 b) := by
  rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp, Submodule.map_comap_eq_of_surjective W.map_toOtherMap_surjective]

/-- A subspace carried forward through a bordism is carried forward in the other part of the library. -/
theorem map_pushLagrangian_other (W : BordismB S T)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    (W.pushLagrangian L).map (otherRealCohomologyEquiv T.carrier).toLinearMap =
      W.toOther.pushLagrangian (L.map (otherRealCohomologyEquiv S.carrier).toLinearMap) := by
  rw [pushLagrangian, ← W.map_comap_toOtherMap W.inEnd W.outEnd L, ← otherInEnd_eq,
    ← otherOutEnd_eq, map_comap_otherRealCohomology]
  rfl

/-- A subspace carried back through a bordism is carried back in the other part of the library. -/
theorem map_pullLagrangian_other (W : BordismB S T)
    (L : Submodule ℝ (singularCohomologyB ℝ T.carrier ℝ 1)) :
    (W.pullLagrangian L).map (otherRealCohomologyEquiv S.carrier).toLinearMap =
      W.toOther.pullLagrangian (L.map (otherRealCohomologyEquiv T.carrier).toLinearMap) := by
  rw [pullLagrangian, ← W.map_comap_toOtherMap W.outEnd W.inEnd L, ← otherInEnd_eq,
    ← otherOutEnd_eq, map_comap_otherRealCohomology]
  rfl

namespace ExtendedBordismB

variable {M N P : ExtendedSurface}

/-- An extended bordism as a weighted bordism of the other part of the library. -/
@[reducible]
def toOtherWeighted (W : ExtendedBordismB M N) : Canon.WeightedBordism M.toOther N.toOther where
  bordism := W.toBordismB.toOther
  weight := W.weight

/-- The weight of a gluing is the weight of the composite in the other part of the library. -/
theorem IsGluing.weight_eq_other {W₁ : ExtendedBordismB M N} {W₂ : ExtendedBordismB N P}
    {X : ExtendedBordismB M P} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    X.weight = (W₁.toOtherWeighted.comp W₂.toOtherWeighted).weight := by
  obtain ⟨β, hβ, hw⟩ := h.2
  rw [hw, N.surface.maslovIndex_other hβ, map_pushLagrangian_other, map_pullLagrangian_other]
  rfl

end ExtendedBordismB

end BordismB

end
