import Canon.FiniteGauge.PrincipalBundle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Morphisms of principal bundles over a manifold

Over a manifold the total space of a principal bundle with discrete structure group is a manifold,
and its projection is a local diffeomorphism. The morphisms are the smooth equivariant maps over the
identity of the base.

## Main results

* `FiniteGauge.PrincipalBundleB.Hom.range_toFun_eq`
-/

open scoped Manifold ContDiff Topology

namespace FiniteGauge.PrincipalBundleB.Hom

universe u v

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (n : WithTop ℕ∞) {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {P Q : PrincipalBundleB Γ X} [ChartedSpace H P.TotalSpace] [ChartedSpace H Q.TotalSpace]

/-- **The morphisms between principal bundles over a manifold are the smooth maps** of total spaces
that commute with the action of the structure group and induce the identity on the base. -/
theorem range_toFun_eq (hP : IsLocalDiffeomorph I I n P.proj)
    (hQ : IsLocalDiffeomorph I I n Q.proj) :
    Set.range (toFun : P.Hom Q → P.TotalSpace → Q.TotalSpace) =
      {f | ContMDiff I I n f ∧ (∀ (g : Γᵐᵒᵖ) p, f (g • p) = g • f p) ∧
        ∀ p, Q.proj (f p) = P.proj p} := by
  refine Set.Subset.antisymm ?_ fun f ⟨hf, hs, hp⟩ => ⟨⟨f, hf.continuous, hs, hp⟩, rfl⟩
  rintro _ ⟨φ, rfl⟩
  refine ⟨fun p => ?_, φ.map_smul', φ.proj_toFun⟩
  have h := hQ (φ.toFun p)
  have h' : ContMDiffAt I I n (h.localInverse ∘ P.proj) p :=
    ContMDiffAt.comp p (φ.proj_toFun p ▸ h.localInverse_contMDiffAt) (hP.contMDiff p)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [φ.continuous_toFun.continuousAt.eventually h.localInverse_eventuallyEq_left]
    with q hq
  exact (congrArg h.localInverse (φ.proj_toFun q)).symm.trans hq |>.symm

end FiniteGauge.PrincipalBundleB.Hom
