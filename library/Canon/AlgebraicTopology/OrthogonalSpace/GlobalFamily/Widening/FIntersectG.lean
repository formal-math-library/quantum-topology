import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped Manifold ContDiff

namespace GlobalFamily.Widening.FIntersectG

theorem not_isCompactLieGroup_int : ¬ IsCompactLieGroup (Multiplicative ℤ) := by
  rintro ⟨hc, -⟩
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact (Infinite.not_finite (α := ℤ)) this

theorem not_isGlobalFamily_all : ¬ IsGlobalFamily (fun (_ : Type) _ _ => True) :=
  fun h => not_isCompactLieGroup_int (h.isCompactLieGroup _ trivial)

theorem zpowers_two_mem_restrict :
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) ∈
      restrict (fun (_ : Type) _ _ => True) (Multiplicative ℤ) :=
  (mem_restrict _ _ _).2 ⟨isClosed_discrete _, trivial⟩

theorem not_isCompactLieGroup_zpowers_two :
    ¬ IsCompactLieGroup (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) := by
  rintro ⟨hc, -⟩
  have hfin : Finite (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) :=
    finite_of_compact_of_discrete
  have hinj : Function.Injective (fun n : ℤ =>
      (⟨Multiplicative.ofAdd (2 : ℤ) ^ n, Subgroup.zpow_mem_zpowers _ n⟩ :
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) := by
    intro a b h
    have h' := congrArg (fun x : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) =>
      Multiplicative.toAdd (x : Multiplicative ℤ)) h
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h'
    omega
  exact (Infinite.of_injective _ hinj).not_finite hfin

theorem top_mem_orthogonal_all (m : ℕ) :
    (⊤ : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) ∈
      orthogonal (fun (_ : Type) _ _ => True) m := by
  rw [orthogonal, mem_restrict, Subgroup.coe_top]
  exact ⟨isClosed_univ, trivial⟩

theorem isGlobalFamily_trivialGroups :
    IsGlobalFamily (fun (K : Type) [Group K] [TopologicalSpace K] => Subsingleton K) where
  isCompactLieGroup K _ _ h := by
    have : Subsingleton K := h
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) K := ChartedSpace.ofDiscreteTopology
    refine ⟨inferInstance, 0, ‹_›, ?_⟩
    exact
      { toIsManifold := IsManifold.of_discreteTopology _
        contMDiff_mul := contMDiff_of_discreteTopology
        contMDiff_inv := contMDiff_of_discreteTopology }
  nonempty := ⟨PUnit, inferInstance, inferInstance, (inferInstance : Subsingleton PUnit)⟩
  of_continuousMulEquiv K L _ _ _ _ e h := by
    have : Subsingleton K := h
    exact e.toHomeomorph.symm.toEquiv.injective.subsingleton
  subgroup K _ _ h H _ := by
    have : Subsingleton K := h
    exact (inferInstance : Subsingleton H)
  quotient K _ _ h N _ _ := by
    have : Subsingleton K := h
    exact (QuotientGroup.mk_surjective (s := N)).subsingleton

theorem isCompactLieGroup_circle : IsCompactLieGroup Circle :=
  ⟨inferInstance, 1, inferInstance, LieGroup.of_le (n := ω) le_top⟩

theorem bot_mem_restrict_trivialGroups_circle :
    (⊥ : Subgroup Circle) ∈
      restrict (fun (K : Type) [Group K] [TopologicalSpace K] => Subsingleton K) Circle := by
  rw [mem_restrict, Subgroup.coe_bot]
  exact ⟨isClosed_singleton,
    ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩⟩

end GlobalFamily.Widening.FIntersectG
