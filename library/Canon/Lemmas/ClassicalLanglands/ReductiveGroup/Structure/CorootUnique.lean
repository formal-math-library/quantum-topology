/-
Uniqueness of coroots by the trace form of a representation.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction
import Mathlib.LinearAlgebra.Trace

/-!
# Coroots are unique

For a representation `M` the form `(ξ, η) ↦ tr (ξ η | M)` on the Lie algebra is invariant, so it
pairs a torus vector `d` with a bracket of vectors of the roots `α` and `-α` to a multiple of
`d(α)`. If two coroots of `α` differ by `δ`, then `tr ((dδ)^2 | M) = ∑ dim M_μ · δ(μ)^2` vanishes
for every `M`, and as every character of the torus is a weight of some representation, `δ = 0`.
No information on the dimension of the root spaces is used.

## Main results

* `HopfAlgebra.BorelTorus.IsCoroot.unique`: a root has at most one coroot.
-/

noncomputable section

open Coalgebra WithConv

universe u v w

namespace FDComod

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X]

/-- The trace form of a representation is invariant. -/
theorem trace_lieAction_lie (M : FDComod k H) (a b c : PointDerivation k H) :
    LinearMap.trace k M (M.lieAction a ∘ₗ M.lieAction ⁅b, c⁆) =
      LinearMap.trace k M (M.lieAction ⁅a, b⁆ ∘ₗ M.lieAction c) := by
  simp only [LieHom.map_lie, Ring.lie_def, ← Module.End.mul_eq_comp, mul_sub, sub_mul, map_sub,
    ← mul_assoc]
  rw [LinearMap.trace_mul_cycle k (M.lieAction a) (M.lieAction c) (M.lieAction b)]

/-- An operator acting by a scalar on each weight space has as trace the sum of the scalars with
the dimensions of the weight spaces as multiplicities. -/
theorem trace_eq_sum_of_forall_weightSpace (φ : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H)
    (T : M →ₗ[k] M) (f : X → k) (hT : ∀ μ, ∀ v ∈ weightSpace φ M μ, T v = f μ • v) :
    LinearMap.trace k M T = ∑ μ ∈ (finite_setOf_weightSpace_ne_bot φ M).toFinset,
      f μ * (Module.finrank k (weightSpace φ M μ) : k) := by
  classical
  have hsum : T = ∑ μ ∈ (finite_setOf_weightSpace_ne_bot φ M).toFinset,
      f μ • act (weightFunctional φ μ) M := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ μ, weightSpace φ M μ := iSup_weightSpace φ M ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mem μ x hx =>
      rw [hT μ x hx, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, act_weightFunctional_eq φ M hx, smul_ite, smul_zero,
        Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      split_ifs with hμ
      · rfl
      · rw [not_ne_iff] at hμ
        rw [hμ, Submodule.mem_bot] at hx
        rw [hx, smul_zero]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  exact LinearMap.IsProj.trace ⟨act_weightFunctional_mem φ M μ, fun v hv => by
    rw [act_weightFunctional_eq φ M hv, if_pos rfl]⟩

/-- Every character of a closed torus is a weight of some representation. -/
theorem exists_weightSpace_ne_bot {φ : H →ₐc[k] AddMonoidAlgebra k X}
    (hφ : Function.Surjective φ) (x : X) : ∃ M : FDComod k H, weightSpace φ M x ≠ ⊥ := by
  classical
  obtain ⟨a, ha⟩ := hφ (AddMonoidAlgebra.single x 1)
  obtain ⟨M, hM⟩ := exists_mem_coeffSpan (k := k) a
  refine ⟨M, fun hbot => one_ne_zero (α := k) ?_⟩
  have hker : coeffSpan M ≤ LinearMap.ker (weightFunctional φ x) := by
    refine iSup_le fun η => ?_
    rintro _ ⟨v, rfl⟩
    have h := act_weightFunctional_mem φ M x v
    rw [hbot, Submodule.mem_bot] at h
    rw [LinearMap.mem_ker, ← apply_act, h, map_zero]
  calc (1 : k) = weightFunctional φ x a := by
        show _ = (φ a).coeff x
        rw [ha]; simp
    _ = 0 := hker hM

end FDComod

namespace HopfAlgebra

namespace BorelTorus

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X)

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The differential of a cocharacter is the torus vector of its linear form. -/
theorem cocharacterDerivation_eq_torusLie (l : X →+ ℤ) :
    P.cocharacterDerivation l = torusLieHom P.torus ((Int.castAddHom k).comp l) :=
  rfl

/-- A root has at most one coroot. -/
theorem IsCoroot.unique {α : X} {l l' : X →+ ℤ} (hl : P.IsCoroot α l) (hl' : P.IsCoroot α l') :
    l = l' := by
  rw [← sub_eq_zero]
  set δ := l - l' with hδ
  have hα : δ α = 0 := by rw [hδ, AddMonoidHom.sub_apply, hl.2.1, hl'.2.1, sub_self]
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨M, hM⟩ := FDComod.exists_weightSpace_ne_bot P.torus_surjective x
  set D : X →+ k := (Int.castAddHom k).comp δ with hD
  have hmem : torusLie P.torus D ∈ Submodule.span k
      (Set.image2 (fun x y : PointDerivation k H => ⁅x, y⁆)
        (P.weightSpace α) (P.weightSpace (-α))) := by
    have h : torusLie P.torus D = P.cocharacterDerivation l - P.cocharacterDerivation l' := by
      rw [cocharacterDerivation_eq_torusLie, cocharacterDerivation_eq_torusLie, ← map_sub,
        torusLieHom_apply]
      congr 1
      ext y
      simp [hD, hδ]
    rw [h]
    exact Submodule.sub_mem _ hl.2.2 hl'.2.2
  have hzero : LinearMap.trace k M
      (M.lieAction (torusLie P.torus D) ∘ₗ M.lieAction (torusLie P.torus D)) = 0 := by
    refine Submodule.span_induction (p := fun t _ => LinearMap.trace k M
      (M.lieAction (torusLie P.torus D) ∘ₗ M.lieAction t) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, ha, b, -, rfl⟩
      rw [FDComod.trace_lieAction_lie, P.mem_weightSpace_iff_forall_lie.1 ha D, map_smul]
      simp [hD, hα]
    · simp
    · intro a b _ _ ha hb
      rw [map_add, LinearMap.comp_add, map_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [map_smul, LinearMap.comp_smul, map_smul, ha, smul_zero]
  rw [FDComod.trace_eq_sum_of_forall_weightSpace P.torus M _ (fun μ => D μ * D μ)
    fun μ v hv => by
      rw [LinearMap.comp_apply, M.lieAction_torusLie_of_mem hv, map_smul,
        M.lieAction_torusLie_of_mem hv, smul_smul]] at hzero
  set S := (FDComod.finite_setOf_weightSpace_ne_bot P.torus M).toFinset with hS
  have hint : ∑ μ ∈ S, δ μ * δ μ *
      (Module.finrank k (FDComod.weightSpace P.torus M μ) : ℤ) = 0 := by
    apply Int.cast_injective (α := k)
    simpa [hD] using hzero
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ =>
    mul_nonneg (mul_self_nonneg _) (Int.natCast_nonneg _)).1 hint x
      (by simpa [hS] using hM)
  simpa [hM] using hx

end BorelTorus

end HopfAlgebra
