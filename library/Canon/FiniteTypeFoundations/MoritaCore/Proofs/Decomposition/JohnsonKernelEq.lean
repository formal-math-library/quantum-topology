import Canon.Casson.Morita.Proofs.Core.BorderedHalf
import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelBridge

/-!
# The Johnson kernel is the kernel of the first Johnson homomorphism

In a boundary word frame a class moves every word within the third term of the lower central
series if and only if it acts trivially on the homology and its Johnson value is zero.

## Main results

* `FiniteTypeFoundations.map_ker_eq_johnsonFiltration`: `M(2)` is the kernel of `τ₁`.
-/

open AlgebraicTopology Function
open FundamentalGroup (mapOfEq fromPath)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore

variable {g : ℕ} {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

/-- **The Johnson kernel `M(2)` is the kernel of the first Johnson homomorphism.** -/
theorem map_ker_eq_johnsonFiltration (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) :
    τ.ker.map (Surface.torelliGroup o).subtype = Surface.johnsonFiltration o x₀ hx₀ 2 := by
  have := hS.pathConnectedSpace
  obtain ⟨E, γ, hγ, hE, Q, k₀, -, -, -, hk₀, hQv⟩ := exists_frameData (o := o) hS hg hx₀
  obtain ⟨Q', hQ', hval⟩ := hτ
  refine le_antisymm ?_ fun φ hφ => ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
    have hmove := JohnsonKernel.apply_mul_inv_mem_of_isJohnsonValue_zero hS (by omega) hx₀ hQ'
      (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)) (by
        have h := hval φ f hf
        rwa [MonoidHom.mem_ker.1 hφ, toAdd_one] at h)
    rw [Subgroup.coe_subtype, mk_mem_johnsonFiltration_iff_frame hx₀ E γ hγ hE]
    intro x
    have h := Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top (hmove (E.symm x))
    rw [map_mul, map_inv, MulEquiv.coe_toMonoidHom, E.apply_symm_apply] at h
    rw [← hf, frameHom_mk]
    exact h
  · rw [mk_mem_johnsonFiltration_iff_frame hx₀ E γ hγ hE] at hφ
    have hmem : φ ∈ Surface.torelliGroup o := by
      rw [mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv]
      refine Matrix.ext_of_mulVec_single fun a => ?_
      rw [Matrix.one_mulVec, ← cl_of, ← cl_apply]
      have h := (formFun_eq_zero_of_mem (hφ (FreeGroup.of a))).1
      rwa [cl_mul, cl_inv, add_neg_eq_zero] at h
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    have hzero := JohnsonKernel.eq_zero_of_isJohnsonValue hS (by omega) hx₀ (fun a => by
      have h := hφ (E a)
      rw [frameHom_mk, E.symm_apply_apply, ← map_inv, ← map_mul] at h
      simpa using Subgroup.map_mem_lowerCentralSeries E.symm.toMonoidHom le_top h) hQ'
      (hval ⟨_, hmem⟩ f rfl)
    exact ⟨⟨_, hmem⟩, MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective
      (hzero.trans toAdd_one.symm)), rfl⟩

end FiniteTypeFoundations
