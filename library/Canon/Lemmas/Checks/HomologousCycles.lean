/-
The chains between two cycles and the homology classes of the cycles.
-/
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Triangulation.ChainBetween

/-!
# Chains between cycles and homology classes

A chain from one singular cycle to another exists exactly when the cycles are homologous.  So some
positive multiple of a cycle bounds a chain exactly when its homology class has finite order: this
is how an invariant of flat connections on a bundle that is not trivial is defined, the odd
homology of a classifying space being torsion.

## Main results

* `Checks.nonempty_chainBetween_iff`: chains between two cycles and their homology classes.
* `Checks.exists_chainBetween_nsmul_iff`: a multiple of a cycle bounds exactly when the class of the
  cycle has finite order.
-/

universe u

open AlgebraicTopology

namespace Checks

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

/-- The homology class of an integral singular chain, given by its coefficients. -/
noncomputable def singularClass (z : singularChain X d) : (singularChainComplexB ℤ X).homology d :=
  cycleClass ℤ (singularChainComplexB ℤ X) d ((singularChainLinearEquivFinsupp ℤ X d).symm z)

/-- **There is a chain from one cycle to another exactly when they are homologous.** -/
theorem nonempty_chainBetween_iff {y y' : singularChain X d}
    (hy : singularChainBoundary X d y = 0) (hy' : singularChainBoundary X d y' = 0) :
    Nonempty (ChainBetween y y') ↔ singularClass y' = singularClass y := by
  rw [singularClass, singularClass, cycleClass_symm_eq_iff y' y hy' hy]
  exact ⟨fun ⟨z⟩ => ⟨z.chain, z.boundary_eq⟩, fun ⟨a, ha⟩ => ⟨⟨a, ha⟩⟩⟩

/-- The class of a multiple of a cycle is the multiple of its class. -/
theorem singularClass_nsmul {y : singularChain X d} (hy : singularChainBoundary X d y = 0) (N : ℕ) :
    singularClass (N • y) = N • singularClass y := by
  have e := (singularChainLinearEquivFinsupp ℤ X d).symm.map_smul (N : ℤ) y
  have h := cycleClass_smul ℤ d (N : ℤ) _ (isCycle_singularChainLinearEquivFinsupp_symm y hy)
  rw [← e] at h
  rw [← natCast_zsmul y, ← natCast_zsmul (singularClass y)]
  exact h.trans (Int.cast_smul_eq_zsmul ℤ _ _)

/-- **A positive multiple of a cycle bounds a chain exactly when the class of the cycle has finite
order.** -/
theorem exists_chainBetween_nsmul_iff {y : singularChain X d}
    (hy : singularChainBoundary X d y = 0) :
    (∃ N : ℕ, 0 < N ∧ Nonempty (ChainBetween 0 (N • y))) ↔ IsOfFinAddOrder (singularClass y) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine exists_congr fun N => and_congr_right fun _ => ?_
  have hN : singularChainBoundary X d (N • y) = 0 := by rw [map_nsmul, hy, smul_zero]
  have h0 : singularClass (0 : singularChain X d) = 0 := by
    rw [singularClass, map_zero, cycleClass_zero]
  rw [nonempty_chainBetween_iff (map_zero _) hN, singularClass_nsmul hy, h0]

end Checks
