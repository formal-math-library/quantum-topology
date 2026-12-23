/-
The universal pairing of formal combinations of closed manifolds.
-/
import Canon.Bordism.UniversalPairing

/-!
# The universal pairing of closed manifolds on formal combinations

## Main results

* `Checks.ClosedPairing.closedUniversalPairing_sum`: the pairing of two formal combinations.
* `Checks.ClosedPairing.exists_bilinear`: it is the bilinear extension of the disjoint union,
  composed with the conjugate-linear extension of the reversal in the second variable.
-/

open BordismB Finsupp
open scoped ComplexConjugate

namespace Checks.ClosedPairing

variable {n : ℕ}

/-- **The pairing of two formal combinations** of closed manifolds. -/
theorem closedUniversalPairing_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℂ)
    (b : κ → ℂ) (M : ι → ClosedOrientedManifold n) (N : κ → ClosedOrientedManifold n) :
    closedUniversalPairing n (∑ i ∈ s, single (DiffeoClass.mk (M i)) (a i))
        (∑ j ∈ t, single (DiffeoClass.mk (N j)) (b j)) =
      ∑ i ∈ s, ∑ j ∈ t, single (DiffeoClass.mk ((M i).sum (N j).reverse)) (a i * conj (b j)) := by
  rw [Finset.sum_comm]
  simp [closedUniversalPairing, DiffeoClass.reverse_mk, DiffeoClass.disjointUnion_mk]

/-- **The bilinear pairing** of closed manifolds is the disjoint union. Reversal of the orientation
in the second variable makes it the universal pairing. -/
theorem exists_bilinear (n : ℕ) :
    ∃ B : (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ),
      (∀ M N, B (single (DiffeoClass.mk M) 1) (single (DiffeoClass.mk N) 1) =
        single (DiffeoClass.mk (M.sum N)) 1) ∧
      ∀ x y, closedUniversalPairing n x y = B x (DiffeoClass.reverseConj n y) := by
  let B : (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ) :=
    lsum ℂ fun M => LinearMap.toSpanSingleton ℂ _ (lmapDomain ℂ ℂ M.disjointUnion)
  have hB : ∀ M N a b, B (single M a) (single N b) = single (M.disjointUnion N) (a * b) := by
    intro M N a b
    simp [B]
  refine ⟨B, fun M N => ?_, fun x y => ?_⟩
  · rw [hB, DiffeoClass.disjointUnion_mk, one_mul]
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | single M a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | single N b => simp [closedUniversalPairing, DiffeoClass.reverseConj, hB]

end Checks.ClosedPairing
