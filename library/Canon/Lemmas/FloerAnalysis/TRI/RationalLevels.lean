/-
Rational levels on generators with prescribed differences.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rational levels with prescribed values on relations

Each of a family of relations is an integral combination of generators, with an integer attached
to it; in a Heegaard quadruple the relations are the boundaries of the classes of bigons and
triangles, and the integer is the multiplicity at the marked points. Rational numbers can be put
on the generators so that every relation takes its integer, as soon as every integral combination
of relations that vanishes on the generators has total integer zero. Integers need not suffice.

## Main results

* `FloerAnalysis.exists_rat_levels`: existence of the rational levels.
* `FloerAnalysis.rat_levels_iff_sub`: two systems of levels differ by a system of value zero.
-/

namespace FloerAnalysis

open Finsupp

variable {ι κ : Type*}

/-- Let `r` be a family of integral combinations of generators and `v` a family of integers. If
every combination of the `r k` that is zero gives value zero to `v`, then the generators have
rational levels `L` that evaluate on each `r k` to `v k`. -/
theorem exists_rat_levels (r : κ → ι →₀ ℤ) (v : κ → ℤ)
    (h : ∀ c : κ →₀ ℤ, linearCombination ℤ r c = 0 → linearCombination ℤ v c = 0) :
    ∃ L : ι → ℚ, ∀ k, linearCombination ℤ L (r k) = v k := by
  let A := linearCombination ℤ r
  let W := linearCombination ℤ fun k => (v k : ℚ)
  have hW : LinearMap.ker A ≤ LinearMap.ker W := fun c hc => by
    have hWc : W c = ((linearCombination ℤ v c : ℤ) : ℚ) :=
      (apply_linearCombination ℤ (Int.castAddHom ℚ).toIntLinearMap v c).symm
    rw [LinearMap.mem_ker, hWc, h c (LinearMap.mem_ker.1 hc), Int.cast_zero]
  let g : LinearMap.range A →ₗ[ℤ] ℚ :=
    ((LinearMap.ker A).liftQ W hW).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible ℚ).extension_property (LinearMap.range A).subtype
    (LinearMap.range A).injective_subtype g
  refine ⟨fun i => F (single i 1), fun k => ?_⟩
  have hr : linearCombination ℤ (fun i => F (single i 1)) = F :=
    lhom_ext fun i m => by simp [← map_smul, smul_single]
  have hk : A (single k 1) = r k := by simp [A]
  rw [hr, ← hk]
  calc F (A (single k 1)) = g ⟨A (single k 1), LinearMap.mem_range_self A _⟩ :=
        LinearMap.congr_fun hF ⟨A (single k 1), LinearMap.mem_range_self A _⟩
    _ = W (single k 1) := by
        simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [LinearMap.quotKerEquivRange_symm_apply_image A _ (LinearMap.mem_range_self A _)]
        rfl
    _ = v k := by simp [W]

/-- Two assignments of rational levels with the same values on a family of relations differ by
one that vanishes on all of them, and adding such a one keeps the values. -/
theorem rat_levels_iff_sub {r : κ → ι →₀ ℤ} {v : κ → ℚ} {L : ι → ℚ}
    (hL : ∀ k, linearCombination ℤ L (r k) = v k) (L' : ι → ℚ) :
    (∀ k, linearCombination ℤ L' (r k) = v k) ↔
      ∀ k, linearCombination ℤ (L' - L) (r k) = 0 := by
  refine forall_congr' fun k => ?_
  have hsub : linearCombination ℤ (L' - L) (r k) =
      linearCombination ℤ L' (r k) - linearCombination ℤ L (r k) := by
    simp [linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
  rw [hsub, hL k, sub_eq_zero]

end FloerAnalysis
