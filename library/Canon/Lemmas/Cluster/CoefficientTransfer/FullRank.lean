/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed
import Canon.Cluster.TropicalSemifield
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Coefficients of geometric type and full rank

If the coefficients of a seed are monomials in the generators of a tropical semifield, with a
matrix of exponents that has full column rank together with the exchange matrix, then an exponent
vector is determined by its image under the exchange matrix and by its monomial in the
coefficients.

## Main results

* `Cluster.injective_mulVec_prod_of_rank`: that injectivity.
-/

namespace Cluster

open ClusterAlgebra Matrix

variable {P : Type*} [CoefficientSemifield P] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Full rank makes the exponents of the coefficients recoverable.** -/
theorem injective_mulVec_prod_of_rank {gen : κ → P} (hgen : IsTropicalSemifield gen)
    {y : ι → P} {B : Matrix ι ι ℤ} {C : Matrix κ ι ℤ} (hy : ∀ j, y j = ∏ i, gen i ^ C i j)
    (hrank : ((Matrix.fromRows B C).map (fun z : ℤ => (z : ℚ))).rank = Fintype.card ι) :
    Function.Injective fun a : ι → ℤ => (B *ᵥ a, ∏ j, y j ^ a j) := by
  classical
  obtain ⟨e, he, -⟩ := hgen
  set M : Matrix (ι ⊕ κ) ι ℚ := (Matrix.fromRows B C).map (fun z : ℤ => (z : ℚ)) with hM
  have hker : Function.Injective M.mulVec := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range M.mulVecLin) = M.rank from rfl, hrank,
      Module.finrank_pi] at h
    have h0 : Module.finrank ℚ (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)
  intro a a' h
  obtain ⟨hB, hP⟩ := Prod.mk.inj h
  have hC : C *ᵥ a = C *ᵥ a' := by
    have hpow : ∀ b : ι → ℤ, ∀ i : κ, (e (∏ j, y j ^ b j)).toAdd i = (C *ᵥ b) i := fun b i => by
      simp only [map_prod, map_zpow, hy, he, toAdd_prod, toAdd_zpow, toAdd_ofAdd,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finsupp.single_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.sum_ite_eq', mul_comm]
    funext i
    rw [← hpow, ← hpow, hP]
  have hcast : ∀ b : ι → ℤ, M *ᵥ (fun j => (b j : ℚ)) =
      fun k => ((Sum.elim (B *ᵥ b) (C *ᵥ b) k : ℤ) : ℚ) := fun b => by
    funext k
    cases k <;> simp [hM, Matrix.mulVec, dotProduct, Matrix.map_apply]
  have := hker ((hcast a).trans (by rw [hB, hC, ← hcast a']))
  funext j
  exact_mod_cast congrFun this j

end Cluster
