/-
Averaging one of two dual bases.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkPairing

/-!
# Averaging one of two dual bases

For adjoint projections it is enough to project one of two dual bases: the sums in any bilinear map
are those with both projected.

## Main results

* `LinearMap.sum_bilinear_proj_left_eq`: one projection is as good as both.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace LinearMap

variable {k V V' X : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] [AddCommGroup X] [Module k X] {P : V →ₗ[k] V' →ₗ[k] k} {S : Submodule k V}
  {π : V →ₗ[k] V} {π' : V' →ₗ[k] V'}

/-- **One projection is as good as both.** -/
theorem sum_bilinear_proj_left_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (hπ : IsProj S π)
    (had : ∀ v v', P (π v) v' = P v (π' v')) (hl : Function.Injective P) (e : ι → V)
    (e' : Module.Basis ι k V') (he : ∀ i j, P (e i) (e' j) = (Pi.single i 1 : ι → k) j)
    (β : V →ₗ[k] V' →ₗ[k] X) :
    ∑ i, β (π (e i)) (e' i) = ∑ i, β (π (e i)) (π' (e' i)) := by
  have hcol : ∀ j, ∑ i, e'.repr (π' (e' i)) j • e i = π (e j) := fun j => by
    refine hl (e'.ext fun m => ?_)
    have hcoef : ∀ x, P (e j) x = e'.repr x j := fun x =>
      (congrArg (P (e j)) (e'.sum_repr x).symm).trans (by
        simp only [map_sum, map_smul, he, smul_eq_mul]
        simp [Pi.single_apply])
    simp only [map_sum, map_smul, sum_apply, smul_apply, he, had, hcoef]
    simp [Pi.single_apply]
  have hsum : ∀ i, π' (e' i) = ∑ j, e'.repr (π' (e' i)) j • e' j := fun i =>
    (e'.sum_repr _).symm
  symm
  conv_lhs => arg 2; ext i; rw [hsum i, map_sum]; simp only [map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∑ i, e'.repr (π' (e' i)) j • β (π (e i)) (e' j) =
      β (π (∑ i, e'.repr (π' (e' i)) j • e i)) (e' j) := by
    simp [map_sum]
  rw [h, hcol, hπ.map_id _ (hπ.map_mem _)]

end LinearMap
