/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.CoefficientTransfer.Transfer
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Products of homogeneous polynomials and changes by coefficients

Products of homogeneous Laurent polynomials are homogeneous, the span over the group ring of the
coefficients acts on products with coefficients through their integer combinations, and changing
each member of a family by a coefficient changes neither spans nor independence.

## Main results

* `Cluster.IsHomogeneousFor.finsuppProd`: products with multiplicities.
* `Cluster.SemifieldSeed.linearIndependent_of_coeff_mul`: from the integers to the group ring.
* `Cluster.SemifieldSeed.span_coeff_mul_eq`, `linearIndependent_coeff_mul`: changes by
  coefficients.
-/

namespace Cluster

open ClusterAlgebra

variable {ι : Type*} [Fintype ι] {B : Matrix ι ι ℤ}

/-- One is homogeneous of degree zero. -/
theorem IsHomogeneousFor.one : IsHomogeneousFor B 0 1 := by
  have h := IsHomogeneousFor.single (B := B) (0 : (ι → ℤ) × (ι → ℤ)) 1
  simpa [AddMonoidAlgebra.one_def] using h

/-- Powers are homogeneous. -/
theorem IsHomogeneousFor.pow {δ : ι → ℤ} {G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}
    (hG : IsHomogeneousFor B δ G) (k : ℕ) : IsHomogeneousFor B (k • δ) (G ^ k) := by
  induction k with
  | zero => simpa using IsHomogeneousFor.one
  | succ k ih => rw [pow_succ, succ_nsmul]; exact ih.mul hG

/-- **Products with multiplicities are homogeneous.** -/
theorem IsHomogeneousFor.finsuppProd {τ : Type*} {δ : τ → ι → ℤ}
    {G : τ → AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))} (hG : ∀ t, IsHomogeneousFor B (δ t) (G t))
    (m : τ →₀ ℕ) :
    IsHomogeneousFor B (m.sum fun t k => k • δ t) (m.prod fun t k => G t ^ k) := by
  classical
  induction m using Finsupp.induction with
  | zero => simpa using IsHomogeneousFor.one
  | single_add t k m ht _ ih =>
    rw [Finsupp.prod_add_index_of_disjoint (by simp [*]),
      Finsupp.sum_add_index_of_disjoint (by simp [*]),
      Finsupp.prod_single_index (h := fun t k => G t ^ k) (pow_zero _),
      Finsupp.sum_single_index (h := fun t k => k • δ t) (zero_nsmul _)]
    exact ((hG t).pow k).mul ih

namespace SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {J : Type*} {v : J → F}

omit [Fintype ι] in
/-- A coefficient times an element is a multiple of it. -/
theorem coeff_mul_eq_smul (p : P) (z : F) : coeff p * z = MonoidAlgebra.of ℤ P p • z := by
  rw [Algebra.smul_def]
  rfl

/-- **Independence over the integers of the products with coefficients is independence over the
group ring.** -/
theorem linearIndependent_of_coeff_mul
    (h : LinearIndependent ℤ fun t : J × P => coeff t.2 * v t.1) :
    LinearIndependent (MonoidAlgebra ℤ P) v := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc j hj
  rw [← MonoidAlgebra.coeff_eq_zero]
  refine Finsupp.ext fun p => ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  refine hne (h ((s.sigma fun j => (c j).coeff.support).map
      (Equiv.sigmaEquivProd J P).toEmbedding) (fun t => (c t.1).coeff t.2) ?_ (j, p) ?_)
  · rw [Finset.sum_map, Finset.sum_sigma, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_sum_support]
    rfl
  · exact Finset.mem_map.2 ⟨⟨j, p⟩,
      Finset.mem_sigma.2 ⟨hj, Finsupp.mem_support_iff.2 hne⟩, rfl⟩

/-- **Changing by coefficients keeps spans.** -/
theorem span_coeff_mul_eq (p : J → P) :
    Submodule.span (MonoidAlgebra ℤ P) (Set.range fun j => coeff (p j) * v j) =
      Submodule.span (MonoidAlgebra ℤ P) (Set.range v) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
  · show coeff (p j) * v j ∈ _
    rw [coeff_mul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h : v j = coeff (p j)⁻¹ * (coeff (p j) * v j) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [SetLike.mem_coe, h, coeff_mul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Changing by coefficients keeps independence.** -/
theorem linearIndependent_coeff_mul (h : LinearIndependent (MonoidAlgebra ℤ P) v) (p : J → P) :
    LinearIndependent (MonoidAlgebra ℤ P) fun j => coeff (p j) * v j := by
  let u : J → (MonoidAlgebra ℤ P)ˣ := fun j =>
    (Units.map (MonoidAlgebra.of ℤ P)) (toUnits (p j))
  have e : (fun j => coeff (p j) * v j) = fun j => u j • v j :=
    funext fun j => by rw [coeff_mul_eq_smul]; rfl
  rw [e]
  exact h.units_smul u

end SemifieldSeed

end Cluster
