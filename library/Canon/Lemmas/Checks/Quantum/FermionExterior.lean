/-
The fermionic Fock space of finitely many modes as the exterior algebra of the space of modes.
-/
import Canon.Lemmas.Checks.Quantum.FermionRegion
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The antisymmetric Fock space is the exterior algebra

The states of any number of fermions in the modes `M` are the elements of the exterior algebra of
the space `ℂ^M` of one fermion.  The basis vector of a set of occupied modes is their exterior
product in increasing order.  The creation operator of a mode multiplies by it from the left, and
the annihilation operator contracts with it.

* `Checks.Quantum.exists_exteriorAlgebra_equiv`: the isomorphism with these properties.
-/

open Finset Quantum.Fermion

namespace Checks.Quantum

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The creation operator of a state of one fermion. -/
noncomputable def creation :
    (M → ℂ) →ₗ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Finset M)) :=
  ∑ i, (LinearMap.proj i).smulRight (star (annihilation i)).toLinearMap

theorem creation_apply (v : M → ℂ) (x : EuclideanSpace ℂ (Finset M)) :
    creation v x = ∑ i, v i • star (annihilation i) x := by
  simp [creation, LinearMap.sum_apply]

theorem creation_single (i : M) (x : EuclideanSpace ℂ (Finset M)) :
    creation (Pi.single i 1) x = star (annihilation i) x := by
  rw [creation_apply, Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

/-- Annihilation operators anticommute. -/
theorem annihilation_anticomm (i j : M) :
    annihilation i * annihilation j + annihilation j * annihilation i = 0 := by
  rcases eq_or_ne i j with rfl | h
  · have : annihilation i * annihilation i = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Finset M) ℂ).toBasis.ext fun S => ?_)
      by_cases h : i ∈ S <;> simp [annihilation_apply_single, h]
    rw [this, add_zero]
  · rw [annihilation_mul_annihilation h, neg_add_cancel]

/-- Creation operators anticommute. -/
theorem creation_anticomm (i j : M) :
    star (annihilation i) * star (annihilation j) +
      star (annihilation j) * star (annihilation i) = 0 := by
  rw [← star_mul, ← star_mul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ← map_add, annihilation_anticomm, map_zero]

omit [Fintype M] [LinearOrder M] in
theorem eq_zero_of_eq_neg {y : EuclideanSpace ℂ (Finset M)} (h : y = -y) : y = 0 := by
  ext S
  exact self_eq_neg.1 (congrArg (fun z => z S) h)

theorem creation_comm_apply (i j : M) (x : EuclideanSpace ℂ (Finset M)) :
    star (annihilation i) (star (annihilation j) x) =
      -star (annihilation j) (star (annihilation i) x) :=
  eq_neg_of_add_eq_zero_left (congrArg (fun A => A x) (creation_anticomm i j))

/-- A mode that is occupied takes no further fermion. -/
theorem creation_apply_single_of_mem {i : M} {S : Finset M} (h : i ∈ S) :
    star (annihilation i) (EuclideanSpace.single S (1 : ℂ)) = 0 := by
  have h0 := eq_zero_of_eq_neg
    (creation_comm_apply i i (EuclideanSpace.single (S.erase i) (1 : ℂ)))
  rw [creation_apply_single (notMem_erase i S), insert_erase h, map_smul] at h0
  exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- Creating a fermion in a mode and then annihilating one. -/
theorem annihilation_mul_creation (i j : M) :
    annihilation i * star (annihilation j) + star (annihilation j) * annihilation i =
      if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | h
  · refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Finset M) ℂ).toBasis.ext fun S => ?_)
    by_cases h : i ∈ S
    · simp [annihilation_apply_single, creation_apply_single_of_mem, h, smul_smul,
        creation_apply_single, insert_erase, filter_erase, ← mul_pow]
    · simp [annihilation_apply_single, h, creation_apply_single, smul_smul, ← mul_pow,
        filter_insert]
  · rw [if_neg h, star_annihilation_mul_annihilation h.symm, add_neg_cancel]

theorem creation_mul_self (v : M → ℂ) : creation v * creation v = 0 := by
  refine LinearMap.ext fun x => eq_zero_of_eq_neg ?_
  change creation v (creation v x) = -creation v (creation v x)
  simp only [creation_apply, map_sum, map_smul, smul_sum, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [creation_comm_apply, smul_neg, smul_neg, smul_comm]

/-- A state of several fermions as a vector of the Fock space. -/
noncomputable def ofExterior :
    ExteriorAlgebra ℂ (M → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Finset M) :=
  LinearMap.applyₗ (EuclideanSpace.single ∅ 1) ∘ₗ
    (ExteriorAlgebra.lift ℂ ⟨creation, creation_mul_self⟩).toLinearMap

theorem ofExterior_algebraMap (r : ℂ) :
    ofExterior (algebraMap ℂ (ExteriorAlgebra ℂ (M → ℂ)) r) =
      r • EuclideanSpace.single ∅ 1 := by
  simp [ofExterior, Algebra.algebraMap_eq_smul_one]

theorem ofExterior_ι_mul (v : M → ℂ) (x : ExteriorAlgebra ℂ (M → ℂ)) :
    ofExterior (ExteriorAlgebra.ι ℂ v * x) = creation v (ofExterior x) := by
  simp [ofExterior]

/-- The exterior product of the modes of an increasing list. -/
theorem ofExterior_prod (l : List M) (hl : l.Pairwise (· < ·)) :
    ofExterior (l.map fun i => ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))).prod =
      EuclideanSpace.single l.toFinset 1 := by
  induction l with
  | nil => simpa using ofExterior_algebraMap (M := M) 1
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    have hi : i ∉ l.toFinset := fun h => lt_irrefl i (hl.1 i (List.mem_toFinset.1 h))
    have h0 : l.toFinset.filter (· < i) = ∅ :=
      filter_eq_empty_iff.2 fun j hj => (hl.1 j (List.mem_toFinset.1 hj)).not_gt
    rw [List.map_cons, List.prod_cons, ofExterior_ι_mul, ih hl.2, creation_single,
      creation_apply_single hi, h0, card_empty, pow_zero, one_smul, List.toFinset_cons]

/-- Contraction with a mode annihilates it. -/
theorem ofExterior_contractLeft (i : M) (x : ExteriorAlgebra ℂ (M → ℂ)) :
    ofExterior (CliffordAlgebra.contractLeft (LinearMap.proj i) x) =
      annihilation i (ofExterior x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero]
    refine ((congrArg (annihilation i) (ofExterior_algebraMap r)).trans ?_).symm
    simp [annihilation_apply_single]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x v hx =>
    have h (j : M) : annihilation i (star (annihilation j) (ofExterior x)) =
        (if i = j then ofExterior x else 0) -
          star (annihilation j) (annihilation i (ofExterior x)) := by
      refine eq_sub_of_add_eq ((congrArg (fun A => A (ofExterior x))
        (annihilation_mul_creation i j)).trans ?_)
      split_ifs <;> rfl
    have e : CliffordAlgebra.contractLeft (LinearMap.proj i) (ExteriorAlgebra.ι ℂ v * x) =
        v i • x - ExteriorAlgebra.ι ℂ v * CliffordAlgebra.contractLeft (LinearMap.proj i) x :=
      CliffordAlgebra.contractLeft_ι_mul _ v x
    refine (congrArg ofExterior e).trans ?_
    rw [map_sub, map_smul, ofExterior_ι_mul, hx]
    refine Eq.trans ?_ (congrArg (annihilation i) (ofExterior_ι_mul v x)).symm
    simp only [creation_apply, map_sum, map_smul, h, smul_sub, sum_sub_distrib]
    simp

theorem bijective_ofExterior : Function.Bijective (ofExterior (M := M)) := by
  have hs : Function.Surjective (ofExterior (M := M)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← (EuclideanSpace.basisFun (Finset M) ℂ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    refine ⟨_, (ofExterior_prod (S.sort (· ≤ ·)) S.sortedLT_sort.pairwise).trans ?_⟩
    simp
  have hd : Module.finrank ℂ (ExteriorAlgebra ℂ (M → ℂ)) =
      Module.finrank ℂ (EuclideanSpace ℂ (Finset M)) := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ M).ExteriorAlgebra, finrank_euclideanSpace]
  have : Module.Finite ℂ (ExteriorAlgebra ℂ (M → ℂ)) :=
    .of_basis (Pi.basisFun ℂ M).ExteriorAlgebra
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩

/-- **The antisymmetric Fock space is the exterior algebra of the space of modes.**  The basis
vector of a set of modes is their exterior product in increasing order, creation in a mode is the
exterior product with it from the left, and annihilation is contraction with it. -/
theorem exists_exteriorAlgebra_equiv :
    ∃ Φ : ExteriorAlgebra ℂ (M → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Finset M),
      (∀ l : List M, l.Pairwise (· < ·) →
        Φ (l.map fun i => ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))).prod =
          EuclideanSpace.single l.toFinset 1) ∧
      ∀ (i : M) (x : ExteriorAlgebra ℂ (M → ℂ)),
        Φ (ExteriorAlgebra.ι ℂ (Pi.single i 1) * x) = star (annihilation i) (Φ x) ∧
          Φ (CliffordAlgebra.contractLeft (LinearMap.proj i) x) = annihilation i (Φ x) :=
  ⟨.ofBijective ofExterior bijective_ofExterior, ofExterior_prod, fun i x =>
    ⟨(ofExterior_ι_mul _ x).trans (creation_single i _), ofExterior_contractLeft i x⟩⟩

end Checks.Quantum
