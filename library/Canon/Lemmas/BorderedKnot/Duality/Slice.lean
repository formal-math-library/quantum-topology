/-
Coordinates of tensors at the pure elements of the second factor.
-/
import Canon.Lemmas.BorderedKnot.Duality.CanonicalDD
import Canon.Lemmas.BorderedKnot.Duality.DD.Tensor
import Canon.Lemmas.BorderedKnot.Duality.Words
import Mathlib.Algebra.Module.BigOperators

/-!
# Coordinates of tensors

The coordinate of a tensor of two slice algebras at a pure element `p` of the second one is an
element of the first.  The coordinate of a product at `p` is the sum over the factorisations of
`p` of the products of the coordinates at the factors, and the coordinate of the differential
adds to the differential of the coordinate at `p` those at the elements whose differential has
`p` as a term.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DD.sliceTensor_mul`: coordinates of products.
* `BorderedKnot.DD.sliceTensor_dTensor`: coordinates of differentials.
-/

open scoped TensorProduct

namespace BorderedKnot

namespace PureElement

variable {m k : ℕ} {S : Finset ℕ}

/-- Finitely many pure elements weigh no more than a given one at every point. -/
theorem finite_setOf_totalWeight_le (p : PureElement m k S) :
    {q : PureElement m k S | ∀ t, q.totalWeight t ≤ p.totalWeight t}.Finite := by
  refine (finite_setOf_weight_le (∑ t ∈ Finset.Icc 1 m, p.totalWeight t)).subset fun q hq t => ?_
  by_cases ht : t ∈ Finset.Icc 1 m
  · exact ((Nat.le_add_right _ _).trans (hq t)).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht)
  · rw [Finset.mem_Icc] at ht
    simp [q.support t (by omega)]

/-- The pure elements that weigh no more than a given one. -/
noncomputable def below (p : PureElement m k S) : Finset (PureElement m k S) :=
  (finite_setOf_totalWeight_le p).toFinset

/-- Membership in the elements below. -/
theorem mem_below {p q : PureElement m k S} :
    q ∈ below p ↔ ∀ t, q.totalWeight t ≤ p.totalWeight t :=
  Set.Finite.mem_toFinset _

end PureElement

namespace DD

open SliceAlgebra

variable {m₂ k₂ m k : ℕ} {S₂ S : Finset ℕ}

/-- The coefficient at a pure element as a linear map. -/
noncomputable def coeffAt (p : PureElement m k S) : SliceAlgebra m k S →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.lapply p).comp toFinsupp.toLinearMap

@[simp]
theorem coeffAt_apply (p : PureElement m k S) (a : SliceAlgebra m k S) :
    coeffAt p a = coeff a p := rfl

/-- The coordinate of a tensor at a pure element of the second factor. -/
noncomputable def sliceTensor (p : PureElement m k S) :
    Tensor m₂ k₂ S₂ m k S →ₗ[ZMod 2] SliceAlgebra m₂ k₂ S₂ :=
  (TensorProduct.rid (ZMod 2) _).toLinearMap ∘ₗ (coeffAt p).lTensor _

/-- The coordinate of an elementary tensor. -/
@[simp]
theorem sliceTensor_tmul (p : PureElement m k S) (a : SliceAlgebra m₂ k₂ S₂)
    (b : SliceAlgebra m k S) : sliceTensor p (a ⊗ₜ[ZMod 2] b) = coeff b p • a := by
  simp [sliceTensor]

open Classical in
/-- The pairs of factors of a pure element. -/
noncomputable def factors (p : PureElement m k S) :
    Finset (PureElement m k S × PureElement m k S) :=
  (p.below ×ˢ p.below).filter fun qr => PureElement.mul qr.1 qr.2 = some p

/-- Membership in the factors. -/
theorem mem_factors {p : PureElement m k S} {qr : PureElement m k S × PureElement m k S} :
    qr ∈ factors p ↔ PureElement.mul qr.1 qr.2 = some p := by
  simp only [factors, Finset.mem_filter, Finset.mem_product, PureElement.mem_below]
  exact ⟨fun h => h.2, fun h => ⟨⟨fun t => by rw [PureElement.totalWeight_mul h t]; omega,
    fun t => by rw [PureElement.totalWeight_mul h t]; omega⟩, h⟩⟩

/-- The coefficient of a product as a sum over factors. -/
theorem coeff_mul (a b : SliceAlgebra m k S) (p : PureElement m k S) :
    coeff (a * b) p = ∑ qr ∈ factors p, coeff a qr.1 * coeff b qr.2 := by
  classical
  simp only [coeff_eq]
  induction a using SliceAlgebra.induction_linear with
  | zero => simp
  | add a a' h h' => simp [add_mul, h, h', Finset.sum_add_distrib]
  | single q r =>
    induction b using SliceAlgebra.induction_linear with
    | zero => simp
    | add b b' h h' =>
      simp only [mul_add, map_add, Finsupp.add_apply, h, h', Finset.sum_add_distrib]
    | single q' r' =>
      have key : toFinsupp (ofOption (PureElement.mul q q')) p =
          if (q, q') ∈ factors p then 1 else 0 := by
        simp only [mem_factors]
        cases hm : PureElement.mul q q' with
        | none => simp [ofOption]
        | some c => simp [ofOption, Finsupp.single_apply]
      have hsum : ∀ qr : PureElement m k S × PureElement m k S,
          Finsupp.single q r qr.1 * Finsupp.single q' r' qr.2 =
            if (q, q') = qr then r * r' else 0 := fun qr => by
        rcases qr with ⟨a, b⟩
        simp only [Finsupp.single_apply, Prod.mk.injEq, ite_and]
        split_ifs <;> simp
      simp only [map_smul, toFinsupp_basisElem, Finsupp.smul_single, smul_eq_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, mul_def, mulHom_basisElem, Finsupp.smul_apply, key, hsum,
        Finset.sum_ite_eq]
      split_ifs <;> simp [mul_comm]

/-- The coordinate of a product. -/
theorem sliceTensor_mul (p : PureElement m k S) (s t : Tensor m₂ k₂ S₂ m k S) :
    sliceTensor p (s * t) = ∑ qr ∈ factors p, sliceTensor qr.1 s * sliceTensor qr.2 t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' h h' => simp only [add_mul, map_add, h, h', Finset.sum_add_distrib]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' h h' => simp only [mul_add, map_add, h, h', Finset.sum_add_distrib]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, sliceTensor_tmul, coeff_mul, Finset.sum_smul,
        smul_mul_smul_comm]

open Classical in
/-- The elements whose differential has a given term. -/
noncomputable def raisers (p : PureElement m k S) : Finset (PureElement m k S) :=
  p.below.filter fun q => ∃ j, PureElement.deriv j q = some p

/-- The coefficient of a differential as a sum over the raisers. -/
theorem coeff_differential (a : SliceAlgebra m k S) (p : PureElement m k S) :
    coeff (differential a) p =
      ∑ q ∈ raisers p, coeff a q * coeff (differential (basisElem q)) p := by
  classical
  simp only [coeff_eq]
  induction a using SliceAlgebra.induction_linear with
  | zero => simp
  | add a a' h h' =>
    simp only [map_add, Finsupp.add_apply, h, h', add_mul, Finset.sum_add_distrib]
  | single q r =>
    simp only [map_smul, toFinsupp_basisElem, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq]
    split_ifs with hq
    · rfl
    · rw [differential_basisElem, map_sum, Finsupp.finsetSum_apply,
        Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      by_contra hne
      obtain ⟨-, hj⟩ := coeff_ofOption_eq_one hne
      exact hq (Finset.mem_filter.2 ⟨PureElement.mem_below.2 fun t =>
        ((PureElement.of_deriv_eq_some hj).2.2 t).symm.le, j, hj⟩)

/-- The coordinate of a differential. -/
theorem sliceTensor_dTensor (p : PureElement m k S) (s : Tensor m₂ k₂ S₂ m k S) :
    sliceTensor p (dTensor s) = differential (sliceTensor p s) +
      ∑ q ∈ raisers p, coeff (differential (basisElem q)) p • sliceTensor q s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' h h' =>
    simp only [map_add, h, h', smul_add, Finset.sum_add_distrib]
    abel
  | tmul a b =>
    simp only [dTensor_tmul, map_add, sliceTensor_tmul, map_smul, coeff_differential b p,
      Finset.sum_smul, smul_smul, mul_comm]

end DD

end BorderedKnot
