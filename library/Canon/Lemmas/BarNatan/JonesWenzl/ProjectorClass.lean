/-
The class of the categorified projector on a number of strands.
-/
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Lemmas.BarNatan.JonesWenzl.ProjectorModel
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum

/-!
# The class of the categorified projector

With differentials that lower the degree the categorified projector is homotopy equivalent to a
complex of finite type, and every such complex has the Laurent expansion of the Jones–Wenzl
element as its class.  On two strands this is `1 - (q - q³ + q⁵ - ⋯) e`: a turnback in the degree
`-k` carries the shift `2k - 1`.

## Main results

* `BarNatan.exists_finiteType_categorifiedProjector`: a model of finite type.
* `BarNatan.eulerClass_of_homotopyEquiv_categorifiedProjector`: the class of every model is the
  Jones–Wenzl element.
* `BarNatan.eulerCoeff_categorifiedProjector_two`: its coefficients at the turnback on two
  strands.
-/

open CategoryTheory HahnSeries
open scoped LaurentSeries RatFunc

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram TL)

variable {n : ℕ}

/-- The categorified projector with differentials lowering the degree is homotopy equivalent to
a complex of finite type whose class is the Jones–Wenzl element. -/
theorem exists_finiteType_categorifiedProjector (n : ℕ) :
    ∃ (P : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ) (hfin : IsFiniteType P),
      Nonempty (HomotopyEquiv P (categorifiedProjector ℚ (c := ComplexShape.down ℤ)
        (Or.inr rfl) n)) ∧
      eulerClass P hfin =
        laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) := by
  have hB := isCategorifiedProjector_categorifiedProjector ℚ (c := ComplexShape.down ℤ)
    (Or.inr rfl) n
  obtain ⟨P, hP⟩ := exists_twistModel_down ℚ n
  have hC := hP.isContractibleUnderTurnbacks hB
  obtain ⟨z, hs, hz, hy⟩ := hP.exists_identity_turnback
  have hfin : IsFiniteType P := ⟨⟨0, hP.isZero_of_pos⟩, fun N => (hP.finite N).subset fun y hy => by
    simp only [Set.mem_ofPred_eq, one_mul] at hy ⊢
    exact hy⟩
  refine ⟨P, hfin, hP.nonempty_homotopyEquiv hB, ?_⟩
  rw [eulerClass_eq_signedClass]
  exact signedClass_eq_laurentExpand (Or.inr rfl) _ ⟨0, hP.isZero_of_pos⟩
    ⟨⟨0, z⟩, rfl, hs, hz, hy⟩ fun i h => (hC.turnback_contractible i h).1

/-- **The class of the categorified projector is the Jones–Wenzl element**: so is the class of
every complex of finite type homotopy equivalent to it. -/
theorem eulerClass_of_homotopyEquiv_categorifiedProjector
    (P : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ) (hfin : IsFiniteType P)
    (e : HomotopyEquiv P (categorifiedProjector ℚ (c := ComplexShape.down ℤ) (Or.inr rfl) n)) :
    eulerClass P hfin =
      laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) := by
  obtain ⟨Q, hQ, ⟨f⟩, h⟩ := exists_finiteType_categorifiedProjector n
  rw [← h, eulerClass_eq_signedClass, eulerClass_eq_signedClass]
  exact signedClass_eq_of_homotopyEquiv (Or.inr rfl) _ _ (e.trans f.symm)

/-- The expansion of `q / (1 + q²)` is `q - q³ + q⁵ - ⋯`. -/
theorem coeff_q_mul_inv_one_add_sq (k : ℕ) :
    (single (1 : ℤ) (1 : ℚ) * (1 + single (2 : ℤ) (1 : ℚ))⁻¹).coeff (2 * k + 1) = (-1) ^ k ∧
      (single (1 : ℤ) (1 : ℚ) * (1 + single (2 : ℤ) (1 : ℚ))⁻¹).coeff (2 * k) = 0 := by
  set S : ℚ⸨X⸩ := single (1 : ℤ) (1 : ℚ) * (1 + single (2 : ℤ) (1 : ℚ))⁻¹ with hS
  let A : PowerSeries ℚ := PowerSeries.mk fun m => if Odd m then (-1) ^ (m / 2) else 0
  have hne : (1 + single (2 : ℤ) (1 : ℚ) : ℚ⸨X⸩) ≠ 0 := fun h => by
    simpa using congrArg (fun x : ℚ⸨X⸩ => x.coeff 0) h
  have hA : (A : ℚ⸨X⸩) = S := by
    rw [hS, eq_mul_inv_iff_mul_eq₀ hne,
      show (1 + single (2 : ℤ) (1 : ℚ) : ℚ⸨X⸩) =
        (((1 : PowerSeries ℚ) + PowerSeries.X ^ 2 : PowerSeries ℚ) : ℚ⸨X⸩) by
        simp [PowerSeries.coe_add, PowerSeries.coe_pow],
      show single (1 : ℤ) (1 : ℚ) = ((PowerSeries.X : PowerSeries ℚ) : ℚ⸨X⸩) by
        simp,
      ← PowerSeries.coe_mul]
    congr 1
    ext m
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X]
    rcases m with - | - | m
    · simp [A]
    · simp [A]
    · simp only [A, PowerSeries.coeff_mk]
      rw [show m + 1 + 1 = m + 2 from rfl, show (m + 2) / 2 = m / 2 + 1 by omega,
        if_pos (Nat.le_add_left 2 m), Nat.add_sub_cancel, if_neg (by omega : ¬(m + 2 = 1))]
      simp only [Nat.odd_add, even_two, iff_true]
      split_ifs <;> ring
  rw [← hA, show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
    show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
    LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
  simp only [A, PowerSeries.coeff_mk]
  refine ⟨?_, if_neg (by simp)⟩
  rw [if_pos (by simp)]
  congr 1
  omega

/-- The expansion of the element on two strands. -/
theorem laurentExpand_jonesWenzl_two_eq :
    laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2) =
      1 - (single (1 : ℤ) (1 : ℚ) * (1 + single (2 : ℤ) (1 : ℚ))⁻¹) •
        TL.basis ℚ⸨X⸩ loopSeries 2 (Diagram.cupCap 0 (Nat.lt_succ_self 1)) := by
  have hq : loopSeries = single (-1 : ℤ) (1 : ℚ) * (1 + single (2 : ℤ) (1 : ℚ)) := by
    rw [loopSeries, mul_add, mul_one, single_mul_single, mul_one, add_comm]
    norm_num
  rw [TemperleyLiebB.jonesWenzl_two, laurentExpand_eq_mapCoeff, map_sub, map_one,
    TemperleyLiebB.TL.mapCoeff_smul, TL.gen_eq, TemperleyLiebB.TL.mapCoeff_basis,
    Ring.inverse_eq_inv', map_inv₀, algebraMap_loopValue, hq, mul_inv, inv_single]
  norm_num

/-- **The shifts of the projector on two strands**: in a model of finite type the turnback has
the coefficient `(-1) ^ (k + 1)` at `q ^ (2k + 1)` and none at the even powers, and the identity
has the coefficient `1` at `q ^ 0` alone. -/
theorem eulerCoeff_categorifiedProjector_two
    (P : ChainComplex (Mat_ (ShiftedDotted ℚ (2 + 2))) ℤ) (hfin : IsFiniteType P)
    (e : HomotopyEquiv P (categorifiedProjector ℚ (c := ComplexShape.down ℤ) (Or.inr rfl) 2))
    (k : ℕ) :
    eulerCoeff P (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (2 * k + 1) = (-1) ^ (k + 1) ∧
      eulerCoeff P (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (2 * k) = 0 ∧
      eulerCoeff P (Diagram.id 2) 0 = 1 := by
  have h := eulerClass_of_homotopyEquiv_categorifiedProjector P hfin e
  rw [laurentExpand_jonesWenzl_two_eq, ← TL.basis_id] at h
  have key : ∀ E, ofSuppBddBelow (eulerCoeff P E) (bddBelow_support_eulerCoeff hfin E) =
      (TL.basis ℚ⸨X⸩ loopSeries 2).repr (eulerClass P hfin) E := fun E => by
    rw [eulerClass, Module.Basis.repr_sum_self]
  simp only [h, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at key
  have hne : Diagram.id 2 ≠ Diagram.cupCap 0 (Nat.lt_succ_self 1) := by decide
  have he := congrArg HahnSeries.coeff (key (Diagram.cupCap 0 (Nat.lt_succ_self 1)))
  have hi := congrArg HahnSeries.coeff (key (Diagram.id 2))
  simp only [if_neg hne, if_pos, mul_one, zero_sub, HahnSeries.coeff_ofSuppBddBelow] at he
  simp only [if_neg hne.symm, if_pos, mul_zero, sub_zero, HahnSeries.coeff_ofSuppBddBelow] at hi
  obtain ⟨c1, c0⟩ := coeff_q_mul_inv_one_add_sq k
  refine ⟨?_, ?_, ?_⟩
  · rw [congrFun he, coeff_neg, c1, pow_succ, mul_neg_one]
  · rw [congrFun he, coeff_neg, c0, neg_zero]
  · rw [congrFun hi, HahnSeries.coeff_one, if_pos rfl]

end BarNatan

end
