/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Cluster.Scattering.PrincipalCoefficients
import Canon.Lemmas.Cluster.Scattering.Rescale

/-!
# The exponents of fixed data with principal coefficients

The matrix of fixed data with principal coefficients is skew-symmetric on the exchangeable
indices, has the doubled multipliers and is injective. The exponent `p̃*(ν)` has the coordinates
`(p*(ν), ν)` in the basis of `M° ⊕ N`, and the translations by `N` have height zero on every
degree.

## Main statements

* `Cluster.wallExponent_principalCoefficientMatrix`;
* `Cluster.wallHeight_dualBasisPoint_inr`.
-/

noncomputable section

open Matrix

namespace Cluster

variable {ι : Type*} [Fintype ι]

/-- A multiplier divides the lcm of the multipliers. -/
theorem coe_dvd_multiplierLcm (d : ι → ℕ+) (i : ι) : (d i : ℕ) ∣ multiplierLcm d :=
  Finset.dvd_lcm (f := fun i => (d i : ℕ)) (Finset.mem_univ i)

/-- Two copies of the multipliers have the same lcm. -/
theorem multiplierLcm_sumElim_self (d : ι → ℕ+) :
    multiplierLcm (Sum.elim d d) = multiplierLcm d :=
  Nat.dvd_antisymm
    (Finset.lcm_dvd fun i _ => by rcases i with i | i <;> exact coe_dvd_multiplierLcm d i)
    (Finset.lcm_dvd fun i _ => coe_dvd_multiplierLcm (Sum.elim d d) (Sum.inl i))

/-- The factor `D / d i` of a coordinate is not zero. -/
theorem multiplierLcm_div_ne_zero (d : ι → ℕ+) (i : ι) :
    ((multiplierLcm d / d i : ℕ) : ℤ) ≠ 0 := by
  exact_mod_cast (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (multiplierLcm_ne_zero d))
    (coe_dvd_multiplierLcm d i)) (d i).pos).ne'

/-- The points of `M°` have exponents in `M°`. -/
theorem isMultiplierExponent_dualBasisPoint (d : ι → ℕ+) (g : ι → ℤ) :
    IsMultiplierExponent d (dualBasisPoint d g) := fun i => ⟨g i, by
  rw [dualBasisPoint, ← mul_assoc, ← Nat.cast_mul,
    Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)]⟩

/-- The coordinates in the basis of `M°` to those of the walls, as an additive map. -/
def dualBasisHom (d : ι → ℕ+) : (ι → ℤ) →+ ι → ℤ :=
  AddMonoidHom.mk' (dualBasisPoint d) fun _ _ => funext fun _ => mul_add _ _ _

/-- The coordinates in the basis of `M°` determine the point. -/
theorem dualBasisHom_injective (d : ι → ℕ+) : Function.Injective (dualBasisHom d) :=
  fun _ _ h => funext fun i => mul_left_cancel₀ (multiplierLcm_div_ne_zero d i) (congrFun h i)

variable {ex : Finset ι}

/-- An entry of a matrix that is a point of `M°` in the row and in the column gives fixed data
with these multipliers. -/
theorem hasMultipliers_of_dualBasisPoint {B : Matrix ι ex ℤ} {d : ι → ℕ+}
    (hd : ∀ (i : ι) (j : ex), (∃ a : ℤ, B i j = dualBasisPoint d (fun _ => a) i) ∧
      ∃ b : ℤ, B i j = dualBasisPoint d (fun _ => b) j) :
    HasMultipliers B d := by
  intro i j
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hd i j
  exact ⟨by rw [ha]; exact isMultiplierExponent_dualBasisPoint d _ i,
    by rw [hb]; exact isMultiplierExponent_dualBasisPoint d _ j⟩

/-- A degree of fixed data with principal coefficients as a point of `N`. -/
def degreeCoord (ν : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) →₀ ℕ) (a : ι) : ℤ :=
  open scoped Classical in
  ∑ j : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)),
    if a = Sum.elim id id (j : ι ⊕ ι) then (ν j : ℤ) else 0

variable [DecidableEq ι] (B : Matrix ι ex ℤ) (d : ι → ℕ+)

/-- The exponent of a degree of fixed data with principal coefficients is `(p*(ν), ν)`. -/
theorem wallExponent_principalCoefficientMatrix (v : ι → ι → ℤ)
    (hv : ∀ i, ∀ j : ex, B i j = dualBasisPoint d (fun a => v a j) i)
    (ν : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) →₀ ℕ) :
    wallExponent (principalCoefficientMatrix B d) ν =
      dualBasisPoint (Sum.elim d d)
        (Sum.elim (Matrix.of v *ᵥ degreeCoord ν) (degreeCoord ν)) := by
  funext x
  simp only [wallExponent, principalCoefficientMatrix, mulVec, dotProduct, dualBasisPoint,
    multiplierLcm_sumElim_self, of_apply, Function.comp_apply]
  rcases x with i | i
  · simp only [Sum.elim_inl, degreeCoord, mulVec, dotProduct, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv, Finset.sum_eq_single (Sum.elim id id (j : ι ⊕ ι)) (fun a _ ha => by simp [ha])
      (by simp), if_pos rfl, dualBasisPoint, mul_assoc]
  · simp only [Sum.elim_inr, degreeCoord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = Sum.elim id id (j : ι ⊕ ι) <;> simp [h]

/-- Fixed data with principal coefficients have the exponent map of an injective matrix. -/
theorem principalCoefficientMatrix_mulVec_injective :
    Function.Injective (principalCoefficientMatrix B d).mulVec := by
  intro x y h
  funext j
  obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
  have h1 := congrFun h (Sum.inr i)
  simp only [principalCoefficientMatrix, mulVec, dotProduct, of_apply, Sum.elim_inr, ite_mul,
    zero_mul] at h1
  have hiff : ∀ a : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)),
      i = Sum.elim id id (a : ι ⊕ ι) ↔ j = a := by
    intro a
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 a.2
    rw [Subtype.ext_iff, ← hij, ← hb]
    simp
  simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  exact mul_left_cancel₀ (multiplierLcm_div_ne_zero d i) h1

/-- Fixed data with principal coefficients have an injective exponent map. -/
theorem wallExponent_principal_injective :
    Function.Injective (wallExponent (principalCoefficientMatrix B d)) := fun _ _ h =>
  Finsupp.ext fun j =>
    Int.ofNat.inj (congrFun (principalCoefficientMatrix_mulVec_injective B d h) j)

variable {B d}

/-- Fixed data with principal coefficients are skew-symmetric on the exchangeable indices. -/
theorem principalCoefficientMatrix_skew (hB : ∀ i j : ex, B i j = -B j i)
    (i j : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι))) :
    principalCoefficientMatrix B d i j = -principalCoefficientMatrix B d j i := by
  obtain ⟨a, ha, hai⟩ := Finset.mem_map.1 i.2
  obtain ⟨b, hb, hbj⟩ := Finset.mem_map.1 j.2
  simp only [principalCoefficientMatrix, of_apply, ← hai, ← hbj, Function.Embedding.inl_apply,
    Sum.elim_inl, id]
  exact hB ⟨a, ha⟩ ⟨b, hb⟩

/-- Fixed data with principal coefficients have the multipliers on two copies. -/
theorem hasMultipliers_principalCoefficientMatrix (h : HasMultipliers B d) :
    HasMultipliers (principalCoefficientMatrix B d) (Sum.elim d d) := by
  intro x j
  obtain ⟨b, hb, hbj⟩ := Finset.mem_map.1 j.2
  rw [multiplierLcm_sumElim_self]
  simp only [principalCoefficientMatrix, of_apply, ← hbj, Function.Embedding.inl_apply,
    Sum.elim_inl, id]
  rcases x with i | i
  · simpa using h i ⟨b, hb⟩
  · simp only [Sum.elim_inr]
    split_ifs with hib
    · subst hib
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)]
      exact ⟨dvd_rfl, dvd_rfl⟩
    · simp

omit [DecidableEq ι] in
/-- The translations by `N` have height zero on every degree. -/
theorem wallHeight_dualBasisPoint_inr
    (p : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) →₀ ℕ) (n : ι → ℤ) :
    wallHeight p (dualBasisPoint (Sum.elim d d) (Sum.elim 0 n)) = 0 := by
  rw [wallHeight, dotProduct, Fintype.sum_sum_type]
  simp only [dualBasisPoint, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [wallNormal, Function.extend_apply', Pi.zero_apply, mul_zero]
  rintro ⟨j, hj⟩
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 j.2
  exact Sum.inl_ne_inr (hb.trans hj)

end Cluster
