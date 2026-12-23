/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Chambers
import Canon.Lemmas.Cluster.HomogeneousLaurent
import Canon.Lemmas.Cluster.Scattering.ThetaProduct
import Canon.Lemmas.Cluster.TropicalValue

/-!
# The chambers of a seed with principal coefficients

The exchange matrix with principal coefficients scales to the matrix of fixed data with principal
coefficients, and its columns have degree zero. The vector of a variable of a seed has no
coordinates at the coefficients, its other coordinates being the g-vector of the variable. So the
chamber of a seed is the set of the positive combinations of its g-vectors, with any coordinates
at the coefficients.

## Main definitions

* `Cluster.principalExchangeMatrix`: the exchange matrix.

## Main statements

* `Cluster.IsChamberVectors.isGVector`.
-/

noncomputable section

open Matrix Finset MvPolynomial

namespace Cluster

open ScatteringDiagram

variable {n : ℕ} {ex : Finset (Fin n)}

/-- The exchange matrix of the seed with principal coefficients of `ε`, the columns labelled by
the exchangeable labels of the first copy. -/
def principalExchangeMatrix (ex : Finset (Fin n)) (ε : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin n) (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) ℤ :=
  Matrix.of fun i j => Sum.elim (fun a => ε (Sum.elim id id (j : Fin n ⊕ Fin n)) a)
    (fun a => if a = Sum.elim id id (j : Fin n ⊕ Fin n) then 1 else 0) i

variable {ε : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℕ+}

/-- It scales to the matrix of fixed data with principal coefficients. -/
theorem scaledMatrix_principalExchangeMatrix (ex : Finset (Fin n)) (d : Fin n → ℕ+)
    (ε : Matrix (Fin n) (Fin n) ℤ) :
    scaledMatrix (Sum.elim d d) (principalExchangeMatrix ex ε) = principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d := by
  ext i j
  simp only [scaledMatrix, principalExchangeMatrix, principalCoefficientMatrix, of_apply,
    dualBasisPoint, multiplierLcm_sumElim_self]
  rcases i with i | i
  · simp
  · simp only [Sum.elim_inr, mul_ite, mul_one, mul_zero]

/-- Its scaling is a full-rank matrix of fixed data. -/
theorem isScaledFullRank_principalExchangeMatrix
    (hε : ∀ i j, i ∈ ex ∨ j ∈ ex → ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) :
    IsScaledFullRank (Sum.elim d d) (principalExchangeMatrix ex ε) := by
  have hD : ∀ i, ((d i : ℕ) : ℤ) * ((multiplierLcm d / d i : ℕ) : ℤ) = multiplierLcm d :=
    fun i => by exact_mod_cast Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)
  have hd : ∀ i j, i ∈ ex ∨ j ∈ ex → dualBasisPoint d (ε j) i = -dualBasisPoint d (ε i) j :=
    fun i j h => by
      refine mul_left_cancel₀ (mul_ne_zero (a := ((d i : ℕ) : ℤ)) (b := ((d j : ℕ) : ℤ))
        (by exact_mod_cast (d i).ne_zero) (by exact_mod_cast (d j).ne_zero)) ?_
      simp only [dualBasisPoint]
      linear_combination ((d j : ℕ) : ℤ) * ε j i * hD i + ((d i : ℕ) : ℤ) * ε i j * hD j +
        (multiplierLcm d : ℤ) * hε i j h
  refine ⟨?_, ?_, ?_⟩ <;> rw [scaledMatrix_principalExchangeMatrix]
  · exact principalCoefficientMatrix_skew fun i j => hd i j (.inl i.2)
  · refine hasMultipliers_principalCoefficientMatrix (hasMultipliers_of_dualBasisPoint fun i j =>
      ⟨⟨ε j i, rfl⟩, -ε i j, ?_⟩)
    rw [of_apply, hd i j (.inr j.2)]
    exact (mul_neg _ _).symm
  · exact principalCoefficientMatrix_mulVec_injective _ d

/-- The value of the matrix at a degree. -/
theorem principalExchangeMatrix_mulVec
    (ν : (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) →₀ ℕ) :
    principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν) =
      Sum.elim (fun a => ∑ j, degreeCoord ν j * ε j a) (degreeCoord ν) := by
  funext i
  simp only [principalExchangeMatrix, mulVec, dotProduct, of_apply, Function.comp_apply]
  rcases i with a | a
  · simp only [Sum.elim_inl, degreeCoord, Finset.sum_mul]
    rw [Finset.sum_comm (γ := Fin n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (Sum.elim id id (j : Fin n ⊕ Fin n)) (fun b _ hb => by simp [hb])
      (by simp), if_pos rfl, mul_comm]
  · simp only [Sum.elim_inr, degreeCoord]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : a = Sum.elim id id (j : Fin n ⊕ Fin n) <;> simp [h]

/-- The columns have degree zero. -/
theorem exponentWeight_add_mulVec (g : Fin n ⊕ Fin n → ℤ)
    (ν : (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) →₀ ℕ) :
    exponentWeight ε (g + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν)) = exponentWeight ε g := by
  rw [exponentWeight_add, add_eq_left]
  funext a
  simp [exponentWeight_apply, principalExchangeMatrix_mulVec]

variable {S : Fin n ⊕ Fin n → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)}
  {v : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℤ}

/-- The vector of a variable with least exponent `0` in the coefficients has no coordinates at the
coefficients and the g-vector of the variable at the others. -/
theorem IsChamberVectors.isGVector
    (hv : IsChamberVectors S (fun l => algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X l))
      (principalExchangeMatrix ex ε) v)
    (hε : ∀ i j, i ∈ ex ∨ j ∈ ex → ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (i : Fin n)
    (htrop : ∀ j, HasTropicalValue (Sum.inr j) (S (Sum.inl i)) 0) :
    v (Sum.inl i) ∘ Sum.inr = 0 ∧ IsGVector ε (S (Sum.inl i)) (v (Sum.inl i) ∘ Sum.inl) := by
  classical
  have hB := isScaledFullRank_principalExchangeMatrix hε
  obtain ⟨𝔇, h⟩ := hB.exists_isClusterDiagram
  set exP := (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n))
  obtain ⟨Q, -, hQ, hQpos⟩ : ∃ Q, Q ∈ Set.univ ∧ IsGenericOn 0 Q ∧ ∀ l ∈ exP, 0 < Q l := by
    obtain ⟨Q, hQ, hg⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left 1)
      ((isOpen_biInter_finset (s := exP) (f := fun l => {Q : Fin n ⊕ Fin n → ℝ | 0 < Q l})
        fun l _ => isOpen_lt continuous_const (continuous_apply l)).mem_nhds
          (Set.mem_iInter₂.2 fun l _ => by simp))
    exact ⟨Q, trivial, hg, fun l hl => Set.mem_iInter₂.1 hQ l hl⟩
  set w := v (Sum.inl i)
  have hsum' : ∑ l, (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → ℤ) l • v l = w := by
    simp [w, Pi.single_apply, Finset.sum_ite_eq']
  obtain ⟨hfin, hsum⟩ := hv.finsum_eq_prod hB (a := Pi.single (Sum.inl i) 1)
    (fun l _ => by rcases eq_or_ne l (Sum.inl i) with rfl | hl <;> simp [*]) h hQ hQpos
  rw [hsum', show ∏ l, S l ^ (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → ℤ) l = S (Sum.inl i) by
    simp [Pi.single_apply]] at hsum
  rw [hsum'] at hfin
  choose c hc using fun ν : exP →₀ ℕ => h.exists_nat_lineSum h.skew
    (isMultiplierExponent_dualBasisPoint (Sum.elim d d) w) ν Q (hQ.isArrivalPoint _)
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ν hν =>
    hfin.mem_toFinset.2 fun h0 => hν (by simp [h0])] at hsum
  simp only [hc, map_natCast] at hsum
  have h0 : (0 : exP →₀ ℕ) ∈ hfin.toFinset := hfin.mem_toFinset.2 (by
    rw [Function.mem_support, ScatteringDiagram.lineSum_eq_one_of_zero]
    exact one_ne_zero)
  have hval : ∀ ν : exP →₀ ℕ, ∀ j : Fin n,
      (w + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν)) (Sum.inr j) =
        w (Sum.inr j) + degreeCoord ν j := fun ν j => by
    rw [Pi.add_apply, principalExchangeMatrix_mulVec, Sum.elim_inr]
  have hD : ∀ (ν : exP →₀ ℕ) (j : Fin n), 0 ≤ degreeCoord ν j := fun ν j =>
    Finset.sum_nonneg fun l _ => by split_ifs <;> simp
  have hinr : w ∘ Sum.inr = 0 := funext fun j => by
    refine HasTropicalValue.unique ?_ (htrop j)
    rw [← hsum]
    refine hasTropicalValue_sum _
      (u := fun ν : exP →₀ ℕ => (w + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν)) (Sum.inr j))
      (fun ν hν => ?_) (fun ν _ => by simpa [hval] using hD ν j) h0 ?_
    · have hcν : c ν ≠ 0 := fun e => hfin.mem_toFinset.1 hν (by rw [hc, e, Nat.cast_zero])
      have := (hasTropicalValue_natCast (Sum.inr j) hcν).mul
        (hasTropicalValue_prod_zpow Finset.univ (w + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν))
          fun l _ => hasTropicalValue_X (Sum.inr j) l)
      simpa [Finset.sum_ite_eq'] using this
    · simp
  refine ⟨hinr, isGVector_sum_prod_zpow hfin.toFinset c
    (fun ν => w + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν)) (fun ν _ => ?_)
    (htrop i).ne_zero hsum.symm⟩
  rw [exponentWeight_add_mulVec]
  funext a
  rw [exponentWeight_apply, Finset.sum_eq_zero fun j _ => by
    rw [show w (Sum.inr j) = 0 from congrFun hinr j, zero_mul], sub_zero]
  rfl

end Cluster
