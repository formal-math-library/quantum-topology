import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Expansion
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ExchangeableBlock
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalTropical

/-!
# Least exponents of theta functions

A theta function has natural coefficients and leading coefficient one.  So at coordinates that
have least exponents of a variable it has one as well, at most that of its leading monomial.  In
the seed of a Donaldson–Thomas sequence of the exchangeable block the least exponents of the
exchangeable coefficients give a weight that is minus the degree on the exponents of degrees: it
bounds expansions from above.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_hasTropicalValue_thetaElement`: theta functions have
  least exponents.
* `GarsideBaxter.DonaldsonThomas.hasTropicalValue_thetaElement_X`: in the initial seed it is the
  label.
* `GarsideBaxter.DonaldsonThomas.exists_weight`: the weight of a Donaldson–Thomas sequence.
-/

open Cluster Matrix Finset

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

/-- The coefficients of theta functions are natural numbers. -/
theorem exists_nat_thetaCoeff (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (g : J ⊕ J → ℤ)
    (ν : exIndices ex →₀ ℕ) : ∃ c : ℕ, thetaCoeff η ex g ν = c := by
  obtain ⟨𝔇, h⟩ := exists_diagram_prinMatrix hη
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  rw [← lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η i.1 j) h hQ (fun i _ => hpos i)
    (fun _ _ => rfl) ν]
  exact h.exists_nat_lineSum h.skew (isMultiplierExponent_one g) ν Q (hQ.isArrivalPoint _)

section Value

variable {σ : Type*} [DecidableEq σ] {j : σ} [Algebra ℚ (FractionRing (MvPolynomial σ ℚ))]

/-- **A theta function has a least exponent**: at most that of each of its monomials, and that
of one of them. -/
theorem exists_hasTropicalValue_thetaElement (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {z : J ⊕ J → FractionRing (MvPolynomial σ ℚ)} {v : J ⊕ J → ℤ}
    (hz : ∀ s, HasTropicalValue j (z s) (v s)) (g : J ⊕ J → ℤ) :
    ∃ ν : exIndices ex →₀ ℕ,
      HasTropicalValue j (thetaElement η ex z g)
        (∑ s, (g + wallExponent (prinMatrix η ex) ν) s * v s) ∧
      ∑ s, (g + wallExponent (prinMatrix η ex) ν) s * v s ≤ ∑ s, g s * v s := by
  set u : (exIndices ex →₀ ℕ) → ℤ :=
    fun ν => ∑ s, (g + wallExponent (prinMatrix η ex) ν) s * v s with hu
  have h0 : thetaCoeff η ex g 0 ≠ 0 := by rw [thetaCoeff_zero hη]; exact one_ne_zero
  set S := (hfin g).toFinset
  have hS : (0 : exIndices ex →₀ ℕ) ∈ S := (hfin g).mem_toFinset.2 h0
  obtain ⟨ν, hν, hmin⟩ := S.exists_min_image u ⟨0, hS⟩
  refine ⟨ν, ?_, (hmin 0 hS).trans_eq (by simp [hu, wallExponent_zero])⟩
  rw [thetaElement, finsum_eq_sum_of_support_subset _ (s := S)]
  · refine hasTropicalValue_sum (u := u) S (fun μ hμ => ?_) hmin hν rfl
    obtain ⟨c, hc⟩ := exists_nat_thetaCoeff hη g μ
    have hc0 : c ≠ 0 := fun h => (hfin g).mem_toFinset.1 hμ (by rw [hc, h, Nat.cast_zero])
    rw [hc, map_natCast]
    simpa [hu] using (hasTropicalValue_natCast j hc0).mul
      (hasTropicalValue_prod_zpow Finset.univ (g + wallExponent (prinMatrix η ex) μ)
        fun s _ => hz s)
  · intro μ hμ
    rw [Set.Finite.coe_toFinset]
    exact fun h => hμ (by simp only [h, map_zero, zero_mul])

/-- The least exponent of a theta function is at most that of its leading monomial. -/
theorem le_of_hasTropicalValue_thetaElement (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {z : J ⊕ J → FractionRing (MvPolynomial σ ℚ)} {v : J ⊕ J → ℤ}
    (hz : ∀ s, HasTropicalValue j (z s) (v s)) {g : J ⊕ J → ℤ} {u : ℤ}
    (hu : HasTropicalValue j (thetaElement η ex z g) u) : u ≤ ∑ s, g s * v s := by
  obtain ⟨ν, h, hle⟩ := exists_hasTropicalValue_thetaElement hη hfin hz g
  exact (hu.unique h).trans_le hle

end Value

/-- **In the initial seed the least exponent of a coefficient in a theta function is its
label.** -/
theorem hasTropicalValue_thetaElement_X (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    [Algebra ℚ (FractionRing (MvPolynomial (J ⊕ J) ℚ))] (g : J ⊕ J → ℤ) (j : J) :
    HasTropicalValue (Sum.inr j)
      (thetaElement η ex (fun s => algebraMap (MvPolynomial (J ⊕ J) ℚ)
        (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (MvPolynomial.X s)) g) (g (.inr j)) := by
  obtain ⟨ν, h, hle⟩ := exists_hasTropicalValue_thetaElement hη hfin
    (fun s => hasTropicalValue_X (Sum.inr j) s) g
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.add_apply] at h hle
  have hν : 0 ≤ wallExponent (prinMatrix η ex) ν (.inr j) := by
    simp only [wallExponent_prinMatrix, Sum.elim_inr]
    by_cases hj : j ∈ ex
    · exact (Int.natCast_nonneg _).trans_eq (degreeCoord_eq ν ⟨j, hj⟩).symm
    · rw [degreeCoord_of_notMem ν hj]
  rwa [show g (.inr j) + wallExponent (prinMatrix η ex) ν (.inr j) = g (.inr j) by omega] at h

/-- A weight on the exponents of degrees, through those of the Poisson coordinates. -/
theorem sum_wallExponent_mul (η : Matrix J J ℤ) (ν : exIndices ex →₀ ℕ)
    (v : J ⊕ J → ℤ) :
    ∑ s, wallExponent (prinMatrix η ex) ν s * v s =
      ∑ i, degreeCoord ν i * ∑ s, Sum.elim (η i) (Pi.single i 1 : J → ℤ) s * v s := by
  simp only [wallExponent_prinMatrix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => by simp [Pi.single_apply])
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- **The weight of a Donaldson–Thomas sequence.** The least exponents of the exchangeable
coefficients at the last seed of a Donaldson–Thomas sequence of the exchangeable block sum to minus
the degree on the exponents of degrees there. -/
theorem exists_weight (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) {ks : List ex} {π : Equiv.Perm ex}
    (hdt : IsClusterDTSequence (η.submatrix (Subtype.val : ex → J) Subtype.val) ks π) :
    ∃ v : ex → J ⊕ J → ℤ,
      (∀ (j : ex) s, HasTropicalValue (Sum.inr j.1) (principalARun η (ks.map Subtype.val) (fun l =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ))
          (MvPolynomial.X l)) s) (v j s)) ∧
      ∀ ν : exIndices ex →₀ ℕ, ∑ j, ∑ s,
          wallExponent (prinMatrix ((ks.map Subtype.val).foldl (matrixMutation id) η) ex) ν s *
            v j s =
        -coefficientDegree ex
          (wallExponent (prinMatrix ((ks.map Subtype.val).foldl (matrixMutation id) η) ex) ν) := by
  choose v hv using fun (j : ex) s =>
    exists_hasTropicalValue_principalARun_X η (ks.map Subtype.val) (Sum.inr j.1) s
  refine ⟨v, hv, fun ν => ?_⟩
  set η' := (ks.map Subtype.val).foldl (matrixMutation id) η
  have hone : ∀ i : ex, ∑ j, ∑ s, Sum.elim (η' i.1) (Pi.single i.1 1 : J → ℤ) s * v j s = -1 := by
    intro i
    have htrop : ∀ j : ex, ∑ s, Sum.elim (η' i.1) (Pi.single i.1 1 : J → ℤ) s * v j s =
        tropicalXRun (η.submatrix (Subtype.val : ex → J) Subtype.val) ks (Pi.single j 1) i := by
      intro j
      have hsingle : (Pi.single j.1 1 : J → ℤ) ∘ (Subtype.val : ex → J) = Pi.single j 1 := by
        funext l
        simp [Pi.single_apply, Subtype.val_injective.eq_iff]
      rw [← hsingle, ← tropicalXRun_comp Subtype.val_injective η ks]
      refine HasTropicalValue.unique ?_ (hasTropicalValue_xLift_principalARun hη ks j.1 i.1)
      rw [xLift_eq_prod_zpow]
      exact hasTropicalValue_prod_zpow Finset.univ _ fun s _ => hv j s
    obtain ⟨l, rfl⟩ := π.surjective i
    simp [htrop, hdt.2, Pi.single_apply]
  rw [coefficientDegree_wallExponent]
  simp only [sum_wallExponent_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [mul_comm (degreeCoord ν _)]
  rw [sum_mul_degreeCoord]
  simp only [hone, neg_one_mul, Finset.sum_neg_distrib]

end

end GarsideBaxter.DonaldsonThomas
