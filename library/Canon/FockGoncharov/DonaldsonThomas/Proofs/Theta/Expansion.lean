import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Expansions in theta functions

With finite theta functions, the one of `q` is the monomial of `q` and monomials of larger degree
in the coefficient variables.  So to each degree a Laurent polynomial agrees with one combination
of theta functions, whose coefficients are the expansion of the polynomial.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.thetaPoly`: a theta function as a Laurent polynomial.
* `GarsideBaxter.DonaldsonThomas.expansionCoeff`: the coefficients of the expansion.

## Main statements

* `GarsideBaxter.DonaldsonThomas.expansionCoeff_eq`: they do not depend on the combination.
* `GarsideBaxter.DonaldsonThomas.weight_le_of_expansionCoeff_ne_zero`: where they live.
-/

open Cluster Matrix Finset

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J}

/-- The total degree in the coefficient variables of the exchangeable indices. -/
def coefficientDegree (ex : Finset J) : (J ⊕ J → ℤ) →+ ℤ where
  toFun r := ∑ i ∈ ex, r (.inr i)
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

/-- The degree in the coefficient variables of the exchangeable indices other than `k`. -/
def offCoefficientDegree (ex : Finset J) (k : J) : (J ⊕ J → ℤ) →+ ℤ where
  toFun r := ∑ i ∈ ex.erase k, r (.inr i)
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

/-- The degree of the exponent of a degree. -/
theorem coefficientDegree_wallExponent (η : Matrix J J ℤ) (ν : exIndices ex →₀ ℕ) :
    coefficientDegree ex (wallExponent (prinMatrix η ex) ν) = ∑ i, (ν (exIndex i) : ℤ) := by
  simp only [coefficientDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, wallExponent_prinMatrix,
    Sum.elim_inr]
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => degreeCoord_eq ν i

/-- A degree other than zero has positive degree. -/
theorem coefficientDegree_wallExponent_pos (η : Matrix J J ℤ) {ν : exIndices ex →₀ ℕ}
    (hν : ν ≠ 0) : 0 < coefficientDegree ex (wallExponent (prinMatrix η ex) ν) := by
  rw [coefficientDegree_wallExponent]
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hν
  obtain ⟨i, rfl⟩ := exists_exIndex_eq j
  refine Finset.sum_pos' (fun _ _ => Int.natCast_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
  exact Int.natCast_pos.2 (Nat.pos_of_ne_zero hj)

/-- A degree has non-negative degree off `k`. -/
theorem offCoefficientDegree_wallExponent_nonneg (η : Matrix J J ℤ) (k : J)
    (ν : exIndices ex →₀ ℕ) :
    0 ≤ offCoefficientDegree ex k (wallExponent (prinMatrix η ex) ν) := by
  simp only [offCoefficientDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, wallExponent_prinMatrix,
    Sum.elim_inr]
  exact Finset.sum_nonneg fun i hi =>
    (Int.natCast_nonneg _).trans_eq (degreeCoord_eq ν ⟨i, Finset.mem_of_mem_erase hi⟩).symm

/-- The Laurent polynomial with given coefficients, at given values of the variables. -/
def monomialSum {F : Type*} [Field F] [Algebra ℚ F] (z : J ⊕ J → F) :
    ((J ⊕ J → ℤ) →₀ ℚ) →ₗ[ℚ] F :=
  Finsupp.linearCombination ℚ fun r => ∏ s, z s ^ r s

/-- The theta function of `g` as a Laurent polynomial. -/
def thetaPoly (η : Matrix J J ℤ) (ex : Finset J) (g : J ⊕ J → ℤ) : (J ⊕ J → ℤ) →₀ ℚ :=
  ∑ᶠ ν : exIndices ex →₀ ℕ,
    Finsupp.single (g + wallExponent (prinMatrix η ex) ν) (thetaCoeff η ex g ν)

/-- A combination of theta functions as a Laurent polynomial. -/
def thetaCombination (η : Matrix J J ℤ) (ex : Finset J) :
    ((J ⊕ J → ℤ) →₀ ℚ) →ₗ[ℚ] (J ⊕ J → ℤ) →₀ ℚ :=
  Finsupp.linearCombination ℚ (thetaPoly η ex)

variable {η : Matrix J J ℤ}

/-- The support of the terms of a finite theta function. -/
theorem finite_support_thetaTerm (hfin : HasFiniteThetas η ex) (g : J ⊕ J → ℤ) :
    (Function.support fun ν : exIndices ex →₀ ℕ =>
      Finsupp.single (g + wallExponent (prinMatrix η ex) ν) (thetaCoeff η ex g ν)).Finite :=
  (hfin g).subset fun ν hν h0 => hν (by simp [h0])

/-- The coefficient of a theta function at the exponent of a degree. -/
theorem thetaPoly_apply_add (hfin : HasFiniteThetas η ex) (g : J ⊕ J → ℤ)
    (ν : exIndices ex →₀ ℕ) :
    thetaPoly η ex g (g + wallExponent (prinMatrix η ex) ν) = thetaCoeff η ex g ν := by
  rw [thetaPoly, finsum_eq_sum _ (finite_support_thetaTerm hfin g), Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro μ _ hμ
    rw [Finsupp.single_eq_of_ne]
    exact fun h => hμ (wallExponent_principal_injective _ _ (add_left_cancel h.symm))
  · intro h
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
    simp [h]

/-- The exponents of a theta function. -/
theorem exists_eq_add_of_thetaPoly_ne_zero (hfin : HasFiniteThetas η ex) {g r : J ⊕ J → ℤ}
    (hr : thetaPoly η ex g r ≠ 0) :
    ∃ ν, thetaCoeff η ex g ν ≠ 0 ∧ r = g + wallExponent (prinMatrix η ex) ν := by
  rw [thetaPoly, finsum_eq_sum _ (finite_support_thetaTerm hfin g), Finsupp.finsetSum_apply] at hr
  obtain ⟨ν, -, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  by_cases h : r = g + wallExponent (prinMatrix η ex) ν
  · exact ⟨ν, fun h0 => hν (by simp [h0]), h⟩
  · exact absurd (Finsupp.single_eq_of_ne h) hν

/-- The leading coefficient of a theta function is one. -/
theorem thetaPoly_self (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    (g : J ⊕ J → ℤ) : thetaPoly η ex g g = 1 := by
  have h := thetaPoly_apply_add hfin g 0
  rw [wallExponent_zero, add_zero] at h
  rw [h, thetaCoeff_zero hη]

/-- The value of a theta function as a Laurent polynomial. -/
theorem monomialSum_thetaPoly (hfin : HasFiniteThetas η ex) {F : Type*} [Field F] [Algebra ℚ F]
    (z : J ⊕ J → F) (g : J ⊕ J → ℤ) :
    monomialSum z (thetaPoly η ex g) = thetaElement η ex z g := by
  rw [thetaPoly, thetaElement, finsum_eq_sum _ (finite_support_thetaTerm hfin g), map_sum,
    finsum_eq_sum_of_support_subset _ (s := (finite_support_thetaTerm hfin g).toFinset)]
  · exact Finset.sum_congr rfl fun ν _ => by
      rw [monomialSum, Finsupp.linearCombination_single, Algebra.smul_def]
  · intro ν hν
    rw [Set.Finite.coe_toFinset, Function.mem_support, Ne, Finsupp.single_eq_zero]
    exact fun h0 => hν (by simp [h0])

/-- The value of a combination of theta functions. -/
theorem monomialSum_thetaCombination (hfin : HasFiniteThetas η ex) {F : Type*} [Field F]
    [Algebra ℚ F] (z : J ⊕ J → F) (h : (J ⊕ J → ℤ) →₀ ℚ) :
    monomialSum z (thetaCombination η ex h) =
      Finsupp.linearCombination ℚ (thetaElement η ex z) h := by
  rw [thetaCombination, Finsupp.linearCombination_apply, map_finsuppSum,
    Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun q _ => by rw [map_smul, monomialSum_thetaPoly hfin z]

/-- A combination at one exponent. -/
theorem thetaCombination_apply (η : Matrix J J ℤ) (h : (J ⊕ J → ℤ) →₀ ℚ) (r : J ⊕ J → ℤ) :
    thetaCombination η ex h r = ∑ q ∈ h.support, h q * thetaPoly η ex q r := by
  rw [thetaCombination, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  rfl

/-- At an exponent over none of the others a combination has the coefficient of that label. -/
theorem thetaCombination_apply_eq (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    (h : (J ⊕ J → ℤ) →₀ ℚ) {r : J ⊕ J → ℤ}
    (hmin : ∀ q ∈ h.support, ∀ ν, thetaCoeff η ex q ν ≠ 0 →
      r = q + wallExponent (prinMatrix η ex) ν → ν = 0) :
    thetaCombination η ex h r = h r := by
  rw [thetaCombination_apply, Finset.sum_eq_single r]
  · rw [thetaPoly_self hη hfin, mul_one]
  · intro q hq hqr
    by_contra hne
    obtain ⟨ν, hν, hr⟩ := exists_eq_add_of_thetaPoly_ne_zero hfin (right_ne_zero_of_mul hne)
    have := hmin q hq ν hν hr
    subst this
    rw [wallExponent_zero, add_zero] at hr
    exact hqr hr.symm
  · intro hr
    rw [Finsupp.notMem_support_iff.1 hr, zero_mul]

/-- The exponents of degrees other than zero raise the degree of a label. -/
theorem coefficientDegree_lt_of_thetaPoly (η : Matrix J J ℤ) (q : J ⊕ J → ℤ)
    {ν : exIndices ex →₀ ℕ} (hν : ν ≠ 0) :
    coefficientDegree ex q < coefficientDegree ex (q + wallExponent (prinMatrix η ex) ν) := by
  rw [map_add]
  linarith [coefficientDegree_wallExponent_pos η hν]

/-- A combination that vanishes to a degree has no label of this degree or less. -/
theorem eq_zero_of_thetaCombination (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    {h : (J ⊕ J → ℤ) →₀ ℚ} {N : ℤ}
    (h0 : ∀ r, coefficientDegree ex r ≤ N → thetaCombination η ex h r = 0) {q : J ⊕ J → ℤ}
    (hq : coefficientDegree ex q ≤ N) : h q = 0 := by
  by_contra hne
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image
    (h.support.filter fun r => (coefficientDegree ex) r ≤ N) (coefficientDegree ex)
    ⟨q, by simp [hne, hq]⟩
  rw [Finset.mem_filter, Finsupp.mem_support_iff] at hr
  refine hr.1 (((thetaCombination_apply_eq hη hfin h fun p hp ν _ hpr => ?_).symm.trans
    (h0 r hr.2)))
  by_contra hν
  have hlt := coefficientDegree_lt_of_thetaPoly η p hν
  rw [← hpr] at hlt
  have := hmin p (Finset.mem_filter.2 ⟨hp, hlt.le.trans hr.2⟩)
  linarith

/-- A combination agrees with a given Laurent polynomial to a degree. -/
theorem exists_thetaCombination_agree (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    (P : (J ⊕ J → ℤ) →₀ ℚ) (N : ℤ) :
    ∃ h : (J ⊕ J → ℤ) →₀ ℚ, (∀ q ∈ h.support, coefficientDegree ex q ≤ N) ∧
      ∀ r, coefficientDegree ex r ≤ N → thetaCombination η ex h r = P r := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ r ∈ P.support, b < coefficientDegree ex r := by
    obtain ⟨b, hb⟩ := (P.support.image (coefficientDegree ex)).bddBelow
    exact ⟨b - 1, fun r hr => by
      have := hb (Finset.mem_coe.2 (Finset.mem_image_of_mem (coefficientDegree ex) hr))
      linarith⟩
  suffices key : ∀ n : ℕ, ∃ h : (J ⊕ J → ℤ) →₀ ℚ,
      (∀ q ∈ h.support, coefficientDegree ex q ≤ b + n) ∧
      ∀ r, coefficientDegree ex r ≤ b + n → thetaCombination η ex h r = P r by
    rcases le_total N b with hN | hN
    · refine ⟨0, by simp, fun r hr => ?_⟩
      rw [map_zero, Finsupp.zero_apply, eq_comm, ← Finsupp.notMem_support_iff]
      exact fun h => by linarith [hb r h]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hN)
      obtain ⟨h, h1, h2⟩ := key n
      rw [show b + (n : ℤ) = N by omega] at h1 h2
      exact ⟨h, h1, h2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨0, by simp, fun r hr => ?_⟩
    rw [map_zero, Finsupp.zero_apply, eq_comm, ← Finsupp.notMem_support_iff]
    exact fun h => by have := hb r h; simp at hr; linarith
  | succ n ih =>
    obtain ⟨h, h1, h2⟩ := ih
    classical
    set c := (P - thetaCombination η ex h).filter fun r => coefficientDegree ex r = b + (n + 1 : ℕ)
      with hc
    have hcd : ∀ q ∈ c.support, coefficientDegree ex q = b + (n + 1 : ℕ) := fun q hq => by
      rw [hc, Finsupp.support_filter, Finset.mem_filter] at hq
      exact hq.2
    refine ⟨h + c, fun q hq => ?_, fun r hr => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq
      · exact (h1 q hq).trans (by push_cast; linarith)
      · exact (hcd q hq).le
    · rw [map_add, Finsupp.add_apply, thetaCombination_apply_eq hη hfin c fun q hq ν _ hqr => ?_,
        hc, Finsupp.filter_apply]
      · split_ifs with hrd
        · rw [Finsupp.sub_apply]; ring
        · rw [add_zero]
          exact h2 r (by push_cast at hr hrd ⊢; omega)
      · by_contra hν
        have := coefficientDegree_lt_of_thetaPoly η q hν
        rw [← hqr, hcd q hq] at this
        linarith

open Classical in
/-- The coefficient of `q` in the expansion of a Laurent polynomial in theta functions. -/
def expansionCoeff (η : Matrix J J ℤ) (ex : Finset J) (P : (J ⊕ J → ℤ) →₀ ℚ) (q : J ⊕ J → ℤ) :
    ℚ :=
  if h : ∃ h : (J ⊕ J → ℤ) →₀ ℚ, (∀ p ∈ h.support,
        coefficientDegree ex p ≤ coefficientDegree ex q) ∧
      ∀ r, coefficientDegree ex r ≤ coefficientDegree ex q → thetaCombination η ex h r = P r
  then h.choose q else 0

/-- Every combination that agrees to the degree of `q` gives the coefficient at `q`. -/
theorem expansionCoeff_eq (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {P h : (J ⊕ J → ℤ) →₀ ℚ} {q : J ⊕ J → ℤ}
    (hh : ∀ r, coefficientDegree ex r ≤ coefficientDegree ex q → thetaCombination η ex h r = P r) :
    expansionCoeff η ex P q = h q := by
  have hex := exists_thetaCombination_agree hη hfin P (coefficientDegree ex q)
  rw [expansionCoeff, dif_pos hex, ← sub_eq_zero, ← Finsupp.sub_apply]
  exact eq_zero_of_thetaCombination hη hfin (fun r hr => by
    rw [map_sub, Finsupp.sub_apply, hex.choose_spec.2 r hr, hh r hr, sub_self]) le_rfl

/-- The expansion of a polynomial plus a combination. -/
theorem expansionCoeff_add (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    (P c : (J ⊕ J → ℤ) →₀ ℚ) (q : J ⊕ J → ℤ) :
    expansionCoeff η ex (P + thetaCombination η ex c) q = expansionCoeff η ex P q + c q := by
  obtain ⟨h, -, hh⟩ := exists_thetaCombination_agree hη hfin P (coefficientDegree ex q)
  rw [expansionCoeff_eq hη hfin hh, ← Finsupp.add_apply]
  exact expansionCoeff_eq hη hfin fun r hr => by
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hh r hr]

/-- The expansion of a polynomial without exponents in the layers up to `D` has none there. -/
theorem expansionCoeff_eq_zero_of_layer (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    (k : J) {P : (J ⊕ J → ℤ) →₀ ℚ} {D : ℤ}
    (hP : ∀ r, offCoefficientDegree ex k r ≤ D → P r = 0) {q : J ⊕ J → ℤ}
    (hq : offCoefficientDegree ex k q ≤ D) : expansionCoeff η ex P q = 0 := by
  obtain ⟨h, hsupp, hh⟩ := exists_thetaCombination_agree hη hfin P (coefficientDegree ex q)
  rw [expansionCoeff_eq hη hfin hh]
  by_contra hne
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image
    (h.support.filter fun r => offCoefficientDegree ex k r ≤ D)
    (coefficientDegree ex) ⟨q, by simp [hne, hq]⟩
  rw [Finset.mem_filter, Finsupp.mem_support_iff] at hr
  refine hr.1 ((thetaCombination_apply_eq hη hfin h fun p hp ν _ hpr => ?_).symm.trans
    ((hh r (hsupp r (Finsupp.mem_support_iff.2 hr.1))).trans (hP r hr.2)))
  by_contra hν
  have hlt := coefficientDegree_lt_of_thetaPoly η p hν
  have hoff := offCoefficientDegree_wallExponent_nonneg η k ν
  have hle : offCoefficientDegree ex k p ≤ D := by
    have hr2 := hr.2
    rw [hpr, map_add] at hr2
    linarith
  rw [← hpr] at hlt
  linarith [hmin p (Finset.mem_filter.2 ⟨hp, hle⟩)]

/-- An additive weight that is at most minus the degree on the exponents of degrees is bounded
on the expansion by its values on the polynomial. -/
theorem weight_le_of_expansionCoeff_ne_zero (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) (w : (J ⊕ J → ℤ) →+ ℤ)
    (hw : ∀ ν, w (wallExponent (prinMatrix η ex) ν) ≤
      -coefficientDegree ex (wallExponent (prinMatrix η ex) ν))
    {P : (J ⊕ J → ℤ) →₀ ℚ} {q : J ⊕ J → ℤ} (hq : expansionCoeff η ex P q ≠ 0) :
    ∃ r ∈ P.support, w q ≤ w r := by
  obtain ⟨h, hsupp, hh⟩ := exists_thetaCombination_agree hη hfin P (coefficientDegree ex q)
  rw [expansionCoeff_eq hη hfin hh, ← Finsupp.mem_support_iff] at hq
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image h.support w ⟨q, hq⟩
  refine ⟨r, Finsupp.mem_support_iff.2 ?_, hmax q hq⟩
  rw [← hh r (hsupp r hr), thetaCombination_apply_eq hη hfin h fun p hp ν _ hpr => ?_]
  · exact Finsupp.mem_support_iff.1 hr
  · by_contra hν
    have h1 := hw ν
    have h2 := coefficientDegree_wallExponent_pos η hν
    have h3 := hmax p hp
    rw [hpr, map_add] at h3
    linarith

end

end GarsideBaxter.DonaldsonThomas
