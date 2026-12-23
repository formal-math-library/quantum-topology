import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Expansion

/-!
# Theta functions span

The theta functions of a seed are independent, and a Laurent polynomial is a combination of them
when the degrees of the labels in its expansion are bounded.  Such a bound comes from the
expansion in a second seed and an additive weight there that is minus the degree on the exponents
of degrees.

## Main statements

* `GarsideBaxter.DonaldsonThomas.linearIndependent_thetaElement`: theta functions are independent.
* `GarsideBaxter.DonaldsonThomas.exists_thetaCombination_eq`: bounded expansions are finite.
-/

open Cluster Matrix Finset

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

/-- Only zero has the combination zero. -/
theorem eq_zero_of_thetaCombination_eq_zero (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {h : (J ⊕ J → ℤ) →₀ ℚ} (h0 : thetaCombination η ex h = 0) :
    h = 0 :=
  Finsupp.ext fun q => eq_zero_of_thetaCombination hη hfin (N := coefficientDegree ex q)
    (fun r _ => by simp [h0]) le_rfl

/-- **The theta functions are linearly independent.** -/
theorem linearIndependent_thetaElement (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    {F : Type*} [Field F] [Algebra ℚ F] {z : J ⊕ J → F}
    (hz : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, z s ^ r s) :
    LinearIndependent ℚ (thetaElement η ex z) := by
  rw [linearIndependent_iff]
  intro h h0
  rw [← monomialSum_thetaCombination hfin z] at h0
  exact eq_zero_of_thetaCombination_eq_zero hη hfin (linearIndependent_iff.1 hz _ h0)

/-- A Laurent polynomial whose expansion is zero is zero. -/
theorem eq_zero_of_expansionCoeff_eq_zero (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {P : (J ⊕ J → ℤ) →₀ ℚ}
    (h : ∀ q, expansionCoeff η ex P q = 0) : P = 0 := by
  ext r
  obtain ⟨g, hg, hr⟩ := exists_thetaCombination_agree hη hfin P (coefficientDegree ex r)
  have hg0 : g = 0 := Finsupp.ext fun q => by
    by_contra hq
    refine hq ((expansionCoeff_eq hη hfin fun p hp => ?_).symm.trans (h q))
    exact hr p (hp.trans (hg q (Finsupp.mem_support_iff.2 hq)))
  rw [← hr r le_rfl, hg0, map_zero]

/-- An expansion with labels of bounded degree is a finite combination. -/
theorem exists_thetaCombination_eq_of_le (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    {P : (J ⊕ J → ℤ) →₀ ℚ} {C : ℤ}
    (hC : ∀ q, expansionCoeff η ex P q ≠ 0 → coefficientDegree ex q ≤ C) :
    ∃ h, thetaCombination η ex h = P := by
  obtain ⟨h, hsupp, hh⟩ := exists_thetaCombination_agree hη hfin P C
  refine ⟨h, (sub_eq_zero.1 (eq_zero_of_expansionCoeff_eq_zero hη hfin fun q => ?_)).symm⟩
  have key := expansionCoeff_add hη hfin (P - thetaCombination η ex h) h q
  rw [sub_add_cancel] at key
  by_cases hq : coefficientDegree ex q ≤ C
  · rw [expansionCoeff_eq hη hfin fun r hr => hh r (hr.trans hq)] at key
    linarith
  · have h1 : h q = 0 := Finsupp.notMem_support_iff.1 fun hm => hq (hsupp q hm)
    have h2 : expansionCoeff η ex P q = 0 := by
      by_contra hne
      exact hq (hC q hne)
    linarith

/-- **A Laurent polynomial that has the same expansion in a seed with a suitable weight is a
combination of theta functions.** -/
theorem exists_thetaCombination_eq (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex)
    {η' : Matrix J J ℤ} (hη' : ∀ i ∈ ex, ∀ j, η' i j = -η' j i) (hfin' : HasFiniteThetas η' ex)
    (τ : (J ⊕ J → ℤ) → J ⊕ J → ℤ) (w : (J ⊕ J → ℤ) →+ ℤ)
    (hw : ∀ ν, w (wallExponent (prinMatrix η' ex) ν) ≤
      -coefficientDegree ex (wallExponent (prinMatrix η' ex) ν))
    (hle : ∀ q, coefficientDegree ex q ≤ w (τ q)) {P P' : (J ⊕ J → ℤ) →₀ ℚ}
    (hα : ∀ q, expansionCoeff η' ex P' (τ q) = expansionCoeff η ex P q) :
    ∃ h, thetaCombination η ex h = P := by
  obtain ⟨C, hC⟩ := (P'.support.image w).bddAbove
  refine exists_thetaCombination_eq_of_le hη hfin (C := C) fun q hq => ?_
  rw [← hα] at hq
  obtain ⟨r, hr, hqr⟩ := weight_le_of_expansionCoeff_ne_zero hη' hfin' w hw hq
  exact (hle q).trans (hqr.trans (hC (Finset.mem_coe.2 (Finset.mem_image_of_mem w hr))))

end

end GarsideBaxter.DonaldsonThomas
