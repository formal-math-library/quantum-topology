import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPullback

/-!
# The characteristic variety is a cone

The annihilator of the graded module of a filtration is homogeneous.  So the covectors that belong
to the characteristic variety of a module are stable under multiplication by scalars.

## Main results

* `DifferentialFrame.IsCharacteristic.smul`
-/

open MvPolynomial

namespace DifferentialFrame

variable {R D M K : Type*} [CommRing R] [Ring D] [AddCommGroup M] [Module D M] [CommRing K]
  [IsDomain K] {n : ℕ} {Φ : DifferentialFrame R D n} {q : R →+* K} {η : Fin n → K}

/-- **The characteristic variety is a cone.** -/
theorem IsCharacteristic.smul (h : Φ.IsCharacteristic M q η) (c : K) :
    Φ.IsCharacteristic M q (c • η) := by
  obtain ⟨N, G, hG, hP⟩ := h
  refine ⟨N, G, hG, fun s hs => ?_⟩
  change eval₂ q (c • η) s = 0
  rw [← sum_homogeneousComponent s, ← coe_eval₂Hom, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h₁ : eval₂ q η (homogeneousComponent a s) = 0 :=
    hP (G.homogeneousComponent_mem_annihilator hs a)
  rw [coe_eval₂Hom, eval₂_eq'] at *
  rw [← mul_zero (c ^ a), ← h₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = a := (Finsupp.degree_eq_sum d).symm.trans
    ((homogeneousComponent_isHomogeneous a s).degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd']
  ring

end DifferentialFrame
