/-
The spherical rank-one algebra at `q ^ 2 = 1` on the localised nonsymmetric module.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.ClassicalStable
import Canon.Lemmas.Skein.QuantumTorusGroupAlgebra
import Canon.Lemmas.Skein.QuantumTorusRankTwo

/-!
# The spherical algebra at a classical parameter

At `q ^ 2 = 1` the quantum torus is commutative. If the difference of the slopes `(1, 1)` and
`(1, -1)` takes every element of a module over its symmetric part into the multiples of
`(X + X⁻¹) ^ 2 - 4`, then the spherical algebra, for all parameters, maps the image of that
module in the localised nonsymmetric module into itself.

## Main results

* `DAHA.RankOne.exists_smul_eq_of_mem_sphericalAlgebra`
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

/-- At `q ^ 2 = 1` the images of the quantum torus commute. -/
theorem toDifferenceAlgebra_ofTorus_commute (hq : q ^ 2 = 1) (a b : QuantumTorus R q detForm) :
    Commute (toDifferenceAlgebra q (ofTorus q a)) (toDifferenceAlgebra q (ofTorus q b)) := by
  have h : Commute a b := QuantumTorus.mul_comm_of_symm (fun u v => ?_) a b
  · exact (h.map (ofTorus q)).map _
  rw [detForm_apply, detForm_apply, ← mul_inv_eq_one, ← zpow_neg, ← zpow_add,
    show u.1 * v.2 - u.2 * v.1 + -(v.1 * u.2 - v.2 * u.1) = 2 * (u.1 * v.2 - u.2 * v.1) by ring,
    zpow_mul, show q ^ (2 : ℤ) = 1 from (zpow_natCast q 2).trans hq, one_zpow]

/-- The inverse of the denominator commutes with the quantum torus and anticommutes with `s`. -/
theorem overPolynomial_operatorDenominator_commute (hq : q ^ 2 = 1) (a : QuantumTorus R q detForm) :
    Commute (overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q))
        (toDifferenceAlgebra q (ofTorus q a)) ∧
      toDifferenceAlgebra q (s q) *
          overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) =
        -(overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) *
          toDifferenceAlgebra q (s q)) := by
  set u := overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)
  set d := toDifferenceAlgebra q (evalX q (operatorDenominator q))
  obtain ⟨hud, hdu⟩ :=
    toDifferenceAlgebra_evalX_mul_overPolynomial q _ (operatorDenominator_ne_zero q)
  have hd : d = toDifferenceAlgebra q (ofTorus q (torusX q (operatorDenominator q))) := by
    rw [← evalX_eq]
  have hda := toDifferenceAlgebra_ofTorus_commute hq (torusX q (operatorDenominator q)) a
  rw [← hd] at hda
  refine ⟨Commute.units_inv_left (u := ⟨d, u, hdu, hud⟩) hda, ?_⟩
  have hinv : (q⁻¹ : Rˣ) = q := inv_eq_of_mul_eq_one_right (by rw [← sq, hq])
  have hsd : toDifferenceAlgebra q (s q) * d = -(d * toDifferenceAlgebra q (s q)) := by
    have h := evalX_invert_mul q (Multiplicative.ofAdd 1) rfl (operatorDenominator q)
    have hneg : invert (operatorDenominator q) = -operatorDenominator q := by
      simp only [operatorDenominator, map_sub, map_smul, invert_T, neg_neg, hinv]
      abel
    rw [hneg, map_neg, neg_mul] at h
    rw [← map_mul, ← map_mul, ← map_neg]
    exact congrArg _ h.symm
  calc toDifferenceAlgebra q (s q) * u
      = u * d * (toDifferenceAlgebra q (s q) * u) := by rw [hud, one_mul]
    _ = u * (d * toDifferenceAlgebra q (s q)) * u := by simp only [mul_assoc]
    _ = -(u * toDifferenceAlgebra q (s q)) := by
      rw [← neg_neg (d * toDifferenceAlgebra q (s q)), ← hsd, mul_neg, neg_mul, mul_assoc u,
        mul_assoc, hdu, mul_one]

/-- The inverse of `X - X⁻¹` at a classical parameter. -/
theorem smul_overPolynomial_mul_sub (hq : q ^ 2 = 1) :
    ((-(q : R)) • overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)) *
        (toDifferenceAlgebra q (X q) - toDifferenceAlgebra q (Xinv q)) = 1 := by
  have hinv : (q⁻¹ : Rˣ) = q := inv_eq_of_mul_eq_one_right (by rw [← sq, hq])
  have hden : evalX q (operatorDenominator q) = (-(q : R)) • (X q - Xinv q) := by
    rw [operatorDenominator, map_sub, map_smul, map_smul, evalX_T, evalX_T, hinv, X, Xinv]
    module
  have h := (toDifferenceAlgebra_evalX_mul_overPolynomial q _ (operatorDenominator_ne_zero q)).1
  rw [hden, map_smul, map_sub, mul_smul_comm] at h
  rw [smul_mul_assoc]
  exact h

/-- At `q ^ 2 = 1` the involution anticommutes with the inverse of `X - X⁻¹`. -/
theorem s_mul_smul_overPolynomial (hq : q ^ 2 = 1) :
    toDifferenceAlgebra q (s q) *
        ((-(q : R)) • overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)) =
      -(((-(q : R)) • overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)) *
        toDifferenceAlgebra q (s q)) := by
  rw [mul_smul_comm, smul_mul_assoc,
    (overPolynomial_operatorDenominator_commute hq (QuantumTorus.e q detForm 0)).2]
  exact smul_neg _ _

/-- At a classical parameter `T₀ = t₁ Y⁻¹ s + c (1 - Y⁻¹ s)` with `c = (t̄₁ X + q t̄₂) / δ`. -/
theorem affineHeckeOperator_eq (hq : q ^ 2 = 1) (t₁ t₂ : Rˣ) :
    affineHeckeOperator q t₁ t₂ =
      (t₁ : R) • (toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1))) *
          toDifferenceAlgebra q (s q)) +
        (((t₁ : R) - ↑t₁⁻¹) • toDifferenceAlgebra q (X q) +
            ((q : R) * ((t₂ : R) - ↑t₂⁻¹)) • 1) *
          ((-(q : R)) • overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)) *
          (1 - toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1))) *
            toDifferenceAlgebra q (s q)) := by
  have hsY : toDifferenceAlgebra q (s q * Y q) =
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1))) *
        toDifferenceAlgebra q (s q) := by
    rw [Y, s_mul_ofTorus, map_mul, QuantumTorus.sigma_e, Prod.neg_mk, neg_zero]
  have hqq : (q : R) * q = 1 := by rw [← Units.val_mul, ← sq, hq, Units.val_one]
  have hnum : toDifferenceAlgebra q (evalX q (((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 +
      ((t₂ : R) - ↑t₂⁻¹) • T 0)) = (q : R) • (((t₁ : R) - ↑t₁⁻¹) • toDifferenceAlgebra q (X q) +
        ((q : R) * ((t₂ : R) - ↑t₂⁻¹)) • 1) := by
    rw [T_zero, map_add, map_smul, map_smul, map_one, evalX_T, map_add, map_smul, map_smul,
      map_one, smul_add, smul_smul, smul_smul, ← mul_assoc, hqq, one_mul]
    rfl
  rw [affineHeckeOperator, hsY]
  exact smul_sub_mul_eq hnum

omit [IsDomain R] in
/-- The difference of the slopes `(1, 1)` and `(1, -1)` at a classical parameter. -/
theorem threaded_sub_threaded (hq : q ^ 2 = 1) :
    ((QuantumTorus.threaded q detForm (1, 1) - QuantumTorus.threaded q detForm (1, -1) :
        QuantumTorus.symmetricSubalgebra q detForm) : QuantumTorus R q detForm) =
      (q : R) • ((QuantumTorus.e q detForm (0, 1) - QuantumTorus.e q detForm (0, -1)) *
        (QuantumTorus.e q detForm (1, 0) - QuantumTorus.e q detForm (-1, 0))) := by
  have hinv : (q⁻¹ : Rˣ) = q := inv_eq_of_mul_eq_one_right (by rw [← sq, hq])
  have hqq : (q : R) * q = 1 := by rw [← Units.val_mul, ← sq, hq, Units.val_one]
  simp only [AddSubgroupClass.coe_sub, QuantumTorus.coe_threaded, sub_mul, mul_sub,
    QuantumTorus.e_mul_e, detForm_apply, smul_sub, smul_smul]
  norm_num [hinv, hqq]
  abel

omit [IsDomain R] in
/-- The square of the meridian less `4` is `(X - X⁻¹) ^ 2`. -/
theorem sq_threaded_sub_four (q : Rˣ) :
    ((QuantumTorus.threaded q detForm (1, 0) ^ 2 - 4 :
        QuantumTorus.symmetricSubalgebra q detForm) : QuantumTorus R q detForm) =
      (QuantumTorus.e q detForm (1, 0) - QuantumTorus.e q detForm (-1, 0)) ^ 2 := by
  have h4 : ((4 : QuantumTorus.symmetricSubalgebra q detForm) : QuantumTorus R q detForm) = 4 :=
    map_ofNat (QuantumTorus.symmetricSubalgebra q detForm).val 4
  rw [show ((QuantumTorus.threaded q detForm (1, 0) ^ 2 - 4 :
        QuantumTorus.symmetricSubalgebra q detForm) : QuantumTorus R q detForm) =
      (QuantumTorus.threaded q detForm (1, 0) : QuantumTorus R q detForm) ^ 2 - 4 by
    rw [← h4]; rfl]
  simp only [QuantumTorus.coe_threaded, sq, sub_mul, mul_sub, add_mul, mul_add,
    QuantumTorus.e_mul_e, detForm_apply, Prod.neg_mk, neg_zero]
  norm_num [QuantumTorus.e_zero, Prod.mk_zero_zero]
  rw [show (4 : QuantumTorus R q detForm) = (4 : ℕ) • 1 by simp]
  abel

variable [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

omit [Algebra ℚ R] in
/-- In the localised nonsymmetric module symmetric elements pass to the module, and `s` fixes its
image. -/
theorem smul_localizationMap_toInducedModule (w : QuantumTorus.symmetricSubalgebra q detForm)
    (m : M) :
    toDifferenceAlgebra q (ofTorus q w) •
        (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m =
        (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) (ρ w m) ∧
      toDifferenceAlgebra q (s q) • (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m =
        (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m := by
  refine ⟨?_, ?_⟩
  all_goals
    refine (OreLocalization.smul_div_one).trans (congrArg (· /ₒ (1 : polynomialsInX q)) ?_)
    refine (Submodule.Quotient.eq _).2 ?_
    simp only [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · exact Submodule.subset_span (.inl ⟨1, w, m, by rw [one_mul]⟩)
  · exact Submodule.subset_span (.inr ⟨1, m, by rw [one_mul]⟩)

omit [Algebra ℚ R] in
/-- The generators of the classical commutative part commute. -/
theorem classicalGenerators_commute (hq : q ^ 2 = 1) (a b : DifferenceAlgebra R q)
    (ha : a ∈ insert ((-(q : R)) • overPolynomial q (operatorDenominator q)
      (operatorDenominator_ne_zero q)) (Set.range fun z => toDifferenceAlgebra q (ofTorus q z)))
    (hb : b ∈ insert ((-(q : R)) • overPolynomial q (operatorDenominator q)
      (operatorDenominator_ne_zero q)) (Set.range fun z => toDifferenceAlgebra q (ofTorus q z))) :
    a * b = b * a := by
  have hu' := fun z =>
    (overPolynomial_operatorDenominator_commute hq z).1.smul_left (-(q : R))
  rcases ha with rfl | ⟨z, rfl⟩ <;> rcases hb with rfl | ⟨z', rfl⟩
  · rfl
  · exact hu' z'
  · exact (hu' z).symm
  · exact toDifferenceAlgebra_ofTorus_commute hq z z'

omit [Algebra ℚ R] in
/-- `X + X⁻¹` and `Y + Y⁻¹` keep the image of the module. -/
theorem threaded_smul_mem_range (p : ℤ × ℤ) {v : LocalizedInducedModule ρ}
    (hv : v ∈ LinearMap.range ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ))) :
    (toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm p)) +
        toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (-p)))) • v ∈
      LinearMap.range ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ)) := by
  obtain ⟨m, rfl⟩ := hv
  have := (smul_localizationMap_toInducedModule ρ (QuantumTorus.threaded q detForm p) m).1
  rw [QuantumTorus.coe_threaded, map_add, map_add] at this
  exact ⟨_, this.symm⟩

omit [Algebra ℚ R] in
/-- The divisibility on the module, carried to its image. -/
theorem exists_sq_smul_eq (hq : q ^ 2 = 1)
    (hdiv : ∀ m, ∃ m', ρ (QuantumTorus.threaded q detForm (1, 0) ^ 2 - 4) m' =
      ρ (QuantumTorus.threaded q detForm (1, 1) - QuantumTorus.threaded q detForm (1, -1)) m)
    {v : LocalizedInducedModule ρ} (hv : v ∈ LinearMap.range ((localizationMap q (InducedModule ρ)
        ∘ₗ toInducedModule ρ))) :
    ∃ v' ∈ LinearMap.range ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ)),
      ((toDifferenceAlgebra q (X q) - toDifferenceAlgebra q (Xinv q)) ^ 2) • v' =
        ((toDifferenceAlgebra q (Y q) -
            toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1)))) *
          (toDifferenceAlgebra q (X q) - toDifferenceAlgebra q (Xinv q))) • v := by
  obtain ⟨m, rfl⟩ := hv
  obtain ⟨m', hm'⟩ := hdiv m
  refine ⟨_, ⟨(q : R) • m', rfl⟩, ?_⟩
  have hq' : ρ (QuantumTorus.threaded q detForm (1, 0) ^ 2 - 4) ((q : R) • m') =
      ρ ((q : R) • (QuantumTorus.threaded q detForm (1, 1) -
        QuantumTorus.threaded q detForm (1, -1))) m := by
    rw [map_smul, map_smul, LinearMap.smul_apply, hm']
  have h := congrArg ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ)) hq'
  rw [← (smul_localizationMap_toInducedModule ρ _ _).1,
      ← (smul_localizationMap_toInducedModule ρ _ _).1,
    SetLike.val_smul, threaded_sub_threaded hq, sq_threaded_sub_four, smul_smul, ← Units.val_mul,
    ← sq, hq, Units.val_one, one_smul] at h
  simp only [map_pow, map_mul, map_sub] at h
  exact h

/-- At `q ^ 2 = 1` the spherical algebra maps the image of the module into itself, if the slope
difference has values in the multiples of `(X + X⁻¹) ^ 2 - 4`. -/
theorem exists_smul_eq_of_mem_sphericalAlgebra (hq : q ^ 2 = 1)
    (hdiv : ∀ m, ∃ m', ρ (QuantumTorus.threaded q detForm (1, 0) ^ 2 - 4) m' =
      ρ (QuantumTorus.threaded q detForm (1, 1) - QuantumTorus.threaded q detForm (1, -1)) m)
    (t₁ t₂ : Rˣ) {a : DifferenceAlgebra R q} (ha : a ∈ sphericalAlgebra q t₁ t₂) (x : M) :
    ∃ y, a • (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) x =
        (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) y := by
  let : Invertible (2 : R) := (Invertible.map (algebraMap ℚ R) 2).copy 2 (map_ofNat _ 2).symm
  set u := overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) with hu
  have hG : ({toDifferenceAlgebra q (X q), toDifferenceAlgebra q (Xinv q),
      toDifferenceAlgebra q (Y q),
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1))), (-(q : R)) • u} :
      Set (DifferenceAlgebra R q)) ⊆
      insert ((-(q : R)) • u) (Set.range fun z => toDifferenceAlgebra q (ofTorus q z)) := by
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  have hpair : ∀ p p' : ℤ × ℤ, p + p' = 0 → detForm p p' = 0 →
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm p)) *
        toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm p')) = 1 :=
    fun p p' h0 h1 => by
      rw [← map_mul, ← map_mul, QuantumTorus.e_mul_e, h1, zpow_zero, Units.val_one, one_smul, h0,
        QuantumTorus.e_zero, map_one, map_one]
  have hs : ∀ p p' : ℤ × ℤ, -p = p' →
      toDifferenceAlgebra q (s q) * toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm p)) =
        toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm p')) *
          toDifferenceAlgebra q (s q) := fun p p' h => by
    rw [← map_mul, ← map_mul, s_mul_ofTorus, QuantumTorus.sigma_e, h]
  obtain ⟨b, hb, rfl⟩ := ha
  rw [deformedAlgebra_eq_adjoin, affineHeckeOperator_eq hq] at hb
  set I : Submodule R (LocalizedInducedModule ρ) :=
    LinearMap.range ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ))
  have hI : ∀ v ∈ I, toDifferenceAlgebra q (s q) • v = v := by
    rintro _ ⟨m, rfl⟩
    exact (smul_localizationMap_toInducedModule ρ 1 m).2
  have hx : ∀ v ∈ I, (toDifferenceAlgebra q (X q) + toDifferenceAlgebra q (Xinv q)) • v ∈ I :=
    fun v hv => threaded_smul_mem_range ρ (1, 0) hv
  have hy : ∀ v ∈ I, (toDifferenceAlgebra q (Y q) +
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1)))) • v ∈ I :=
    fun v hv => threaded_smul_mem_range ρ (0, 1) hv
  have hd := fun v (hv : v ∈ I) => exists_sq_smul_eq ρ hq hdiv hv
  have hh : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, div_mul_cancel₀ _ (two_ne_zero' ℚ), map_one]
  have hx₀ : (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) x ∈ I := ⟨x, rfl⟩
  have key := symmetrized_smul_mem
    (fun a ha b hb => classicalGenerators_commute hq a b (hG ha) (hG hb))
    (hpair (1, 0) (-1, 0) rfl rfl) (hpair (0, 1) (0, -1) rfl rfl) (smul_overPolynomial_mul_sub hq)
    (hs (1, 0) (-1, 0) rfl) (hs (-1, 0) (1, 0) rfl) (hs (0, 1) (0, -1) rfl) (hs (0, -1) (0, 1) rfl)
    (s_mul_smul_overPolynomial hq) I hI hx hy hd _ _ _ hb hh (v := (localizationMap q (InducedModule
        ρ) ∘ₗ toInducedModule ρ) x) hx₀
  obtain ⟨y, hy⟩ := key
  refine ⟨y, Eq.trans ?_ hy.symm⟩
  rw [symmetrizer, map_smul, map_add, map_one]

end DAHA.RankOne

end
