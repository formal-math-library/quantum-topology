/-
The Askey–Wilson operator on the symmetric part of a module that the deformed algebra preserves.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.FreeExtension
import Canon.Lemmas.DAHA.RankOne.SpecialisedAction

/-!
# The Askey–Wilson operator on a preserved module

Let the deformed algebra at `(t₁, t₂)` preserve a module with symmetric part `M` and injective
localisation. The Askey–Wilson operator then acts on `M` as `t₁` times the longitude, less
`c₁ = t₁ - t₁⁻¹`, plus twice an element `u` which `(q² + q⁻² + 2) - μ²`, for the meridian `μ`,
carries into the multiples of `c₁` and `c₂ = t₂ - t₂⁻¹`. No freeness is assumed.

## Main results

* `DAHA.RankOne.exists_askeyWilson_smul_eq`
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The Askey–Wilson operator is `T₁ T₀ + (T₀ - (t₁ - t₁⁻¹)) T₁`, where `T₁ = s`. -/
theorem askeyWilson_eq (t₁ t₂ : Rˣ) :
    askeyWilson q t₁ t₂ = toDifferenceAlgebra q (s q) * affineHeckeOperator q t₁ t₂ +
      (affineHeckeOperator q t₁ t₂ - algebraMap R (DifferenceAlgebra R q) (t₁ - ↑t₁⁻¹)) *
        toDifferenceAlgebra q (s q) :=
  rfl

variable {N : Type*} [AddCommGroup N] [Module R N] [Module (CrossedProduct R q) N]
  [IsScalarTower R (CrossedProduct R q) N] {t₁ t₂ : Rˣ}

/-- A preserved vector and its image under `T₀`, with the denominator cleared. -/
theorem evalX_smul_sub_eq (hinj : Function.Injective (localizationMap q N)) {m z : N}
    (hz : affineHeckeOperator q t₁ t₂ • localizationMap q N m = localizationMap q N z) :
    evalX q (operatorDenominator q) • (z - (t₁ : R) • (s q * Y q) • m) =
      -(evalX q (operatorNumerator q (t₁ - ↑t₁⁻¹) (t₂ - ↑t₂⁻¹)) • (m - (s q * Y q) • m)) := by
  set τ : R := (t₁ : R) - ↑t₁⁻¹
  set κ : R := (t₂ : R) - ↑t₂⁻¹
  set n := toDifferenceAlgebra q (evalX q (operatorNumerator q τ κ))
  set d := toDifferenceAlgebra q (evalX q (operatorDenominator q))
  set u := overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)
  set g := toDifferenceAlgebra q (s q * Y q)
  have hdu : d * u = 1 :=
    (toDifferenceAlgebra_evalX_mul_overPolynomial q _ (operatorDenominator_ne_zero q)).2
  have hT : affineHeckeOperator q t₁ t₂ = (t₁ : R) • g - n * u * (1 - g) := rfl
  have hdn : d * n = n * d := by rw [← map_mul, ← map_mul, ← map_mul, mul_comm, map_mul]
  have h1 : d * affineHeckeOperator q t₁ t₂ = d * ((t₁ : R) • g) - n * (1 - g) := by
    rw [hT, mul_sub, mul_assoc n u, ← mul_assoc d n, hdn, mul_assoc n d, ← mul_assoc d u, hdu,
      one_mul]
  have h2 : d • (localizationMap q N z - (t₁ : R) • g • localizationMap q N m) =
      -(n • (localizationMap q N m - g • localizationMap q N m)) := by
    rw [← hz, ← smul_assoc (t₁ : R) g]
    erw [← sub_smul (affineHeckeOperator q t₁ t₂) ((t₁ : R) • g) (localizationMap q N m)]
    rw [smul_smul, mul_sub, h1, sub_sub_cancel_left, neg_smul, mul_smul, sub_smul, one_smul]
  refine hinj ?_
  simp only [d, n, g, toDifferenceAlgebra_smul_localizationMap, ← map_smul, ← map_sub,
    ← map_neg] at h2
  exact h2

variable {q} [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M} {η : M →ₗ[R] N}
  (hη : IsNonsymmetricModule ρ η)
omit [IsDomain R] in
/-- Twice the projection is the sum of a vector and its image under the involution. -/
theorem two_smul_eta_projection {π : N →ₗ[R] M} (hπ : ∀ y, η (π y) = symmetrizer q • y) (y : N) :
    (2 : R) • η (π y) = y + s q • y := by
  rw [hπ, symmetrizer, ← smul_assoc, smul_smul,
    show (2 : R) * algebraMap ℚ R (1 / 2) = 1 by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
    one_smul, add_smul, one_smul]

include hη

/-- The involution fixes the symmetric part. -/
theorem s_smul_eta (x : M) : s q • η x = η x := by
  have h := (hη.2.1 _).1 ⟨x, rfl⟩
  have hs : s q * symmetrizer q = (symmetrizer q : CrossedProduct R q) := by
    rw [symmetrizer, mul_smul_comm, mul_add, mul_one, s_mul_s, add_comm]
  conv_lhs => rw [← h, smul_smul, hs]
  exact h

/-- The longitude on the symmetric part. -/
theorem eta_threaded_longitude (x : M) :
    η (ρ (QuantumTorus.threaded q detForm (0, 1)) x) =
      (s q * Y q) • η x + s q • (s q * Y q) • η x := by
  have h1 : (s q * Y q) • η x = ofTorus q (QuantumTorus.e q detForm (-(0, 1))) • η x := by
    rw [Y, s_mul_ofTorus, mul_smul, s_smul_eta hη, QuantumTorus.sigma_e]
  rw [hη.2.2, QuantumTorus.coe_threaded, map_add, add_smul, add_comm (ofTorus q _ • η x), h1]
  congr 1
  rw [← h1, smul_smul, ← mul_assoc, s_mul_s, one_mul]
  rfl

omit [IsDomain R] in
/-- The square of the meridian on the symmetric part. -/
theorem eta_meridian_sq (x : M) :
    η (((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2 + 2) • x -
        ρ (QuantumTorus.threaded q detForm (1, 0))
          (ρ (QuantumTorus.threaded q detForm (1, 0)) x)) =
      evalX q (C ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) - T 2 - T (-2)) • η x := by
  have hμ : ofTorus q (QuantumTorus.threaded q detForm (1, 0) : QuantumTorus R q detForm) =
      evalX q (T 1 + T (-1)) := by
    rw [QuantumTorus.coe_threaded, map_add, map_add, evalX_T, evalX_T]
    simp
  have hsq : (T 1 + T (-1) : R[T;T⁻¹]) * (T 1 + T (-1)) = T 2 + T (-2) + C 2 := by
    simp only [mul_add, add_mul, ← T_add]
    norm_num [T_zero, map_ofNat]
    ring
  rw [map_sub, map_smul, hη.2.2, hη.2.2, smul_smul, hμ, ← map_mul, hsq,
    ← algebraMap_smul (CrossedProduct R q) ((q : R) ^ 2 + _ + 2), ← sub_smul, ← (evalX q).commutes,
    ← map_sub, ← LaurentPolynomial.C_eq_algebraMap, map_add]
  congr 2
  ring

/-- **The Askey–Wilson operator on the symmetric part.** -/
theorem exists_askeyWilson_smul_eq (hinj : Function.Injective (localizationMap q N))
    (hpres : ∀ a ∈ deformedAlgebra q t₁ t₂, ∀ x : N, ∃ y,
      a • localizationMap q N x = localizationMap q N y) (x : M) :
    ∃ u b₁ b₂ : M,
      askeyWilson q t₁ t₂ • localizationMap q N (η x) = localizationMap q N (η ((2 : R) • u +
          (t₁ : R) • ρ (QuantumTorus.threaded q detForm (0, 1)) x -
          ((t₁ : R) - ↑t₁⁻¹) • x)) ∧
      ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2 + 2) • u -
          ρ (QuantumTorus.threaded q detForm (1, 0))
            (ρ (QuantumTorus.threaded q detForm (1, 0)) u) =
        ((t₁ : R) - ↑t₁⁻¹) • b₁ + ((t₂ : R) - ↑t₂⁻¹) • b₂ := by
  set τ : R := (t₁ : R) - ↑t₁⁻¹ with hτ
  set κ : R := (t₂ : R) - ↑t₂⁻¹ with hκ
  obtain ⟨π, -, hπ⟩ := exists_linearMap_retraction hη
  obtain ⟨z, hz⟩ := hpres _ (Algebra.subset_adjoin (.inr (.inr (.inr rfl)))) (η x)
  set m := η x with hm
  set z' := z - (t₁ : R) • (s q * Y q) • m with hz'
  have hQ := evalX_smul_sub_eq q hinj hz
  rw [← hz'] at hQ
  set w := m - (s q * Y q) • m
  -- the symmetrised denominator
  set Qb : R[T;T⁻¹] := ((q⁻¹ : Rˣ) : R) • T 1 - (q : R) • T (-1) with hQb
  refine ⟨π z', π (-(q : R) • evalX q (Qb * T 1) • w), π (-(evalX q Qb • w)), ?_, hη.1 ?_⟩
  · have hAW : askeyWilson q t₁ t₂ • localizationMap q N m =
        localizationMap q N (s q • z + z - τ • m) := by
      rw [askeyWilson_eq, add_smul, mul_smul, mul_smul,
        toDifferenceAlgebra_smul_localizationMap (s q) m, s_smul_eta hη, sub_smul,
        algebraMap_smul, hz, toDifferenceAlgebra_smul_localizationMap, ← hτ, map_sub, map_add,
        map_smul (localizationMap q N) τ]
      abel
    rw [hAW]
    congr 1
    rw [map_sub, map_add, map_smul, map_smul, map_smul, two_smul_eta_projection hπ,
      eta_threaded_longitude hη, ← hm, hz', smul_sub, smul_add, smul_comm (s q) (t₁ : R)]
    abel
  · set N' : R[T;T⁻¹] := C ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) - T 2 - T (-2) with hN'
    have hNs : symmetrizer q * evalX q N' = evalX q N' * (symmetrizer q : CrossedProduct R q) := by
      have hs : s q * evalX q N' = evalX q N' * s q := by
        have h := evalX_invert_mul q (Multiplicative.ofAdd 1) rfl N'
        rw [show LaurentPolynomial.invert N' = N' by
          simp only [hN', map_sub, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]
          ring] at h
        exact h.symm
      rw [symmetrizer, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hs]
    have hfac : Qb * operatorDenominator q = N' := by
      have hu : ((q⁻¹ : Rˣ) : R) * q = 1 := Units.inv_mul q
      simp only [hN', hQb, operatorDenominator, LaurentPolynomial.smul_eq_C_mul, sub_mul, mul_sub,
        map_add, map_pow]
      have e : ∀ (a b : R) (i j : ℤ), C a * T i * (C b * T j) = C (a * b) * T (i + j) :=
        fun a b i j => by rw [map_mul, T_add]; ring
      rw [e, e, e, e, mul_comm (q : R) ((q⁻¹ : Rˣ) : R), hu, ← map_pow, ← map_pow]
      norm_num [T_zero, sq]
      ring
    have hQN : evalX q N' • z' = -(evalX q (Qb * operatorNumerator q τ κ) • w) := by
      rw [← hfac, map_mul, mul_smul, hQ, smul_neg, ← mul_smul, ← map_mul]
    rw [eta_meridian_sq hη, hπ, smul_smul, ← hNs, mul_smul, hQN]
    simp only [map_add, map_smul, hπ]
    rw [smul_comm (-(q : R)) (symmetrizer q), smul_comm τ (symmetrizer q),
      smul_comm κ (symmetrizer q), ← smul_add]
    congr 1
    rw [operatorNumerator, T_zero, mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add,
      map_smul, map_smul, add_smul, smul_assoc, smul_assoc, mul_smul (q : R) τ, smul_comm (q : R) τ]
    simp only [smul_neg, neg_smul]
    abel

end DAHA.RankOne

end
