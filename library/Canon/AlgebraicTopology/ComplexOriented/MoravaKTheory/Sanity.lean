import Canon.AlgebraicTopology.ComplexOriented.MoravaKTheory

open MvPolynomial

namespace UnitarySpectrum

variable (S : SymmetricSpectrum.HomotopySetting.{0} UnitarySpectrum.{0})
  (MU : UnitaryRingSpectrum.{0})
  (eMU : ∀ k : ℤ, (S.trueHomotopy k).obj MU.toMatrixGroupSpectrum ≃+
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1)) k)

/-- `x_{i+1} = X i` in degree `2(i + 1)` of `π_* MU`. -/
private noncomputable def xMU (i : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1))
      (2 * ((i : ℤ) + 1)) :=
  ⟨MvPolynomial.X i, MvPolynomial.isWeightedHomogeneous_X ℤ _ i⟩

/-- `pᵐ - 2 + 2 = pᵐ` for `m ≥ 1`. -/
private theorem pow_sub_two_add_two (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m) :
    p ^ m - 2 + 2 = p ^ m := by
  have h1 := Nat.pow_le_pow_right hp.out.pos hm
  rw [pow_one] at h1
  have := hp.out.two_le
  omega

/-- `|v_n| = 2pⁿ - 2` computed in `ℕ` and cast to `ℤ`. -/
private theorem cast_deg (p n : ℕ) [hp : Fact p.Prime] :
    ((2 * (p ^ n - 1) : ℕ) : ℤ) = 2 * ((p : ℤ) ^ n - 1) := by
  have := Nat.one_le_pow n p hp.out.pos
  push_cast [Nat.cast_sub this]
  ring

/-- If `w v = 1` and `w` maps `𝒜 (d + k)` into `𝒜 k`, the self-map of a `v`-periodic
`MUQuotient` induces bijections `π_k E → π_{d+k} E`. -/
private theorem PeriodicMUQuotient.bijective_of_mul {A : Type} [CommRing A]
    {𝒜 : ℤ → AddSubgroup A} {q : MvPolynomial ℕ ℤ →+* A} {d : ℕ} {v : A}
    (E : PeriodicMUQuotient S MU eMU 𝒜 q d v) (w : A) (hw : w * v = 1)
    (h𝒜 : ∀ k a, a ∈ 𝒜 ((d : ℤ) + k) → w * a ∈ 𝒜 k) (k : ℤ) :
    Function.Bijective (fun y : (S.trueHomotopy k).obj E.spectrum =>
      ((S.trueHomotopy _).map E.selfMap).hom ((S.iterSuspIso d k E.spectrum).hom.hom y)) := by
  refine ⟨fun y y' h => ?_, fun z => ?_⟩
  · have h' := congrArg (fun z => (E.coeff _ z : A)) h
    simp only [E.coeff_selfMap] at h'
    have h'' := congrArg (w * ·) h'
    simp only [← mul_assoc, hw, one_mul] at h''
    exact (E.coeff k).injective (Subtype.ext h'')
  · refine ⟨(E.coeff k).symm ⟨w * E.coeff _ z, h𝒜 _ _ (E.coeff _ z).2⟩, ?_⟩
    apply (E.coeff _).injective
    ext1
    rw [E.coeff_selfMap, AddEquiv.apply_symm_apply]
    change v * (w * _) = _
    rw [← mul_assoc, mul_comm v w, hw, one_mul]

/-- Multiplication by `f⁻¹` maps degree `e + k` of `awayGrading w f e` to degree `k`. -/
private theorem awayGrading_invSelf_mul {σ R : Type} [CommRing R] (w : σ → ℤ)
    (f : MvPolynomial σ R) (e k : ℤ) (a : Localization.Away f)
    (ha : a ∈ MvPolynomial.awayGrading w f e (e + k)) :
    IsLocalization.Away.invSelf f * a ∈ MvPolynomial.awayGrading w f e k := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, b, hb, rfl⟩ := hx
    apply AddSubgroup.subset_closure
    refine ⟨m + 1, b, ?_, by ring⟩
    convert hb using 2
    push_cast
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx

/-- `K(0) = HQ`: `π_k K(0) = 0` for `k ≠ 0`. -/
theorem MoravaK.zero_trueHomotopy_eq_zero (p : ℕ) [Fact p.Prime] (K : MoravaK S MU eMU p 0)
    (k : ℤ) (hk : k ≠ 0) (y : (S.trueHomotopy k).obj K.spectrum) : y = 0 := by
  have h := (K.coeff k y).2
  simp only [hk, ↓reduceIte, AddSubgroup.mem_bot] at h
  apply (K.coeff k).injective
  rw [map_zero]
  ext1
  simpa using h

/-- `K(0) = HQ`: `π_0 K(0)` contains an element of infinite additive order (`1 ∈ ℚ`). -/
theorem MoravaK.zero_rational (p : ℕ) [Fact p.Prime] (K : MoravaK S MU eMU p 0) :
    ∃ y : (S.trueHomotopy 0).obj K.spectrum, ∀ z : ℤ, z ≠ 0 → z • y ≠ 0 := by
  refine ⟨(K.coeff 0).symm ⟨1, by simp⟩, fun z hz h => hz ?_⟩
  have := congrArg (fun y => ((K.coeff 0 y : ℚ))) h
  simpa using this

/-- `K(0) = HQ`: every class of `π_0 K(0)` is divisible by `p` (`v₀ = p` is inverted, so
`K(0)` is not `HZ_(p)`). -/
theorem MoravaK.zero_divisible (p : ℕ) [hp : Fact p.Prime] (K : MoravaK S MU eMU p 0)
    (y : (S.trueHomotopy 0).obj K.spectrum) : ∃ y', p • y' = y := by
  refine ⟨(K.coeff 0).symm ⟨(p : ℚ)⁻¹ * (K.coeff 0 y : ℚ), by simp⟩, ?_⟩
  apply (K.coeff 0).injective
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  ext1
  rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hp.out.ne_zero), one_mul]

/-- `K(n)`, `n ≥ 1`: the unit sends `x_{pⁿ-1}` to the periodicity generator `v_n = T 1`. -/
theorem MoravaK.unit_x (p n : ℕ) [Fact p.Prime] (K : MoravaK S MU eMU p (n + 1)) :
    (K.coeff _ (((S.trueHomotopy _).map K.unit).hom
      ((eMU _).symm (xMU (p ^ (n + 1) - 2))))).1 = LaurentPolynomial.T 1 := by
  rw [K.coeff_unit]
  simp [xMU, pow_sub_two_add_two p (n + 1) (by omega)]

/-- `K(n)`, `n ≥ 1`, is periodic: `v_n⁻¹ = T (-1)` lies in `π_{-|v_n|} K(n)`. -/
theorem MoravaK.periodic (p n : ℕ) [Fact p.Prime] (K : MoravaK S MU eMU p (n + 1)) :
    ∃ y : (S.trueHomotopy (-(2 * ((p : ℤ) ^ (n + 1) - 1)))).obj K.spectrum,
      (K.coeff _ y).1 = LaurentPolynomial.T (-1) := by
  refine ⟨(K.coeff _).symm ⟨LaurentPolynomial.T (-1), ?_⟩, by simp⟩
  simp only [Submodule.mem_toAddSubgroup]
  exact Submodule.subset_span ⟨-1, by simp, rfl⟩

/-- `K(n)`, `n ≥ 1`: `v_n` acts invertibly on `π_* K(n)`: the self-map `Σ^{|v_n|} K(n) → K(n)`
induces bijections `π_k K(n) → π_{k+|v_n|} K(n)`. -/
theorem MoravaK.selfMap_bijective (p n : ℕ) [Fact p.Prime] (K : MoravaK S MU eMU p (n + 1))
    (k : ℤ) :
    Function.Bijective (fun y : (S.trueHomotopy k).obj K.spectrum =>
      ((S.trueHomotopy _).map K.selfMap).hom
        ((S.iterSuspIso (2 * (p ^ (n + 1) - 1)) k K.spectrum).hom.hom y)) := by
  refine PeriodicMUQuotient.bijective_of_mul S MU eMU K (LaurentPolynomial.T (-1))
    (by rw [← LaurentPolynomial.T_add]; simp) (fun k a ha => ?_) k
  simp only [Submodule.mem_toAddSubgroup] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨j - 1, ?_, by simp only; rw [LaurentPolynomial.T_sub, mul_comm]⟩
    simp only [Set.mem_ofPred_eq, cast_deg] at hj ⊢
    linarith
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- `E(0) = HQ`: `π_k E(0) = 0` for `k ≠ 0`. -/
theorem JohnsonWilson.zero_trueHomotopy_eq_zero (p : ℕ) [Fact p.Prime]
    (E : JohnsonWilson S MU eMU p 0) (k : ℤ) (hk : k ≠ 0)
    (y : (S.trueHomotopy k).obj E.spectrum) : y = 0 := by
  have hle : MvPolynomial.awayGrading (fun i : Fin 0 => 2 * ((p : ℤ) ^ ((i : ℕ) + 1) - 1))
      (JohnsonWilson.gen p 0) (2 * ((p : ℤ) ^ 0 - 1)) k ≤ ⊥ := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨m, a, ha, rfl⟩
    have ha0 : a = 0 := by
      rw [mem_weightedHomogeneousSubmodule] at ha
      ext d
      by_contra hne
      have h := ha hne
      rw [Subsingleton.elim d 0, map_zero] at h
      have h2 : k = 0 := by simpa using h.symm
      exact hk h2
    simp [ha0]
  apply (E.coeff k).injective
  rw [map_zero]
  ext1
  simpa using hle (E.coeff k y).2

/-- `E(0) = HQ`: `p` is invertible on `π_0 E(0)` (`p⁻¹` is a class there). -/
theorem JohnsonWilson.zero_inv_p (p : ℕ) [Fact p.Prime] (E : JohnsonWilson S MU eMU p 0) :
    ∃ y : (S.trueHomotopy 0).obj E.spectrum,
      (E.coeff 0 y : Localization.Away (JohnsonWilson.gen p 0)) * (p : _) = 1 := by
  have hmem : IsLocalization.Away.invSelf (JohnsonWilson.gen p 0) ∈
      MvPolynomial.awayGrading (fun i : Fin 0 => 2 * ((p : ℤ) ^ ((i : ℕ) + 1) - 1))
        (JohnsonWilson.gen p 0) (2 * ((p : ℤ) ^ 0 - 1)) 0 := by
    apply AddSubgroup.subset_closure
    refine ⟨1, 1, ?_, by simp⟩
    rw [mem_weightedHomogeneousSubmodule]
    rw [show (0 : ℤ) + ((1 : ℕ) : ℤ) * (2 * ((p : ℤ) ^ 0 - 1)) = 0 by simp]
    exact isWeightedHomogeneous_one _ _
  have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (JohnsonWilson.gen p 0))
    (JohnsonWilson.gen p 0)
  have h2 : algebraMap _ (Localization.Away (JohnsonWilson.gen p 0)) (JohnsonWilson.gen p 0) =
      (p : Localization.Away (JohnsonWilson.gen p 0)) := by
    change algebraMap _ _ (C (p : Localization.AtPrime (Ideal.span {(p : ℤ)}))) = _
    rw [map_natCast, map_natCast]
  rw [h2] at h1
  refine ⟨(E.coeff 0).symm ⟨_, hmem⟩, ?_⟩
  simpa [mul_comm] using h1

/-- `E(n)` is `BP⟨n⟩`-based: the unit kills `x_{p^{n+1}-1}` (`v_{n+1} = 0`). -/
theorem JohnsonWilson.unit_x_succ (p n : ℕ) [hp : Fact p.Prime] (E : JohnsonWilson S MU eMU p n) :
    (E.coeff _ (((S.trueHomotopy _).map E.unit).hom
      ((eMU _).symm (xMU (p ^ (n + 1) - 2))))).1 = 0 := by
  rw [E.coeff_unit]
  simp [xMU, pow_sub_two_add_two p (n + 1) (by omega), Nat.log_pow hp.out.one_lt]

/-- `E(n)`, `n ≥ 1`: `v_n` is inverted, with inverse in `π_{-|v_n|} E(n)`. -/
theorem JohnsonWilson.periodic (p n : ℕ) [hp : Fact p.Prime]
    (E : JohnsonWilson S MU eMU p (n + 1)) :
    ∃ y : (S.trueHomotopy (-(2 * ((p : ℤ) ^ (n + 1) - 1)))).obj E.spectrum,
      (E.coeff _ y).1 * (E.coeff _ (((S.trueHomotopy _).map E.unit).hom
        ((eMU _).symm (xMU (p ^ (n + 1) - 2))))).1 = 1 := by
  have hmem : IsLocalization.Away.invSelf (JohnsonWilson.gen p (n + 1)) ∈
      MvPolynomial.awayGrading (fun i : Fin (n + 1) => 2 * ((p : ℤ) ^ ((i : ℕ) + 1) - 1))
        (JohnsonWilson.gen p (n + 1)) (2 * ((p : ℤ) ^ (n + 1) - 1))
        (-(2 * ((p : ℤ) ^ (n + 1) - 1))) := by
    apply AddSubgroup.subset_closure
    refine ⟨1, 1, ?_, by simp⟩
    rw [mem_weightedHomogeneousSubmodule]
    rw [show -(2 * ((p : ℤ) ^ (n + 1) - 1)) + ((1 : ℕ) : ℤ) * (2 * ((p : ℤ) ^ (n + 1) - 1)) = 0 by
      simp]
    exact isWeightedHomogeneous_one _ _
  refine ⟨(E.coeff _).symm ⟨_, hmem⟩, ?_⟩
  rw [E.coeff_unit]
  have hX : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  simp only [AddEquiv.apply_symm_apply]
  have hle : p ≤ p ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right hp.out.pos (show 1 ≤ n + 1 by omega)
  simp [xMU, pow_sub_two_add_two p (n + 1) (by omega), Nat.log_pow hp.out.one_lt, hX, hle,
    hp.out.one_lt]
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (JohnsonWilson.gen p (n + 1))

/-- `E(n)`: `v_n` acts invertibly on `π_* E(n)` (`v₀ = p` for `n = 0`): the self-map
`Σ^{|v_n|} E(n) → E(n)` induces bijections `π_k E(n) → π_{k+|v_n|} E(n)`. -/
theorem JohnsonWilson.selfMap_bijective (p n : ℕ) [Fact p.Prime] (E : JohnsonWilson S MU eMU p n)
    (k : ℤ) :
    Function.Bijective (fun y : (S.trueHomotopy k).obj E.spectrum =>
      ((S.trueHomotopy _).map E.selfMap).hom
        ((S.iterSuspIso (2 * (p ^ n - 1)) k E.spectrum).hom.hom y)) :=
  PeriodicMUQuotient.bijective_of_mul S MU eMU E
    (IsLocalization.Away.invSelf (JohnsonWilson.gen p n))
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
    (fun k a ha => awayGrading_invSelf_mul _ _ _ _ _ (by rwa [cast_deg] at ha)) k

/-- Degenerate case `P(0) = BP`: `π_* P(0)` is torsion-free (nothing is killed at `n = 0`). -/
theorem BrownPetersonQuotient.zero_torsionFree (p : ℕ) [hp : Fact p.Prime]
    (P : BrownPetersonQuotient S MU eMU p 0) (k : ℤ) (y : (S.trueHomotopy k).obj P.spectrum)
    (z : ℤ) (hz : z ≠ 0) (hy : z • y = 0) : y = 0 := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  have : CharZero (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    charZero_of_injective_algebraMap
      (IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)})))
  have h := congrArg (fun y => (P.coeff k y).1) hy
  simp only [map_zsmul, map_zero, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero,
    zsmul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd (Int.cast_eq_zero.mp h) hz
  · exact (P.coeff k).injective (Subtype.ext (by simpa using h))

/-- `P(n)`, `n ≥ 1`: `x_{pⁿ-1} ↦ v_n = X 0 ≠ 0` (`v_n` survives). -/
theorem BrownPetersonQuotient.unit_x (p n : ℕ) [hp : Fact p.Prime]
    (P : BrownPetersonQuotient S MU eMU p (n + 1)) :
    (P.coeff _ (((S.trueHomotopy _).map P.unit).hom
      ((eMU _).symm (xMU (p ^ (n + 1) - 2))))).1 = X 0 := by
  rw [MUQuotient.coeff_unit P]
  simp [xMU, pow_sub_two_add_two p (n + 1) (by omega), Nat.log_pow hp.out.one_lt]

/-- `P(n)`: the unit kills `x_{pⁱ-1}` for `1 ≤ i < n` (`v₁, …, v_{n-1}` are killed). -/
theorem BrownPetersonQuotient.unit_x_lt (p n i : ℕ) [hp : Fact p.Prime] (hi : 1 ≤ i)
    (hin : i ≤ n) (P : BrownPetersonQuotient S MU eMU p (n + 1)) :
    (P.coeff _ (((S.trueHomotopy _).map P.unit).hom
      ((eMU _).symm (xMU (p ^ i - 2))))).1 = 0 := by
  rw [MUQuotient.coeff_unit P]
  simp [xMU, pow_sub_two_add_two p i hi, Nat.log_pow hp.out.one_lt]
  omega

/-- Degenerate case `B(0) = BP[1/p]`: every class in `π_* B(0)` is divisible by `p`. -/
theorem PeriodicBrownPetersonQuotient.zero_divisible (p : ℕ) [hp : Fact p.Prime]
    (B : PeriodicBrownPetersonQuotient S MU eMU p 0) (k : ℤ)
    (y : (S.trueHomotopy k).obj B.spectrum) : ∃ y', p • y' = y := by
  refine ⟨(B.coeff k).symm ⟨(p : ℚ)⁻¹ • (B.coeff k y : MvPolynomial ℕ ℚ),
    Submodule.smul_mem _ _ (B.coeff k y).2⟩, ?_⟩
  apply (B.coeff k).injective
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  ext1
  rw [AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hp.out.ne_zero), one_smul]

/-- `B(n)`, `n ≥ 1`: `v_n` is inverted, with inverse in `π_{-|v_n|} B(n)`. -/
theorem PeriodicBrownPetersonQuotient.periodic (p n : ℕ) [hp : Fact p.Prime]
    (B : PeriodicBrownPetersonQuotient S MU eMU p (n + 1)) :
    ∃ y : (S.trueHomotopy (-(2 * ((p : ℤ) ^ (n + 1) - 1)))).obj B.spectrum,
      (B.coeff _ y).1 * (B.coeff _ (((S.trueHomotopy _).map B.unit).hom
        ((eMU _).symm (xMU (p ^ (n + 1) - 2))))).1 = 1 := by
  have hmem : IsLocalization.Away.invSelf (X 0 : MvPolynomial ℕ (ZMod p)) ∈
      MvPolynomial.awayGrading (fun j : ℕ => 2 * ((p : ℤ) ^ (n + 1 + j) - 1))
        (X 0 : MvPolynomial ℕ (ZMod p)) (2 * ((p : ℤ) ^ (n + 1) - 1))
        (-(2 * ((p : ℤ) ^ (n + 1) - 1))) := by
    apply AddSubgroup.subset_closure
    refine ⟨1, 1, ?_, by simp⟩
    rw [mem_weightedHomogeneousSubmodule]
    rw [show -(2 * ((p : ℤ) ^ (n + 1) - 1)) + ((1 : ℕ) : ℤ) * (2 * ((p : ℤ) ^ (n + 1) - 1)) = 0 by
      simp]
    exact isWeightedHomogeneous_one _ _
  refine ⟨(B.coeff _).symm ⟨_, hmem⟩, ?_⟩
  rw [B.coeff_unit]
  simp only [AddEquiv.apply_symm_apply]
  simp [xMU, pow_sub_two_add_two p (n + 1) (by omega), Nat.log_pow hp.out.one_lt]
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf _

/-- `B(n)`, `n ≥ 1`: `v_n` acts invertibly on `π_* B(n)`: the self-map `Σ^{|v_n|} B(n) → B(n)`
induces bijections `π_k B(n) → π_{k+|v_n|} B(n)`. -/
theorem PeriodicBrownPetersonQuotient.selfMap_bijective (p n : ℕ) [Fact p.Prime]
    (B : PeriodicBrownPetersonQuotient S MU eMU p (n + 1)) (k : ℤ) :
    Function.Bijective (fun y : (S.trueHomotopy k).obj B.spectrum =>
      ((S.trueHomotopy _).map B.selfMap).hom
        ((S.iterSuspIso (2 * (p ^ (n + 1) - 1)) k B.spectrum).hom.hom y)) :=
  PeriodicMUQuotient.bijective_of_mul S MU eMU B
    (IsLocalization.Away.invSelf (X 0 : MvPolynomial ℕ (ZMod p)))
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
    (fun k a ha => awayGrading_invSelf_mul _ _ _ _ _ (by rwa [cast_deg] at ha)) k

/-- `B(n)`, `n ≥ 1`, is not `K(n)`: `x_{p^{n+1}-1} ↦ v_{n+1} ≠ 0`. -/
theorem PeriodicBrownPetersonQuotient.unit_x_succ_ne_zero (p n : ℕ) [hp : Fact p.Prime]
    (B : PeriodicBrownPetersonQuotient S MU eMU p (n + 1)) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom
      ((eMU _).symm (xMU (p ^ (n + 2) - 2))))).1 ≠ 0 := by
  rw [B.coeff_unit]
  have hinj : Function.Injective (algebraMap (MvPolynomial ℕ (ZMod p))
      (Localization.Away (X 0 : MvPolynomial ℕ (ZMod p)))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero 0))
  simp [xMU, pow_sub_two_add_two p (n + 2) (by omega), Nat.log_pow hp.out.one_lt]
  intro h0
  exact X_ne_zero (R := ZMod p) 1 (hinj (h0.trans (map_zero _).symm))

end UnitarySpectrum
