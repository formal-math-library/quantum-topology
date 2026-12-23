import Canon.Algebra.Vertex.FreeBoson.ZTwoOrbifold
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

noncomputable section

open Complex MvPolynomial
open scoped Real UpperHalfPlane

namespace FreeBoson.ZTwoOrbifold

/-- Charge conjugation on a sector.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
private lemma chargeConj_single (nm : ℤ × ℤ) (b : Fock) :
    chargeConj (Finsupp.single nm b) =
      Finsupp.single (-nm) (aeval (fun i => -X i : ℕ ⊕ ℕ → Fock) b) := by
  simp [chargeConj, Finsupp.mapDomain_single]

/-- `φ ↦ -φ` on oscillators is an involution.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
private lemma aeval_neg_X_involutive (b : Fock) :
    aeval (fun i => -X i : ℕ ⊕ ℕ → Fock) (aeval (fun i => -X i : ℕ ⊕ ℕ → Fock) b) = b := by
  have h : (aeval (fun i => -X i : ℕ ⊕ ℕ → Fock)).comp (aeval (fun i => -X i : ℕ ⊕ ℕ → Fock)) =
      AlgHom.id ℂ Fock := MvPolynomial.algHom_ext fun i => by simp
  exact congrArg (fun φ : Fock →ₐ[ℂ] Fock => φ b) h

/-- The same involution in `bind₁` form, the simp normal form of `aeval`.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
private lemma bind₁_neg_X_involutive (b : Fock) :
    bind₁ (fun i => -X i : ℕ ⊕ ℕ → Fock) (bind₁ (fun i => -X i : ℕ ⊕ ℕ → Fock) b) = b := by
  simpa using aeval_neg_X_involutive b

/-- `(-1)^k (-1)^k = 1`.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
private lemma neg_one_pow_mul_self' (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]; simp

/-- `Π₃` is the half-period shift: it acts by `(-1)^n` on `V_{nm}`, so it flips `V_{1,0}` and
fixes `V_{0,1}`.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
theorem projection_two_vertexState :
    projection 2 (vertexState (1, 0)) = -vertexState (1, 0) ∧
      projection 2 (vertexState (0, 1)) = vertexState (0, 1) := by
  constructor <;> simp [projection, sectorSign, vertexState]

/-- Each `Π_h` is an involution, `Π_h² = 1` (6.24).
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
theorem projection_mul_self (h : Fin 3) : projection h * projection h = 1 := by
  fin_cases h <;> refine Finsupp.lhom_ext fun nm b => ?_ <;>
    simp [projection, sectorSign, Module.End.mul_apply, chargeConj_single,
      bind₁_neg_X_involutive, smul_smul, neg_one_pow_mul_self', Int.natAbs_neg]

/-- `Π₁ Π₂ = Π₃` (6.24).
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
theorem projection_zero_mul_one : projection 0 * projection 1 = projection 2 := by
  refine Finsupp.lhom_ext fun nm b => ?_
  simp [projection, sectorSign, Module.End.mul_apply, chargeConj_single, bind₁_neg_X_involutive]

/-- The charge-conjugation-even vertex states `V⁺_{nm}` are untwisted.
Catalogue: qt-def-untwisted-sector-of-an-orbifold. -/
theorem vertexStatePlus_mem_untwistedSector (nm : ℤ × ℤ) :
    vertexStatePlus nm ∈ untwistedSector := by
  rw [untwistedSector, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp [projection, vertexStatePlus, vertexState, chargeConj_single, add_comm]

/-- `V_{1,0}` itself is not `Π₁`-even.
Catalogue: qt-def-untwisted-sector-of-an-orbifold. -/
theorem vertexState_not_mem_untwistedSector : vertexState (1, 0) ∉ untwistedSector := by
  rw [untwistedSector, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp only [projection, Matrix.cons_val_zero, vertexState, chargeConj_single, map_one,
    Module.End.one_apply]
  rw [Finsupp.single_left_inj one_ne_zero]
  decide

/-- The current `J = i∂φ`, the state `a_{-1}|0⟩`, is odd under `φ ↦ -φ`: not untwisted.
Catalogue: qt-def-untwisted-sector-of-an-orbifold. -/
theorem current_not_mem_untwistedSector :
    (Finsupp.single 0 (X (Sum.inl 0)) : StateSpace) ∉ untwistedSector := by
  rw [untwistedSector, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp only [projection, Matrix.cons_val_zero, chargeConj_single, aeval_X, neg_zero,
    Module.End.one_apply]
  intro h
  have h' := congrArg (fun v : StateSpace => coeff (Finsupp.single (Sum.inl 0) 1) (v 0)) h
  simp at h'
  norm_num at h'

/-- `πR` is not `0` on the circle of circumference `2πR`.
Catalogue: qt-def-the-two-fixed-points-of-the-z-2-twist-on-the-circle. -/
private lemma coe_pi_mul_ne_zero {R : ℝ} (hR : 0 < R) :
    ((π * R : ℝ) : AddCircle (2 * π * R)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have h : ((2 * n - 1 : ℤ) : ℝ) * (π * R) = 0 := by push_cast; rw [zsmul_eq_mul] at hn; linarith
  rcases mul_eq_zero.mp h with h | h
  · have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  · exact (mul_pos Real.pi_pos hR).ne' h

/-- Both `fixedPoint R i` are fixed by `φ ↦ -φ`.
Catalogue: qt-def-the-two-fixed-points-of-the-z-2-twist-on-the-circle. -/
theorem fixedPoint_mem (R : ℝ) (i : Fin 2) : fixedPoint R i ∈ twistFixedPoints R := by
  rw [twistFixedPoints, Function.mem_fixedPoints, Function.IsFixedPt, neg_eq_iff_add_eq_zero,
    fixedPoint, ← AddCircle.coe_add]
  fin_cases i
  · simp
  · convert AddCircle.coe_period (2 * π * R) using 2
    simp; ring

/-- For `R > 0` the two fixed points are distinct.
Catalogue: qt-def-the-two-fixed-points-of-the-z-2-twist-on-the-circle. -/
theorem fixedPoint_zero_ne_one {R : ℝ} (hR : 0 < R) : fixedPoint R 0 ≠ fixedPoint R 1 := by
  simp only [fixedPoint, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul]
  exact fun h => coe_pi_mul_ne_zero hR (by rw [← h]; rfl)

/-- The quarter point `πR/2` is not fixed by the twist.
Catalogue: qt-def-the-two-fixed-points-of-the-z-2-twist-on-the-circle. -/
theorem quarterPoint_not_mem {R : ℝ} (hR : 0 < R) :
    ((π * R / 2 : ℝ) : AddCircle (2 * π * R)) ∉ twistFixedPoints R := by
  rw [twistFixedPoints, Function.mem_fixedPoints, Function.IsFixedPt, neg_eq_iff_add_eq_zero,
    ← AddCircle.coe_add, add_halves]
  exact coe_pi_mul_ne_zero hR

/-- `σ_i` has conformal weight `(1/16, 1/16)`.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistField_weight (i : Fin 2) : HasTwistedWeight (twistField i) (1 / 16, 1 / 16) := by
  intro j
  rw [sub_self]
  by_cases h : i = j
  · subst h; simpa [twistField] using isWeightedHomogeneous_one ℂ (modeWeight (1 / 2))
  · simpa [twistField, Finsupp.single_apply, h] using
      isWeightedHomogeneous_zero ℂ (modeWeight (1 / 2)) (0 : ℝ × ℝ)

/-- `τ_i` has conformal weight `(9/16, 9/16)`.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistPartner_weight (i : Fin 2) : HasTwistedWeight (twistPartner i) (9 / 16, 9 / 16) := by
  intro j
  have hw : (9 / 16, 9 / 16) - ((1 : ℝ) / 16, (1 : ℝ) / 16) =
      modeWeight (1 / 2) (Sum.inl 0) + modeWeight (1 / 2) (Sum.inr 0) := by
    simp [modeWeight]; norm_num
  rw [hw]
  by_cases h : i = j
  · subst h
    simpa [twistPartner] using
      (isWeightedHomogeneous_X ℂ (modeWeight (1 / 2)) (Sum.inl 0)).mul
        (isWeightedHomogeneous_X ℂ (modeWeight (1 / 2)) (Sum.inr 0))
  · simpa [twistPartner, Finsupp.single_apply, h] using
      isWeightedHomogeneous_zero ℂ (modeWeight (1 / 2)) _

/-- `σ_1` is not of weight `(0, 0)`: the twisted ground state is not the vacuum.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistField_not_weight_zero : ¬ HasTwistedWeight (twistField 0) (0, 0) := by
  intro h
  have h0 := h 0 (d := 0) (by simp [twistField])
  simp only [map_zero] at h0
  have := congrArg Prod.fst h0
  norm_num at this

/-- `σ_i` is a highest-weight state: every `a_{n+1/2}`, `ā_{n+1/2}` with `n ≥ 0` kills it.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistedMode_twistField (n : ℤ) (hn : 0 ≤ n) (i : Fin 2) :
    twistedMode n (twistField i) = 0 ∧ twistedModeBar n (twistField i) = 0 := by
  simp [twistedMode, twistedModeBar, twistedOscillatorMode, not_lt.mpr hn, twistField]

/-- (6.27): `τ_i = a_{-1/2} ā_{-1/2} σ_i`, the leading term of `∂φ ∂̄φ̄ · σ_i`.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistPartner_eq (i : Fin 2) :
    twistPartner i = twistedMode (-1) (twistedModeBar (-1) (twistField i)) := by
  simp [twistedMode, twistedModeBar, twistedOscillatorMode, twistField, twistPartner]

/-- The twist fields are `Π₁`-even.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistedParity_twistField (i : Fin 2) : twistedParity (twistField i) = twistField i := by
  simp [twistedParity, twistField]

/-- The partners `τ_i` are `Π₁`-even.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistedParity_twistPartner (i : Fin 2) :
    twistedParity (twistPartner i) = twistPartner i := by
  simp [twistedParity, twistPartner]

/-- `a_{-1/2} σ_i` is `Π₁`-odd.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
theorem twistedParity_excited (i : Fin 2) :
    twistedParity (Finsupp.single i (X (Sum.inl 0))) =
      -(Finsupp.single i (X (Sum.inl 0)) : TwistedStateSpace) := by
  simp [twistedParity]

/-- `c_{0,0} = 1`.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem opeCoeff_zero (R : ℝ) : opeCoeff R 0 = 1 := by simp [opeCoeff]

/-- At `R = 1`, `h_{1,0} = h̄_{1,0} = 1/2`, so `c_{1,0} = √2 · 4⁻¹`.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem opeCoeff_one_one_zero : opeCoeff 1 (1, 0) = √2 / 4 := by
  have h : momentumWinding 1 (1, 0) = (1, 1) := by
    ext
    · change ((1 : ℤ) : ℝ) / 1 + ((0 : ℤ) : ℝ) * 1 / 2 = 1; norm_num
    · change ((1 : ℤ) : ℝ) / 1 - ((0 : ℤ) : ℝ) * 1 / 2 = 1; norm_num
  have h2 : -((1 : ℝ) ^ 2 / 2 + 1 ^ 2 / 2) = -1 := by norm_num
  simp only [opeCoeff, conformalWeight, h, show ((1, 0) : ℤ × ℤ) ≠ 0 by decide, if_false, h2,
    Real.rpow_neg_one]
  exact (div_eq_mul_inv _ _).symm

/-- Every `c_{n,m}` is positive.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem opeCoeff_pos (R : ℝ) (nm : ℤ × ℤ) : 0 < opeCoeff R nm := by
  unfold opeCoeff; split_ifs
  · exact one_pos
  · exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Both generators are involutions.
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
theorem d4Generator_mul_self (k : Fin 2) : d4Generator k * d4Generator k = 1 := by
  fin_cases k <;>
    refine LinearMap.prod_ext (Finsupp.lhom_ext fun a b => ?_) (Finsupp.lhom_ext fun a b => ?_)
  all_goals
    simp only [d4Generator, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Module.End.mul_apply, Module.End.one_apply, LinearMap.prodMap_apply, map_zero, sectorSign,
      Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, map_smul, smul_smul,
      neg_one_pow_mul_self', one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Fin.rev_rev, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  all_goals try (by_cases ha : a = 0 <;> simp [ha])

/-- The two generators do not commute (so the group is not `ℤ₂ × ℤ₂`).
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
theorem d4Generator_not_commute :
    d4Generator 0 * d4Generator 1 ≠ d4Generator 1 * d4Generator 0 := by
  intro h
  have h' := congrArg
    (fun f : Module.End ℂ (StateSpace × TwistedStateSpace) => coeff 0 ((f (0, twistField 1)).2 0)) h
  simp [d4Generator, Module.End.mul_apply, twistField, Finsupp.mapDomain_single] at h'
  norm_num at h'

/-- The first generator acts by `(-1)^m`, the second by `(-1)^n` on `V_{nm}`.
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
theorem d4Generator_vertexState :
    d4Generator 1 (vertexState (1, 0), 0) = (-vertexState (1, 0), 0) ∧
      d4Generator 0 (vertexState (0, 1), 0) = (-vertexState (0, 1), 0) ∧
      d4Generator 0 (vertexState (1, 0), 0) = (vertexState (1, 0), 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [d4Generator, sectorSign, vertexState]

/-- Every element of `D₄` fixes the vacuum (so `d4Symmetry` is not all invertible operators).
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
theorem d4Symmetry_fixes_vacuum (u : (Module.End ℂ (StateSpace × TwistedStateSpace))ˣ)
    (hu : u ∈ d4Symmetry) :
    (u : Module.End ℂ _) ((vertexState 0, 0) : StateSpace × TwistedStateSpace) =
      (vertexState 0, 0) := by
  have hle : d4Symmetry ≤
      MulAction.stabilizer _ ((vertexState 0, 0) : StateSpace × TwistedStateSpace) := by
    rw [d4Symmetry, Subgroup.closure_le]
    rintro v ⟨k, hk⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Units.smul_def, Module.End.smul_def,
      ← hk]
    fin_cases k <;> simp [d4Generator, sectorSign, vertexState]
  have := MulAction.mem_stabilizer_iff.mp (hle hu)
  rwa [Units.smul_def, Module.End.smul_def] at this

/-- Both generators lie in `D₄` (as units).
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
theorem d4Generator_mem (k : Fin 2) :
    ∃ u ∈ d4Symmetry, (u : Module.End ℂ (StateSpace × TwistedStateSpace)) = d4Generator k :=
  ⟨⟨d4Generator k, d4Generator k, d4Generator_mul_self k, d4Generator_mul_self k⟩,
    Subgroup.subset_closure ⟨k, rfl⟩, rfl⟩

/-- Exchanging the two chiralities of the oscillators.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private def swapModes : (ℕ ⊕ ℕ →₀ ℕ) ≃ (ℕ ⊕ ℕ →₀ ℕ) :=
  (Finsupp.domCongr (Equiv.sumComm ℕ ℕ)).toEquiv

/-- With a real fugacity the oscillator trace is real (left and right movers enter alike).
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
theorem oscillatorTrace_conj (o e ε : ℝ) (τ : ℂ) :
    starRingEnd ℂ (oscillatorTrace o e ε τ) = oscillatorTrace o e ε τ := by
  have hadd : ∀ f g, swapModes (f + g) = swapModes f + swapModes g := fun f g =>
    (Finsupp.domCongr (Equiv.sumComm ℕ ℕ)).map_add f g
  have hsingle : ∀ k n, swapModes (Finsupp.single k n) = Finsupp.single k.swap n := fun k n =>
    Finsupp.equivMapDomain_single _ _ _
  have hW : ∀ d, Finsupp.weight (modeWeight o) (swapModes d) =
      (Finsupp.weight (modeWeight o) d).swap := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp [show swapModes 0 = 0 from (Finsupp.domCongr _).map_zero]
    | add f g hf hg => rw [hadd, map_add, map_add, hf, hg, Prod.swap_add]
    | single k n =>
      rw [hsingle, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      cases k <;> simp [modeWeight]
  have hD : ∀ d, (swapModes d).degree = d.degree := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp [show swapModes 0 = 0 from (Finsupp.domCongr _).map_zero]
    | add f g hf hg => rw [hadd, map_add, map_add, hf, hg]
    | single k n => rw [hsingle, Finsupp.degree_single, Finsupp.degree_single]
  rw [oscillatorTrace, Complex.conj_tsum, ← swapModes.tsum_eq]
  refine tsum_congr fun d => ?_
  rw [hW, hD]
  simp only [qWeight, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj, Prod.fst_add,
    Prod.snd_add, Prod.fst_swap, Prod.snd_swap]
  ring

/-- (6.29): `Z^{orb}_{ℤ₂} = ½ Z_R + Z_twist`, with `Z^{++}` the gaussian partition function.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
theorem partitionFunction_eq (R : ℝ) (τ : ℍ) :
    partitionFunction R τ = (1 / 2) * FreeBoson.partitionFunction R τ + twistContribution R τ := by
  have h : block R 1 1 τ = FreeBoson.partitionFunction R τ := by simp [block]
  rw [partitionFunction, twistContribution, h]
  ring

/-- `q^{a+b} = q^a q^b`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma qWeight_add (τ : ℂ) (a b : ℝ × ℝ) :
    qWeight τ (a + b) = qWeight τ a * qWeight τ b := by
  simp only [qWeight, Prod.fst_add, Prod.snd_add, ofReal_add, mul_add, exp_add, map_mul]
  ring

/-- `τ ↦ τ + 1` multiplies `q^{w₁} q̄^{w₂}` by `e^{2πi(w₁ - w₂)}`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma qWeight_one_add (τ : ℂ) (w : ℝ × ℝ) :
    qWeight (1 + τ) w = cexp (2 * π * I * ((w.1 - w.2 : ℝ) : ℂ)) * qWeight τ w := by
  simp only [qWeight, ← exp_conj, map_mul, conj_ofReal, conj_I, map_ofNat, map_add, map_one,
    ← exp_add]
  congr 1
  push_cast
  ring

/-- `e^{2πi(h - h̄)}` of an oscillator state is `u^N`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma exp_weight_sub (o : ℝ) (ho : cexp (2 * π * I * o) = cexp (-(2 * π * I * o)))
    (d : ℕ ⊕ ℕ →₀ ℕ) :
    cexp (2 * π * I * (((Finsupp.weight (modeWeight o) d).1 -
      (Finsupp.weight (modeWeight o) d).2 : ℝ) : ℂ)) = cexp (2 * π * I * o) ^ d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, pow_add, ← hf, ← hg, ← exp_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast; ring
  | single k n =>
    rw [Finsupp.weight_single, Finsupp.degree_single]
    cases k with
    | inl j =>
      simp only [modeWeight, Sum.elim_inl, Prod.smul_mk, nsmul_eq_mul, mul_zero, sub_zero]
      have h : 2 * π * I * (((n : ℝ) * ((j : ℝ) + o) : ℝ) : ℂ) =
          n * (2 * π * I * o) + ((n * j : ℕ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [h, exp_add, exp_nat_mul_two_pi_mul_I, mul_one, exp_nat_mul]
    | inr j =>
      simp only [modeWeight, Sum.elim_inr, Prod.smul_mk, nsmul_eq_mul, mul_zero, zero_sub]
      have h : 2 * π * I * ((-((n : ℝ) * ((j : ℝ) + o)) : ℝ) : ℂ) =
          n * (-(2 * π * I * o)) + ((-(n * j : ℕ) : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_nat_mul, ho]

/-- The termwise `T`-law of an oscillator trace.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma oscillatorTrace_one_add (o e : ℝ) (ε τ : ℂ)
    (ho : cexp (2 * π * I * o) = cexp (-(2 * π * I * o))) :
    oscillatorTrace o e ε (1 + τ) = oscillatorTrace o e (ε * cexp (2 * π * I * o)) τ := by
  refine tsum_congr fun d => ?_
  rw [qWeight_one_add, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub, exp_weight_sub o ho,
    mul_pow]
  ring

/-- `η(τ + 1) = e^{2πi/24} η(τ)`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma eta_one_add (τ : ℂ) :
    ModularForm.eta (1 + τ) = cexp (2 * π * I / 24) * ModularForm.eta τ := by
  have hq : ∀ n, ModularForm.eta_q n (1 + τ) = ModularForm.eta_q n τ := fun n => by
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h : 2 * π * I * (n + 1) * (1 + τ) =
        2 * π * I * (n + 1) * τ + ((n + 1 : ℕ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [h, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  simp only [ModularForm.eta, hq, Function.Periodic.qParam, ← mul_assoc, ← exp_add]
  congr 2
  push_cast; ring

/-- `Z_R(τ + 1) = Z_R(τ)`: the spins `h - h̄ = nm` are integers.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma gaussian_one_add (R : ℝ) (τ : ℂ) :
    FreeBoson.partitionFunction R (1 + τ) = FreeBoson.partitionFunction R τ := by
  refine tsum_congr fun p => ?_
  obtain ⟨nm, hnm⟩ := p.2
  have hu : ∀ x : ℝ, FreeBoson.u1Character x (1 + τ) =
      cexp (π * I * (x : ℂ) ^ 2) * cexp (-(2 * π * I / 24)) * FreeBoson.u1Character x τ := by
    intro x
    rw [FreeBoson.u1Character, FreeBoson.u1Character, eta_one_add,
      show π * I * (1 + τ) * (x : ℂ) ^ 2 = π * I * x ^ 2 + π * I * τ * x ^ 2 by ring, exp_add,
      mul_div_mul_comm, div_eq_mul_inv (cexp _), ← exp_neg, mul_assoc]
  have hc : cexp (-(2 * π * I / 24)) * starRingEnd ℂ (cexp (-(2 * π * I / 24))) = 1 := by
    rw [← exp_conj, ← exp_add]
    convert exp_zero using 2
    simp only [map_neg, map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
    ring
  have hp : cexp (π * I * ((p : ℝ × ℝ).1 : ℂ) ^ 2) *
      starRingEnd ℂ (cexp (π * I * ((p : ℝ × ℝ).2 : ℂ) ^ 2)) = 1 := by
    rw [← exp_conj, ← exp_add, ← hnm]
    simp only [map_mul, map_pow, conj_ofReal, conj_I]
    obtain ⟨n, m⟩ := nm
    simp only [FreeBoson.momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hR : R = 0
    · subst hR; simp
    · have h : π * I * (((n : ℝ) / R + (m : ℝ) * R / 2 : ℝ) : ℂ) ^ 2 +
          π * -I * (((n : ℝ) / R - (m : ℝ) * R / 2 : ℝ) : ℂ) ^ 2 =
          ((n * m : ℤ) : ℂ) * (2 * π * I) := by
        have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
        push_cast; field_simp; ring
      rw [h, exp_int_mul_two_pi_mul_I]
  rw [hu, hu, map_mul, map_mul]
  linear_combination (FreeBoson.u1Character (p : ℝ × ℝ).1 τ *
    starRingEnd ℂ (FreeBoson.u1Character (p : ℝ × ℝ).2 τ)) *
    (cexp (-(2 * π * I / 24)) * starRingEnd ℂ (cexp (-(2 * π * I / 24))) * hp + hc)

theorem block_transformsUnder_T (R : ℝ) :
    Orbifold.TransformsUnder (block R) ModularGroup.T (fun _ _ => 1) := by
  have h2 : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, exp_pi_mul_I]
  have h2' : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = cexp (-(2 * π * I * ((1 / 2 : ℝ) : ℂ))) := by
    rw [exp_neg, h2]; norm_num
  have h1 : cexp (2 * π * I * ((1 : ℝ) : ℂ)) = 1 := by
    simp
  have h1' : cexp (2 * π * I * ((1 : ℝ) : ℂ)) = cexp (-(2 * π * I * ((1 : ℝ) : ℂ))) := by
    rw [exp_neg, h1, inv_one]
  intro g h _ τ
  rw [UpperHalfPlane.modular_T_smul, one_mul]
  simp only [Orbifold.modularRelabel, ModularGroup.coe_T]
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
  simp only [block, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [oscillatorTrace_one_add _ _ _ _ h2', oscillatorTrace_one_add _ _ _ _ h1', h1, h2,
    gaussian_one_add]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hv : (1 : ZMod 2).val = 1 := rfl
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl <;>
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b with rfl | rfl <;>
  simp [h11, hv]

/-- `∏ r_i^{d_i}` is summable over occupation numbers when `∑ r_i < ∞` and `r_i ≤ ρ < 1`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma summable_finsupp_prod_pow {ι : Type*} (r : ι → ℝ) (ρ : ℝ) (h0 : ∀ i, 0 ≤ r i)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ i, r i ≤ ρ) (hρ1 : ρ < 1) (hr : Summable r) :
    Summable fun d : ι →₀ ℕ => d.prod fun i n => r i ^ n := by
  classical
  let f : ι × ℕ → ℝ := fun x => if x.2 = 0 then 0 else r x.1 ^ x.2
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [f]; split_ifs
    · exact le_rfl
    · exact pow_nonneg (h0 _) _
  have hg : Summable fun n : ℕ => ρ ^ (n - 1) :=
    (summable_nat_add_iff 1).mp (by simpa using summable_geometric_of_lt_one hρ0 hρ1)
  have hf : Summable f := by
    refine (hr.mul_of_nonneg hg h0 fun _ => pow_nonneg hρ0 _).of_nonneg_of_le hf0 fun x => ?_
    obtain ⟨i, n⟩ := x
    simp only [f]
    split_ifs with hn
    · exact mul_nonneg (h0 i) (pow_nonneg hρ0 _)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ', Nat.succ_sub_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hρ i) m) (h0 i)
  refine ((summable_finsetProd_of_summable_nonneg hf0 hf).comp_injective
    (Finsupp.graph_injective ι ℕ)).congr fun d => ?_
  simp only [Function.comp_apply, Finsupp.graph, Finset.prod_map, Finsupp.prod, f]
  refine Finset.prod_congr rfl fun i hi => ?_
  exact if_neg (Finsupp.mem_support_iff.mp hi)

private lemma norm_qWeight (τ : ℂ) (w : ℝ × ℝ) :
    ‖qWeight τ w‖ = Real.exp (-(2 * π * τ.im * (w.1 + w.2))) := by
  simp only [qWeight, norm_mul, RCLike.norm_conj, norm_exp, ← Real.exp_add]
  congr 1
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- `q^0 = 1`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma qWeight_zero (τ : ℂ) : qWeight τ 0 = 1 := by simp [qWeight]

/-- `q^{nw} = (q^w)^n`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma qWeight_nsmul (τ : ℂ) (n : ℕ) (w : ℝ × ℝ) :
    qWeight τ (n • w) = qWeight τ w ^ n := by
  induction n with
  | zero => simp [qWeight_zero]
  | succ n ih => rw [succ_nsmul, qWeight_add, ih, pow_succ]

/-- `‖q^{L₀} q̄^{L̄₀}‖` of an oscillator state is the product over its modes.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma norm_qWeight_weight (o : ℝ) (τ : ℂ) (d : ℕ ⊕ ℕ →₀ ℕ) :
    ‖qWeight τ (Finsupp.weight (modeWeight o) d)‖ =
      d.prod fun i n => ‖qWeight τ (modeWeight o i)‖ ^ n := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp [qWeight_zero]
  | add f g hf hg =>
    rw [map_add, qWeight_add, norm_mul, hf, hg, Finsupp.prod_add_index' (fun _ => pow_zero _)
      fun _ _ _ => pow_add _ _ _]
  | single k n =>
    rw [Finsupp.weight_single, qWeight_nsmul, norm_pow]
    exact (Finsupp.prod_single_index (h := fun i n => ‖qWeight τ (modeWeight o i)‖ ^ n)
      (pow_zero _)).symm

/-- `‖q^{L₀} q̄^{L̄₀}‖` of the mode `a_{-(k+o)}` or `ā_{-(k+o)}`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma norm_qWeight_modeWeight (o : ℝ) (τ : ℂ) (i : ℕ ⊕ ℕ) :
    ‖qWeight τ (modeWeight o i)‖ =
      Real.exp (-(2 * π * τ.im * o)) * Real.exp (-(2 * π * τ.im)) ^ (Sum.elim id id i) := by
  rw [norm_qWeight, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  cases i <;> simp [modeWeight] <;> ring

/-- `‖q^{L₀} q̄^{L̄₀}‖` over all oscillator states is summable on `ℍ` for `o > 0`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma summable_norm_qWeight_weight {o : ℝ} (ho : 0 < o) (τ : ℍ) :
    Summable fun d : ℕ ⊕ ℕ →₀ ℕ => ‖qWeight τ (Finsupp.weight (modeWeight o) d)‖ := by
  set r : ℕ ⊕ ℕ → ℝ := fun i => ‖qWeight τ (modeWeight o i)‖ with hr
  have hy : 0 < (τ : ℂ).im := τ.2
  have hq : Real.exp (-(2 * π * (τ : ℂ).im)) < 1 := Real.exp_lt_one_iff.mpr (by
    have := Real.pi_pos; nlinarith)
  have hρ : Real.exp (-(2 * π * (τ : ℂ).im * o)) < 1 := Real.exp_lt_one_iff.mpr (by
    have := mul_pos (mul_pos Real.pi_pos hy) ho; linarith)
  have hgeom : Summable fun k : ℕ =>
      Real.exp (-(2 * π * (τ : ℂ).im * o)) * Real.exp (-(2 * π * (τ : ℂ).im)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hq).mul_left _
  have hrs : Summable r := Summable.sum r
    (hgeom.congr fun k => (norm_qWeight_modeWeight o τ (.inl k)).symm)
    (hgeom.congr fun k => (norm_qWeight_modeWeight o τ (.inr k)).symm)
  have hle : ∀ i, r i ≤ Real.exp (-(2 * π * (τ : ℂ).im * o)) := fun i => by
    change ‖qWeight τ (modeWeight o i)‖ ≤ _
    rw [norm_qWeight_modeWeight]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ (Real.exp_nonneg _) hq.le)
  refine (summable_finsupp_prod_pow r _ (fun _ => norm_nonneg _) (Real.exp_nonneg _) hle hρ
    hrs).congr fun d => (norm_qWeight_weight o τ d).symm

/-- Summability of the oscillator series of `oscillatorTrace` on `ℍ`, for `o > 0`, `|ε| ≤ 1`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
theorem summable_oscillatorTrace {o : ℝ} (ho : 0 < o) (e : ℝ) {ε : ℂ} (hε : ‖ε‖ ≤ 1) (τ : ℍ) :
    Summable fun d : ℕ ⊕ ℕ →₀ ℕ =>
      ε ^ d.degree * qWeight τ (Finsupp.weight (modeWeight o) d + (e - 1 / 24, e - 1 / 24)) := by
  refine Summable.of_norm_bounded ((summable_norm_qWeight_weight ho τ).mul_left
      ‖qWeight τ ((e - 1 / 24, e - 1 / 24) : ℝ × ℝ)‖) fun d => ?_
  rw [norm_mul, qWeight_add, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (pow_le_one₀ (norm_nonneg _) hε)).trans_eq (mul_comm _ _)

/-- On the imaginary axis `q^{w₁} q̄^{w₂}` is the positive real `e^{-2π Im τ (w₁ + w₂)}`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma qWeight_of_re_eq_zero {τ : ℂ} (hτ : τ.re = 0) (w : ℝ × ℝ) :
    qWeight τ w = (Real.exp (-(2 * π * τ.im * (w.1 + w.2))) : ℂ) := by
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, τ = y * I := ⟨τ.im, Complex.ext (by simp [hτ]) (by simp)⟩
  have hy : ((y : ℂ) * I).im = y := by simp
  have hx : ∀ x : ℝ, 2 * π * I * (y * I) * x = ((-(2 * π * y * x) : ℝ) : ℂ) := fun x => by
    push_cast; linear_combination (2 * π * y * x) * I_sq
  rw [hy, qWeight, hx, hx, ← ofReal_exp, ← ofReal_exp, conj_ofReal, ← ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- The untwisted insertion sign: on the imaginary axis `Z^{+-} = Tr_{untw} Π₁ q^{L₀ - 1/24} …` is
strictly smaller than the same trace without `Π₁` (fails for `ε = +1` in `Z^{+-}`).
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
theorem block_re_lt_of_re_eq_zero (R : ℝ) (τ : ℍ) (hτ : (τ : ℂ).re = 0) :
    (block R 1 (.ofAdd 1) τ).re < (oscillatorTrace 1 0 1 τ).re := by
  have hb : block R 1 (.ofAdd 1) τ = oscillatorTrace 1 0 (-1) τ := by
    simp [block, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
  set a : (ℕ ⊕ ℕ →₀ ℕ) → ℝ := fun d => Real.exp (-(2 * π * (τ : ℂ).im *
    ((Finsupp.weight (modeWeight 1) d + ((0 : ℝ) - 1 / 24, (0 : ℝ) - 1 / 24)).1 +
      (Finsupp.weight (modeWeight 1) d + ((0 : ℝ) - 1 / 24, (0 : ℝ) - 1 / 24)).2))) with ha
  have hT : ∀ ε : ℝ, oscillatorTrace 1 0 ε τ = ((∑' d, ε ^ d.degree * a d : ℝ) : ℂ) := by
    intro ε
    rw [ofReal_tsum, oscillatorTrace]
    refine tsum_congr fun d => ?_
    rw [qWeight_of_re_eq_zero hτ, ofReal_mul, ofReal_pow]
  have hs : ∀ ε : ℝ, |ε| ≤ 1 → Summable fun d => ε ^ d.degree * a d := fun ε hε => by
    refine summable_ofReal.mp ((summable_oscillatorTrace one_pos 0 (ε := ε)
      (by simpa using hε) τ).congr fun d => ?_)
    rw [qWeight_of_re_eq_zero hτ, ofReal_mul, ofReal_pow]
  have hpos : ∀ d, 0 < a d := fun d => Real.exp_pos _
  rw [hb, show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by push_cast; rfl, show ((1 : ℂ)) = ((1 : ℝ) : ℂ) by
    push_cast; rfl, hT, hT, ofReal_re, ofReal_re]
  refine (hs (-1) (by simp)).tsum_lt_tsum (i := Finsupp.single (Sum.inl 0) 1) (fun d => ?_) ?_
    (hs 1 (by simp))
  · rcases neg_one_pow_eq_or ℝ d.degree with h | h <;> rw [h, one_pow]
    linarith [hpos d]
  · simp only [Finsupp.degree_single, pow_one, one_mul, neg_mul, neg_lt_self_iff]
    exact hpos _

/-- `q^x q̄^x = |q^x|²`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma qWeight_diag (τ : ℂ) (x : ℝ) :
    qWeight τ (x, x) = (Real.exp (-(4 * π * τ.im * x)) : ℂ) := by
  rw [qWeight, mul_conj', norm_exp, ← ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
  push_cast; ring

/-- For `Im τ ≥ 1` every oscillator term is dominated by its value at `τ = i`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma norm_qWeight_weight_le {o : ℝ} (ho : 0 < o) {τ : ℂ} (hτ : 1 ≤ τ.im)
    (d : ℕ ⊕ ℕ →₀ ℕ) :
    ‖qWeight τ (Finsupp.weight (modeWeight o) d)‖ ≤
      ‖qWeight I (Finsupp.weight (modeWeight o) d)‖ := by
  rw [norm_qWeight_weight, norm_qWeight_weight]
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_qWeight_modeWeight, norm_qWeight_modeWeight, I_im]
  have hπ := Real.pi_pos
  gcongr

/-- A nontrivial oscillator term is at most `e^{-2π o Im τ}`.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
private lemma norm_qWeight_weight_le_of_ne_zero {o : ℝ} (ho : 0 < o) {τ : ℂ} (hτ : 0 ≤ τ.im)
    {d : ℕ ⊕ ℕ →₀ ℕ} (hd : d ≠ 0) :
    ‖qWeight τ (Finsupp.weight (modeWeight o) d)‖ ≤ Real.exp (-(2 * π * τ.im * o)) := by
  have hq : Real.exp (-(2 * π * τ.im)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hr : ∀ i, ‖qWeight τ (modeWeight o i)‖ ≤ Real.exp (-(2 * π * τ.im * o)) := fun i => by
    rw [norm_qWeight_modeWeight]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ (Real.exp_nonneg _) hq)
  have hr1 : ∀ i, ‖qWeight τ (modeWeight o i)‖ ≤ 1 := fun i =>
    (hr i).trans (Real.exp_le_one_iff.mpr (by
      have := mul_nonneg (mul_nonneg Real.pi_pos.le hτ) ho.le; linarith))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
  rw [norm_qWeight_weight, Finsupp.prod, ← Finset.mul_prod_erase _ _ hi]
  refine (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    (Finset.prod_le_one (fun _ _ => pow_nonneg (norm_nonneg _) _)
      fun j _ => pow_le_one₀ (norm_nonneg _) (hr1 j))).trans ?_
  exact (pow_le_of_le_one (norm_nonneg _) (hr1 i) (Finsupp.mem_support_iff.mp hi)).trans (hr i)

/-- The twisted ground state: `e^{4π Im τ (1/16 - 1/24)} Z^{-+}(τ) → 2` as `Im τ → ∞`, the
leading term `2 (q q̄)^{1/16 - 1/24}` of two `ℤ₂`-even ground states `σ₁, σ₂` of weight
`(1/16, 1/16)` (fails if the ground weight is not `1/16` or the factor `2` is dropped).
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
theorem tendsto_block_twisted (R : ℝ) :
    Filter.Tendsto (fun τ : ℍ =>
        (Real.exp (4 * π * τ.im * (1 / 16 - 1 / 24)) : ℂ) * block R (.ofAdd 1) 1 τ)
      UpperHalfPlane.atImInfty (nhds 2) := by
  have ho : (0 : ℝ) < 1 / 2 := by norm_num
  set W : (ℕ ⊕ ℕ →₀ ℕ) →+ ℝ × ℝ := Finsupp.weight (modeWeight (1 / 2)) with hW
  have hfun : ∀ τ : ℍ, (Real.exp (4 * π * τ.im * (1 / 16 - 1 / 24)) : ℂ) *
      block R (.ofAdd 1) 1 τ = 2 * ∑' d, qWeight τ (W d) := fun τ => by
    have hb : block R (.ofAdd 1) 1 τ = 2 * oscillatorTrace (1 / 2) (1 / 16) 1 τ := by
      simp [block, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
    rw [hb, oscillatorTrace]
    simp_rw [one_pow, one_mul, qWeight_add, qWeight_diag]
    rw [tsum_mul_right, UpperHalfPlane.coe_im, hW]
    have hAB : (Real.exp (4 * π * τ.im * (1 / 16 - 1 / 24)) : ℂ) *
        (Real.exp (-(4 * π * τ.im * (1 / 16 - 1 / 24))) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination
      (2 * ∑' d : ℕ ⊕ ℕ →₀ ℕ, qWeight τ (Finsupp.weight (modeWeight (1 / 2)) d)) * hAB
  simp_rw [hfun]
  suffices h : Filter.Tendsto (fun τ : ℍ => ∑' d, qWeight τ (W d)) UpperHalfPlane.atImInfty
      (nhds 1) by
    simpa using h.const_mul (2 : ℂ)
  have hlim : ∑' d : ℕ ⊕ ℕ →₀ ℕ, (if d = 0 then (1 : ℂ) else 0) = 1 := tsum_ite_eq 0 1
  rw [← hlim]
  have him : Filter.Tendsto (fun τ : ℍ => τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
    Filter.tendsto_comap
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun d => ‖qWeight I (W d)‖) ?_ (fun d => ?_) ?_
  · exact summable_norm_qWeight_weight ho UpperHalfPlane.I
  · by_cases hd : d = 0
    · simp [hd, qWeight_zero]
    · rw [if_neg hd]
      refine squeeze_zero_norm (fun τ => norm_qWeight_weight_le_of_ne_zero ho τ.2.le hd) ?_
      have : Filter.Tendsto (fun τ : ℍ => τ.im * (2 * π * (1 / 2))) UpperHalfPlane.atImInfty
          Filter.atTop := him.atTop_mul_const (by positivity)
      refine (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp this)).congr
        fun τ => ?_
      simp only [Function.comp_apply, UpperHalfPlane.coe_im]
      ring_nf
  · filter_upwards [(UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz => hz⟩] with τ hτ d
    exact norm_qWeight_weight_le ho hτ d

end FreeBoson.ZTwoOrbifold

namespace Orbifold

/-- `ω² = -1 - ω`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma omega_sq : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold eisensteinOmega
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq

/-- `ω` is a primitive cube root of unity.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem eisensteinOmega_cube : eisensteinOmega ^ 3 = 1 ∧ eisensteinOmega ≠ 1 := by
  refine ⟨by linear_combination (eisensteinOmega - 1) * omega_sq, fun h => ?_⟩
  have := congrArg Complex.im h
  simp [eisensteinOmega] at this

/-- `ω = e^{2πi/3}` (not the conjugate root `e^{-2πi/3}`), for the reused constant
`Complex.eisensteinOmega`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem eisensteinOmega_eq_exp : Complex.eisensteinOmega = cexp (2 * π * I / 3) := by
  have h : 2 * π * I / 3 = ((π - π / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, eisensteinOmega]
  push_cast; ring

/-- `ω^k x ∈ Λ ↔ x ∈ Λ`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma omega_pow_mul_mem_iff (k : ℕ) (x : ℂ) :
    eisensteinOmega ^ k * x ∈ eisensteinLattice ↔ x ∈ eisensteinLattice := by
  have h1 : ∀ y, y ∈ eisensteinLattice → eisensteinOmega * y ∈ eisensteinLattice := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    refine Submodule.mem_span_pair.mpr ⟨-b, a - b, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_sub]
    linear_combination (-(b : ℂ)) * omega_sq
  have hk : ∀ k : ℕ, ∀ y, y ∈ eisensteinLattice → eisensteinOmega ^ k * y ∈ eisensteinLattice := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro y hy; rw [pow_succ, mul_assoc]; exact ih _ (h1 y hy)
  refine ⟨fun h => ?_, hk k x⟩
  have := hk (2 * k) _ h
  rwa [← mul_assoc, ← pow_add, show 2 * k + k = 3 * k by ring, pow_mul,
    eisensteinOmega_cube.1, one_pow, one_mul] at this

/-- `Λ` is the additive group of the Eisenstein integers `ℤ[ω] = Complex.eisensteinIntegers`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem eisensteinLattice_toAddSubgroup :
    eisensteinLattice.toAddSubgroup = Complex.eisensteinIntegers.toAddSubgroup := by
  have hmul : ∀ x y, x ∈ eisensteinLattice → y ∈ eisensteinLattice →
      x * y ∈ eisensteinLattice := by
    intro x y hx hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    have hωy := (omega_pow_mul_mem_iff 1 y).mpr hy
    rw [pow_one] at hωy
    convert add_mem (eisensteinLattice.smul_mem a hy) (eisensteinLattice.smul_mem b hωy) using 1
    simp only [zsmul_eq_mul]; ring
  ext x
  simp only [Submodule.mem_toAddSubgroup, Subring.mem_toAddSubgroup]
  constructor
  · intro hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    simp only [zsmul_eq_mul, mul_one]
    exact add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ b) (Subring.subset_closure rfl))
  · intro hx
    induction hx using Subring.closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact Submodule.subset_span (by simp)
    | zero => exact zero_mem _
    | one => exact Submodule.subset_span (by simp)
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
    | mul x y _ _ hx hy => exact hmul x y hx hy

/-- `1` and `ω` are `ℝ`-linearly independent, since `Im ω = √3/2 ≠ 0`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma linearIndependent_one_eisensteinOmega :
    LinearIndependent ℝ ![1, eisensteinOmega] := by
  refine LinearIndependent.pair_iff.mpr fun s t h => ?_
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [eisensteinOmega] at hre him
  subst him
  simpa using hre

/-- `Λ` is Mathlib's period lattice `PeriodPair.lattice` of the period pair `(1, ω)`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem eisensteinLattice_eq_periodPair_lattice :
    eisensteinLattice =
      (⟨1, eisensteinOmega, linearIndependent_one_eisensteinOmega⟩ : PeriodPair).lattice :=
  rfl

/-- A linear functional sending `Λ³` into `Λ` gives an invariant of the relation.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma rel_mem_iff {z w : Fin 3 → ℂ} (h : zManifoldRel z w) (f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ l : Fin 3 → ℂ, (∀ i, l i ∈ eisensteinLattice) → f l ∈ eisensteinLattice) :
    (f z ∈ eisensteinLattice) = (f w ∈ eisensteinLattice) := by
  obtain ⟨k, l, hl, rfl⟩ := h
  rw [map_add, map_smul, smul_eq_mul, Submodule.add_mem_iff_left _ (hf l hl),
    omega_pow_mul_mem_iff]

/-- The rotation `ω` (diagonally) and the lattice translations are identified.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem mk_rotate_translate (z l : Fin 3 → ℂ) (hl : ∀ i, l i ∈ eisensteinLattice) :
    ZManifold.mk (eisensteinOmega • z) = ZManifold.mk z ∧ ZManifold.mk (z + l) = ZManifold.mk z :=
  ⟨(Quot.sound ⟨1, 0, fun _ => zero_mem _, by simp⟩).symm,
    (Quot.sound ⟨0, l, hl, by simp⟩).symm⟩

/-- The half-period point `(1/2, 0, 0)` is not identified with the origin.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem mk_zero_ne_half :
    ZManifold.mk 0 ≠ ZManifold.mk (Pi.single 0 (1 / 2)) := by
  intro h
  have h' := congrArg (Quot.lift (fun z : Fin 3 → ℂ => z 0 ∈ eisensteinLattice)
    fun _ _ hab => rel_mem_iff hab (LinearMap.proj 0) fun l hl => hl 0) h
  simp only [ZManifold.mk, Pi.zero_apply, zero_mem, Pi.single_eq_same, eq_iff_iff, true_iff] at h'
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h'
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  simp [eisensteinOmega, zsmul_eq_mul] at hre him
  subst him
  have : (2 * a : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * a : ℝ) = 1)
  omega

/-- The action is diagonal: rotating only the first factor of `(1/2, 1/2, 0)` gives a different
point.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem mk_ne_rotate_first :
    ZManifold.mk ![1 / 2, 1 / 2, 0] ≠ ZManifold.mk ![eisensteinOmega / 2, 1 / 2, 0] := by
  intro h
  let f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0 -
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1
  have h' := congrArg (Quot.lift (fun z : Fin 3 → ℂ => f z ∈ eisensteinLattice)
    fun _ _ hab => rel_mem_iff hab f fun l hl => sub_mem (hl 0) (hl 1)) h
  simp [f, ZManifold.mk] at h'
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h'
  have him := congrArg Complex.im hab
  simp [eisensteinOmega, zsmul_eq_mul] at him
  have hs : 0 < Real.sqrt 3 := by positivity
  have : (2 * b : ℤ) = 1 := by
    have : ((2 * b : ℝ) - 1) * Real.sqrt 3 = 0 := by linarith
    exact_mod_cast (by linarith [(mul_eq_zero.mp this).resolve_right hs.ne'] : (2 * b : ℝ) = 1)
  omega

/-- The topology is a quotient topology: the projection from `ℂ³` is continuous.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem continuous_mk : Continuous ZManifold.mk :=
  continuous_quot_mk

/-- `ω^n` on the torus.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma torusRotation_iterate_mk (n : ℕ) (c : ℂ) :
    torusRotation^[n] (c : EisensteinTorus) =
      ((eisensteinOmega ^ n * c : ℂ) : EisensteinTorus) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    rfl

/-- `torusRotation` is the rotation `z ↦ e^{2πi/3} z` (not by the conjugate root).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem torusRotation_mk (c : ℂ) :
    torusRotation (c : EisensteinTorus) = ((cexp (2 * π * I / 3) * c : ℂ) : EisensteinTorus) := by
  rw [← eisensteinOmega_eq_exp]
  rfl

/-- `ω^(k mod 3) = ω^k`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma omega_pow_mod (k : ℕ) : eisensteinOmega ^ (k % 3) = eisensteinOmega ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, eisensteinOmega_cube.1, one_pow,
    mul_one]

/-- The relation `z ~ ω^k z + λ` is an equivalence relation.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
private lemma zManifoldRel_equivalence : Equivalence zManifoldRel where
  refl z := ⟨0, 0, fun _ => zero_mem _, by simp⟩
  symm := by
    rintro z w ⟨k, l, hl, rfl⟩
    refine ⟨2 * k, -(eisensteinOmega ^ (2 * k) • l), fun i => ?_, ?_⟩
    · simpa using neg_mem ((omega_pow_mul_mem_iff (2 * k) (l i)).mpr (hl i))
    · have h : eisensteinOmega ^ (2 * k) * eisensteinOmega ^ k = 1 := by
        rw [← pow_add, show 2 * k + k = 3 * k by ring, pow_mul, eisensteinOmega_cube.1, one_pow]
      rw [smul_add, smul_smul, h, one_smul]; abel
  trans := by
    rintro z w u ⟨k, l, hl, rfl⟩ ⟨j, l', hl', rfl⟩
    refine ⟨j + k, eisensteinOmega ^ j • l + l', fun i => ?_, ?_⟩
    · exact add_mem ((omega_pow_mul_mem_iff j (l i)).mpr (hl i)) (hl' i)
    · rw [smul_add, smul_smul, ← pow_add, add_assoc]

/-- `ZManifold.mk` factors through `(T²)³` and identifies exactly the orbits of the diagonal `ℤ₃`
action: two points of `ℂ³` give the same point iff their images in `(ℂ/Λ)³` lie in one orbit.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem mk_eq_mk_iff (z w : Fin 3 → ℂ) :
    ZManifold.mk z = ZManifold.mk w ↔
      ∃ g : Multiplicative (ZMod 3),
        g • (fun i => (z i : EisensteinTorus)) = fun i => (w i : EisensteinTorus) := by
  have hsmul : ∀ (g : Multiplicative (ZMod 3)) (i : Fin 3),
      (g • (fun i => (z i : EisensteinTorus))) i =
        ((eisensteinOmega ^ (Multiplicative.toAdd g).val * z i : ℂ) : EisensteinTorus) :=
    fun g i => torusRotation_iterate_mk _ _
  constructor
  · intro h
    obtain ⟨k, l, hl, rfl⟩ := zManifoldRel_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h)
    refine ⟨Multiplicative.ofAdd (k : ZMod 3), funext fun i => ?_⟩
    rw [hsmul, toAdd_ofAdd, ZMod.val_natCast, omega_pow_mod, QuotientAddGroup.eq]
    simpa using hl i
  · rintro ⟨g, hg⟩
    refine Quot.eqvGen_sound (zManifoldRel_equivalence.eqvGen_iff.mpr ?_)
    refine ⟨(Multiplicative.toAdd g).val, w - eisensteinOmega ^ (Multiplicative.toAdd g).val • z,
      fun i => ?_, by abel⟩
    have := congrFun hg i
    rw [hsmul, QuotientAddGroup.eq] at this
    simpa [sub_eq_neg_add] using this

/-- `ZManifold` is the orbit space `(T² × T² × T²)/ℤ₃`, compatibly with the projections from `ℂ³`.
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
theorem exists_equiv_orbitRel_quotient :
    ∃ e : ZManifold ≃
        MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 3 → EisensteinTorus),
      ∀ z, e (ZManifold.mk z) =
        Quotient.mk (MulAction.orbitRel _ _) (fun i => (z i : EisensteinTorus)) := by
  let f : ZManifold →
      MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 3 → EisensteinTorus) :=
    Quot.lift (fun z => Quotient.mk (MulAction.orbitRel _ _) (fun i => (z i : EisensteinTorus)))
      fun z w h => by
      obtain ⟨g, hg⟩ := (mk_eq_mk_iff z w).mp (Quot.sound h)
      exact Quotient.sound
        ((MulAction.orbitRel _ _).iseqv.symm (MulAction.orbitRel_apply.mpr ⟨g, hg⟩))
  refine ⟨Equiv.ofBijective f ⟨fun a b hab => ?_, fun x => ?_⟩, fun z => rfl⟩
  · induction a using Quot.ind with | _ z => ?_
    induction b using Quot.ind with | _ w => ?_
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hab)
    exact ((mk_eq_mk_iff w z).mpr ⟨g, hg⟩).symm
  · induction x using Quotient.inductionOn with | _ x => ?_
    choose c hc using fun i => QuotientAddGroup.mk_surjective (x i)
    exact ⟨ZManifold.mk c, congrArg _ (funext hc)⟩

end Orbifold

namespace ComplementaryLemmas.TwistFieldProduct

open FreeBoson FreeBoson.ZTwoOrbifold

/-- The square `c_{n,m}²`, the weight of the channel `V⁺_{nm}` in the four-point function of twist
fields, is the number `2 · 16^{-h_{nm} - h̄_{nm}}` recorded for (6.35).
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem opeCoeff_sq (R : ℝ) {nm : ℤ × ℤ} (h : nm ≠ 0) : opeCoeff R nm ^ 2 =
    2 * 16 ^ (-((conformalWeight R nm).1 + (conformalWeight R nm).2)) := by
  rw [opeCoeff, if_neg h, mul_pow, Real.sq_sqrt (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), mul_comm _ ((2 : ℕ) : ℝ), Real.rpow_mul (by norm_num)]
  norm_num

/-- The weights of `V⁺_{n,2l}` add up to `n² / R² + l² R²`.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem conformalWeight_add (R : ℝ) (n l : ℤ) :
    (conformalWeight R (n, 2 * l)).1 + (conformalWeight R (n, 2 * l)).2 =
      n ^ 2 / R ^ 2 + l ^ 2 * R ^ 2 := by
  simp only [conformalWeight, momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  ring

/-- At `R = 1` the orbifold is two copies of the Ising model, `σ₁` is the spin field of the first
copy, and the energy fields of the two copies are `(V⁺_{0,2} ± V⁺_{1,0})/√2`. In the product
`σ₁ σ₁` the energy field of the first copy has the coefficient `1/2` of the Ising model, and that of
the second copy does not occur.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem opeCoeff_ising : (opeCoeff 1 (0, 2) + opeCoeff 1 (1, 0)) / √2 = 1 / 2 ∧
    (opeCoeff 1 (0, 2) - opeCoeff 1 (1, 0)) / √2 = 0 := by
  have h : opeCoeff 1 (0, 2) = √2 / 4 := by
    have h1 := conformalWeight_add 1 0 1
    norm_num at h1
    rw [opeCoeff, if_neg (by decide), h1, Real.rpow_neg_one, div_eq_mul_inv]
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  rw [h, opeCoeff_one_one_zero]
  exact ⟨by field_simp; norm_num, by rw [sub_self, zero_div]⟩

/-- The four-point function `⟨σ₁ σ₁ σ₁ σ₁⟩` at a real cross-ratio `x` of nome `q = e^{-πt}`, without
the factor `(x (1 - x))^{-1/4} ϑ₃(q)⁻²` common to its channels: the sum over the fields `V⁺_{n,2l}`
of the product `σ₁ σ₁` of `c² (16 q)^{h + h̄}`, where `V⁺_{n,2l} = V⁺_{-n,-2l}` is counted once.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
def channelSum (R t : ℝ) : ℝ :=
  ∑' nl : ℤ × ℤ, (if nl = 0 then 1 else 1 / 2) * opeCoeff R (nl.1, 2 * nl.2) ^ 2 *
    (16 * Real.exp (-π * t)) ^
      ((conformalWeight R (nl.1, 2 * nl.2)).1 + (conformalWeight R (nl.1, 2 * nl.2)).2)

/-- A Gaussian is summable over the integers.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem summable_gauss {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-π * a * (n : ℝ) ^ 2) := by
  refine ((summable_jacobiTheta₂_term_iff 0 (a * I)).2 (by simpa using ha)).norm.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  simp
  ring_nf

/-- The sum over the channels is a product of two theta constants.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem channelSum_eq {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    channelSum R t = (∑' n : ℤ, Real.exp (-π * (t / R ^ 2) * (n : ℝ) ^ 2)) *
      ∑' l : ℤ, Real.exp (-π * (t * R ^ 2) * (l : ℝ) ^ 2) := by
  rw [tsum_mul_tsum_of_summable_norm (summable_gauss (by positivity)).norm
    (summable_gauss (by positivity)).norm]
  refine tsum_congr fun ⟨n, l⟩ => ?_
  dsimp only
  rw [conformalWeight_add, ← Real.exp_add]
  by_cases h : ((n, l) : ℤ × ℤ) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h
    simp [opeCoeff]
  · have h' : ((n, 2 * l) : ℤ × ℤ) ≠ 0 := fun h0 => h (by
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
      exact Prod.mk_eq_zero.2 ⟨h1, by omega⟩)
    rw [if_neg h, opeCoeff_sq R h', conformalWeight_add,
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_neg (by norm_num)]
    have h16 : (16 : ℝ) ^ ((n : ℝ) ^ 2 / R ^ 2 + l ^ 2 * R ^ 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [show ∀ a b : ℝ, 1 / 2 * (2 * a⁻¹) * (a * b) = a⁻¹ * a * b by intros; ring,
      inv_mul_cancel₀ h16, one_mul]
    congr 1
    ring

/-- Crossing symmetry: exchanging two of the four twist fields in `⟨σ₁ σ₁ σ₁ σ₁⟩` replaces the
cross-ratio `x` by `1 - x`, so `t` by `1/t`, and the common factor of the channels by `1/t` times
itself; the coefficients `c_{n,m}` make the four-point function invariant, at every radius.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
theorem channelSum_inv {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    channelSum R t⁻¹ = t * channelSum R t := by
  rw [channelSum_eq hR (inv_pos.2 ht), channelSum_eq hR ht,
    Real.tsum_exp_neg_mul_int_sq (show 0 < t / R ^ 2 by positivity),
    Real.tsum_exp_neg_mul_int_sq (show 0 < t * R ^ 2 by positivity)]
  have h1 (n : ℤ) : -π / (t / R ^ 2) * (n : ℝ) ^ 2 = -π * (t⁻¹ * R ^ 2) * (n : ℝ) ^ 2 := by
    field_simp
  have h2 (n : ℤ) : -π / (t * R ^ 2) * (n : ℝ) ^ 2 = -π * (t⁻¹ / R ^ 2) * (n : ℝ) ^ 2 := by
    field_simp
  simp only [h1, h2]
  have h3 : (t / R ^ 2) ^ (1 / 2 : ℝ) * (t * R ^ 2) ^ (1 / 2 : ℝ) = t := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show t / R ^ 2 * (t * R ^ 2) = t ^ 2 by field_simp, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le]
  have h4 : t * (1 / (t / R ^ 2) ^ (1 / 2 : ℝ) * (1 / (t * R ^ 2) ^ (1 / 2 : ℝ))) = 1 := by
    rw [one_div_mul_one_div, h3, mul_one_div_cancel ht.ne']
  linear_combination -((∑' n : ℤ, Real.exp (-π * (t⁻¹ / R ^ 2) * (n : ℝ) ^ 2)) *
    ∑' n : ℤ, Real.exp (-π * (t⁻¹ * R ^ 2) * (n : ℝ) ^ 2)) * h4

end ComplementaryLemmas.TwistFieldProduct
