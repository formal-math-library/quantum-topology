import Canon.Bridge.Proofs.HenningsSmall.Evaluation
import Canon.Bridge.Proofs.HenningsSmall.SmallElements
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep
import Canon.QuantumGroup.SmallSlTwoInvariant
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient

/-!
# Left integrals on `u_ζ(sl₂)` at the powers of the ribbon element

For a non-zero left integral `λ` there is `c ≠ 0` with `λ(r^(±1)) = ∓ c tr_q^ω(r^(±1))`, and
`λ(z r^(-f)) = f c tr_q^ω(z r^(-f))` for `z` in the image of the centre of `U'` and
`λ(z (r^(-ℓ) - 1)) = ℓ c tr_q^ω(z)` for all central `z`. The powers `r^(±ℓ) - 1` square to zero.

## Main results

* `QuantumGroup.SmallSlTwo.exists_integral_values`: the constant and the four identities.
* `QuantumGroup.SmallSlTwo.integral_zpow_step`: the resulting recursion in the power of `r`.
* `QuantumGroup.SmallSlTwo.zpow_order_sub_one_mul_self`: `(r^(±ℓ) - 1)² = 0`.
* `QuantumGroup.SmallSlTwo.integral_K_sq_mul`: `λ(K⁻² z) = λ(z)` for central `z`.
-/

noncomputable section

open HenningsSmall
open UqSl2 (toSmall gen Gen SmallU TruncU truncToSmall ribbonV)

namespace QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] {ζ : kˣ} {ℓ : ℕ} [NeZero ℓ]
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] isSmallRoot

/-- The quantum trace in `ω` on the centre. -/
theorem omegaTrace_ofQuotient (hℓ : 3 ≤ ℓ) {z : SmallU ζ ℓ} (hz : ∀ x, Commute z x) :
    omegaTrace ζ ℓ (ofQuotient ζ ℓ z) = omegaValue ζ ℓ hζ.out z := by
  have e := eq_weightZeroElt_cartanCoeff hζ.out hodd.out hz
  rw [omegaTrace_of_scalar ζ ℓ (c := fun i => cartanCoeff ζ hζ.out z 0 ((2 * i : ℕ) : ZMod ℓ))
    fun i hi => by
      show smallSimple ζ ℓ (2 * i) hi z = _
      conv_lhs => rw [e]
      exact smallSimple_weightZeroElt ζ ℓ _ hi fun x => e ▸ hz x, omegaValue_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (2 * (i : ℤ) + 1) = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring,
    balancedInt_eq_quantumNumber hℓ, mul_comm]

omit [NeZero ℓ] in
/-- A left integral read on the quotient of `U_q(sl₂)` is a left integral. -/
theorem isLeftIntegralOn_comp_ofQuotient {lam : SmallSlTwo ζ ℓ →ₗ[k] k}
    (h : Hopf.IsLeftIntegralOn k lam) :
    Hopf.IsLeftIntegralOn k (lam ∘ₗ (ofQuotient ζ ℓ).toLinearMap) := by
  intro a
  refine (algEquivQuotient ζ ℓ).symm.injective ?_
  show ofQuotient ζ ℓ _ = ofQuotient ζ ℓ _
  rw [map_smul, map_one]
  refine Eq.trans ?_ (h (ofQuotient ζ ℓ a))
  rw [comul_ofQuotient]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A left integral is a multiple of the top form. -/
theorem exists_comp_ofQuotient_eq_smul {lam : SmallSlTwo ζ ℓ →ₗ[k] k}
    (h : Hopf.IsLeftIntegralOn k lam) :
    ∃ s : k, (lam ≠ 0 → s ≠ 0) ∧ ∀ a, lam (ofQuotient ζ ℓ a) = s * topForm ζ hζ.out a := by
  obtain ⟨s, hs⟩ := exists_eq_smul_topForm hζ.out (isLeftIntegralOn_comp_ofQuotient h)
  have e : ∀ a, lam (ofQuotient ζ ℓ a) = s * topForm ζ hζ.out a := fun a => by
    simpa using LinearMap.congr_fun hs a
  refine ⟨s, fun h0 hs0 => h0 (LinearMap.ext fun x => ?_), e⟩
  obtain ⟨a, rfl⟩ := ofQuotient_surjective ζ ℓ x
  rw [e, hs0, zero_mul, LinearMap.zero_apply]

/-- `λ(K⁻² z) = λ(z)` on the centre. -/
theorem integral_K_sq_mul (hℓ : 3 ≤ ℓ) {lam : SmallSlTwo ζ ℓ →ₗ[k] k}
    (h : Hopf.IsLeftIntegralOn k lam) {z : SmallSlTwo ζ ℓ} (hz : ∀ x, z * x = x * z) :
    lam (K ζ ℓ ^ (ℓ - 1) * (K ζ ℓ ^ (ℓ - 1) * z)) = lam z := by
  obtain ⟨s, -, hs⟩ := exists_comp_ofQuotient_eq_smul h
  obtain ⟨a, rfl⟩ := ofQuotient_surjective ζ ℓ z
  have hac : ∀ x, Commute a x := fun x => (algEquivQuotient ζ ℓ).symm.injective (by
    show ofQuotient ζ ℓ (a * x) = ofQuotient ζ ℓ (x * a)
    rw [map_mul, map_mul, hz])
  obtain ⟨p, hp, rfl⟩ := exists_isHarishChandra hζ.out hodd.out hℓ hac
  have hK : K ζ ℓ ^ (ℓ - 1) = ofQuotient ζ ℓ (toSmall ζ ℓ (gen Gen.Kinv)) := by
    rw [ofQuotient_gen]; rfl
  rw [hK, ← map_mul, ← map_mul, hs, hs]
  congr 1
  have hq := hζ.out.pow_eq_one
  have e : toSmall ζ ℓ (gen Gen.Kinv) * (toSmall ζ ℓ (gen Gen.Kinv) * weightZeroElt ζ p) =
      weightZeroElt ζ fun a h => rootExp ζ (-2 * (h - 2 * (a : ZMod ℓ))) * p a h := by
    simp only [weightZeroElt, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
    have hi : toSmall ζ ℓ (gen Gen.Kinv) * weightMon ζ a g a =
        rootExp ζ (-(g - 2 * (a : ZMod ℓ))) • weightMon ζ a g a := by
      conv_rhs => rw [← one_mul (weightMon ζ a g a), ← UqSl2.SmallR.Kinv_mul_K' (q := ζ) (ℓ := ℓ),
        mul_assoc, K_mul_weightMon hq, mul_smul_comm, smul_smul, ← rootExp_add hq,
        neg_add_cancel, rootExp_zero, one_smul]
    rw [hi, mul_smul_comm, hi, smul_smul, smul_smul, mul_assoc, ← rootExp_add hq, mul_comm]
    congr 3
    ring
  rw [e, topForm_weightZeroElt, topForm_weightZeroElt, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  -- the recursion at the top says that this sum telescopes
  have hℓ1 : ((ℓ - 1 : ℕ) : ZMod ℓ) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hℓ2 : ((ℓ - 2 : ℕ) : ZMod ℓ) = -2 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
  have hrec : ∀ g : ZMod ℓ, quantumNumber ζ (g + 2) * p (ℓ - 1) g =
      p (ℓ - 2) (g - 2) - p (ℓ - 2) g := fun g => by
    have e1 := hp (ℓ - 2) (by omega) g
    rw [show ℓ - 2 + 1 = ℓ - 1 by omega, hℓ2, show (-2 : ZMod ℓ) + 1 = -1 by ring,
      sub_neg_eq_add, quantumNumber_neg, quantumNumber_one hζ.out hℓ] at e1
    linear_combination -e1
  have hsum : ∑ g : ZMod ℓ, quantumNumber ζ (g + 2) * p (ℓ - 1) g = 0 := by
    rw [Finset.sum_congr rfl fun g _ => hrec g, Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.subRight 2) _ _ fun g => rfl
  have hd := rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ.out hℓ
  rw [← mul_zero (-(((ζ : k) - (ζ : k)⁻¹) * rootExp ζ (-2 : ZMod ℓ))), ← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e1 : rootExp ζ (g + -2 * (g - 2 * -1)) =
      rootExp ζ (-2 : ZMod ℓ) * rootExp ζ (-(g + 2)) := by
    rw [← rootExp_add hq]; congr 1; ring
  have e2 : rootExp ζ g = rootExp ζ (-2 : ZMod ℓ) * rootExp ζ (g + 2) := by
    rw [← rootExp_add hq]; congr 1; ring
  rw [quantumNumber, hℓ1, ← mul_assoc (rootExp ζ g), ← rootExp_add hq, e1, e2]
  generalize hd' : (ζ : k) - (ζ : k)⁻¹ = d at hd
  field_simp
  ring

omit [NeZero ℓ] in
/-- `r = π(v⁻¹)`. -/
theorem ribbonElement_eq_ofQuotient :
    ribbonElement ζ ℓ = ofQuotient ζ ℓ (Ring.inverse (ribbonV ζ ℓ)) := by
  rw [← mul_one (ribbonElement ζ ℓ), ← map_one (ofQuotient ζ ℓ),
    ← Ring.mul_inverse_cancel _ (UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)), map_mul, ← mul_assoc,
    ribbonElement_mul_ofQuotient_ribbonV, one_mul]

omit [NeZero ℓ] in
/-- The integral powers of `r` as images. -/
theorem unit_ribbonElement_zpow (W : (SmallU ζ ℓ)ˣ)
    (hW : (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ)) (g : ℤ) :
    (((isUnit_ribbonElement ζ ℓ).unit ^ g : (SmallSlTwo ζ ℓ)ˣ) : SmallSlTwo ζ ℓ) =
      ofQuotient ζ ℓ ((W ^ g : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ) := by
  have e : (isUnit_ribbonElement ζ ℓ).unit =
      Units.map (ofQuotient ζ ℓ : SmallU ζ ℓ →* SmallSlTwo ζ ℓ) W := Units.ext (by
    rw [IsUnit.unit_spec, ribbonElement_eq_ofQuotient, ← hW]; rfl)
  rw [e, ← map_zpow]
  rfl

/-- `(r^(±ℓ) - 1)² = 0`. -/
theorem zpow_order_sub_one_mul_self (hℓ : 3 ≤ ℓ) :
    (ribbonElement ζ ℓ ^ ℓ - 1) * (ribbonElement ζ ℓ ^ ℓ - 1) = 0 ∧
      (Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1) * (Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1) =
        0 := by
  have key : ∀ y : SmallU ζ ℓ, (∀ x, Commute y x) →
      (∀ h, cartanCoeff ζ hζ.out (y ^ ℓ) 0 h = 1) →
      (ofQuotient ζ ℓ y ^ ℓ - 1) * (ofQuotient ζ ℓ y ^ ℓ - 1) = 0 := fun y hy h1 => by
    have hc : ∀ x, Commute (y ^ ℓ - 1) x := fun x => by
      rw [small_sub_eq]; exact ((hy x).pow_left ℓ).add_left ((Commute.one_left x).smul_left _)
    rw [← map_pow, ← map_one (ofQuotient ζ ℓ), ← map_sub, ← map_mul,
      mul_eq_zero_of_cartanCoeff hζ.out hodd.out hℓ hc hc
        (fun h => by rw [cartanCoeff_sub, h1, cartanCoeff_one, sub_self])
        (fun h => by rw [cartanCoeff_sub, h1, cartanCoeff_one, sub_self]), map_zero]
  have hu := (UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)).unit_spec
  set W := (UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)).unit⁻¹
  have hW : (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ) :=
    (Ring.inverse_of_isUnit _).symm
  rw [inverse_ribbonElement_eq_ofQuotient, ribbonElement_eq_ofQuotient]
  refine ⟨key _ commute_inverse_ribbonV fun h => ?_,
    key _ (fun x => UqSl2.ribbonV_commute x) fun h => (cartanCoeff_zpow_order hℓ hW h).2⟩
  rw [← hW]
  exact (cartanCoeff_zpow_order hℓ hW h).1

variable [CharZero k]

/-- The quantum trace in `ω` does not vanish at `r` and at `r⁻¹`. -/
theorem omegaTrace_ribbonElement_ne_zero (hℓ : 3 ≤ ℓ) :
    omegaTrace ζ ℓ (ribbonElement ζ ℓ) ≠ 0 ∧
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ≠ 0 := by
  rw [inverse_ribbonElement_eq_ofQuotient, ribbonElement_eq_ofQuotient,
    omegaTrace_ofQuotient hℓ commute_inverse_ribbonV,
    omegaTrace_ofQuotient hℓ fun x => UqSl2.ribbonV_commute x]
  refine ⟨omegaValue_inverse_ribbonV_ne_zero hℓ, fun h0 => ?_⟩
  obtain ⟨c, -, hc⟩ := topForm_mul_zpow (ζ := ζ) (ℓ := ℓ) hℓ
  set W := (UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)).unit⁻¹
  have e := hc 1 (fun x => Commute.one_left x)
    (fun P => by rw [one_mul]; exact topForm_aeval_casimir hζ.out hodd.out hℓ P) W
    (Ring.inverse_of_isUnit _).symm (-1)
  rw [one_mul, zpow_neg_one, inv_inv, IsUnit.unit_spec] at e
  exact topForm_ribbonV_ne_zero hζ.out hodd.out hℓ (by rw [e, h0, mul_zero])

/-- **The left integral at the powers of the ribbon element.** -/
theorem exists_integral_values (hℓ : 3 ≤ ℓ) {lam : SmallSlTwo ζ ℓ →ₗ[k] k}
    (h : Hopf.IsLeftIntegralOn k lam) (h0 : lam ≠ 0) :
    ∃ c : k, c ≠ 0 ∧
      lam (Ring.inverse (ribbonElement ζ ℓ)) =
        c * omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ∧
      lam (ribbonElement ζ ℓ) = -c * omegaTrace ζ ℓ (ribbonElement ζ ℓ) ∧
      (∀ x : TruncU ζ ℓ, (∀ y, Commute x y) → ∀ f : ℤ,
        lam (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
            ((isUnit_ribbonElement ζ ℓ).unit ^ (-f) : (SmallSlTwo ζ ℓ)ˣ).val) =
          (f : k) * c * omegaTrace ζ ℓ (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
            ((isUnit_ribbonElement ζ ℓ).unit ^ (-f) : (SmallSlTwo ζ ℓ)ˣ).val)) ∧
      ∀ z : SmallSlTwo ζ ℓ, (∀ x, z * x = x * z) →
        lam (z * (Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1)) =
          (ℓ : k) * c * omegaTrace ζ ℓ z := by
  obtain ⟨s, hs0, hs⟩ := exists_comp_ofQuotient_eq_smul h
  obtain ⟨c, hc0, hc⟩ := topForm_mul_zpow (ζ := ζ) (ℓ := ℓ) hℓ
  set W := (UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)).unit⁻¹ with hWd
  have hW : (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ) :=
    (Ring.inverse_of_isUnit _).symm
  have hWi : ((W⁻¹ : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ) = ribbonV ζ ℓ := by
    rw [hWd, inv_inv, IsUnit.unit_spec]
  have hWc : ∀ (g : ℤ) (x : SmallU ζ ℓ), Commute ((W ^ g : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ) x :=
    fun g x => Commute.units_zpow_left (hW.symm ▸ commute_inverse_ribbonV x) g
  have h1 : ∀ g : ℤ, lam (ofQuotient ζ ℓ ((W ^ g : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ)) =
      -((g : k) * -(s * c)) *
        omegaTrace ζ ℓ (ofQuotient ζ ℓ ((W ^ g : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ)) := fun g => by
    have e := hc 1 (fun x => Commute.one_left x)
      (fun P => by rw [one_mul]; exact topForm_aeval_casimir hζ.out hodd.out hℓ P) W hW g
    rw [one_mul] at e
    rw [hs, omegaTrace_ofQuotient hℓ (hWc g), e]
    ring
  refine ⟨-(s * c), neg_ne_zero.2 (mul_ne_zero (hs0 h0) hc0), ?_, ?_, fun x hx f => ?_,
    fun z hz => ?_⟩
  · have e := h1 (-1)
    rw [zpow_neg_one, hWi, ← inverse_ribbonElement_eq_ofQuotient] at e
    simpa using e
  · have e := h1 1
    rw [zpow_one, hW, ← ribbonElement_eq_ofQuotient] at e
    simpa using e
  · have hxc : ∀ y, Commute (truncToSmall ζ ℓ x) y := fun y => by
      obtain ⟨b, rfl⟩ := UqSl2.TruncU.truncToSmall_surjective y
      exact (hx b).map _
    rw [unit_ribbonElement_zpow W hW, ← map_mul, hs,
      omegaTrace_ofQuotient hℓ fun y => (hxc y).mul_left (hWc _ y),
      hc _ hxc (fun P => topForm_truncToSmall_mul_aeval hζ.out hℓ (hx _) P) W hW (-f)]
    push_cast
    ring
  · obtain ⟨a, rfl⟩ := ofQuotient_surjective ζ ℓ z
    have hac : ∀ x, Commute a x := fun x => (algEquivQuotient ζ ℓ).symm.injective (by
      show ofQuotient ζ ℓ (a * x) = ofQuotient ζ ℓ (x * a)
      rw [map_mul, map_mul, hz])
    have hvc : ∀ x, Commute (ribbonV ζ ℓ ^ ℓ - 1) x := fun x => by
      rw [small_sub_eq]
      exact ((UqSl2.ribbonV_commute x).pow_left ℓ).add_left ((Commute.one_left x).smul_left _)
    have hwc : ∀ x, Commute (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1) x := fun x => by
      rw [small_sub_eq]
      exact ((commute_inverse_ribbonV x).pow_left ℓ).add_left ((Commute.one_left x).smul_left _)
    have e : ribbonV ζ ℓ ^ ℓ - 1 = (-1 : k) • (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1) := by
      have hwv : Ring.inverse (ribbonV ζ ℓ) ^ ℓ * ribbonV ζ ℓ ^ ℓ = 1 := by
        rw [← (commute_inverse_ribbonV _).mul_pow,
          Ring.inverse_mul_cancel _ UqSl2.ribbonV_isUnit, one_pow]
      have e0 := mul_eq_zero_of_cartanCoeff hζ.out hodd.out hℓ hwc hvc
        (fun h => by
          rw [cartanCoeff_sub, ← hW, (cartanCoeff_zpow_order hℓ hW h).1, cartanCoeff_one, sub_self])
        (fun h => by
          rw [cartanCoeff_sub, (cartanCoeff_zpow_order hℓ hW h).2, cartanCoeff_one, sub_self])
      rw [small_sub_eq, small_sub_eq, add_mul, mul_add, mul_add, hwv, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, one_mul, one_mul, mul_one] at e0
      refine sub_eq_zero.1 ?_
      rw [small_sub_eq, small_sub_eq, small_sub_eq]
      calc _ = (-1 : k) • (0 : SmallU ζ ℓ) := by rw [← e0]; module
        _ = 0 := smul_zero _
    rw [inverse_ribbonElement_eq_ofQuotient, ← map_pow, ← map_one (ofQuotient ζ ℓ), ← map_sub,
      ← map_mul, hs, e, mul_smul_comm, map_smul, topForm_mul_pow_order_sub_one hℓ hc hac,
      omegaTrace_ofQuotient hℓ hac, smul_eq_mul]
    ring

/-- The recursion of the left integral in the powers of `r`, on the image of the centre
of `U'`. -/
theorem integral_zpow_step (hℓ : 3 ≤ ℓ) {lam : SmallSlTwo ζ ℓ →ₗ[k] k}
    (h : Hopf.IsLeftIntegralOn k lam) {x : TruncU ζ ℓ} (hx : ∀ y, Commute x y) (f : ℤ) :
    (ℓ : k) * lam (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
        ((isUnit_ribbonElement ζ ℓ).unit ^ (-f) : (SmallSlTwo ζ ℓ)ˣ).val) =
      (f : k) * (lam (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
          ((isUnit_ribbonElement ζ ℓ).unit ^ (-f - ℓ) : (SmallSlTwo ζ ℓ)ˣ).val) -
        lam (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
          ((isUnit_ribbonElement ζ ℓ).unit ^ (-f) : (SmallSlTwo ζ ℓ)ˣ).val)) := by
  by_cases h0 : lam = 0
  · simp [h0]
  obtain ⟨c, -, -, -, hkey, -⟩ := exists_integral_values hℓ h h0
  set W := (UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)).unit⁻¹
  have hW : (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ) :=
    (Ring.inverse_of_isUnit _).symm
  have hWc : ∀ (g : ℤ) (x : SmallU ζ ℓ), Commute ((W ^ g : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ) x :=
    fun g x => Commute.units_zpow_left (hW.symm ▸ commute_inverse_ribbonV x) g
  have hxc : ∀ y, Commute (truncToSmall ζ ℓ x) y := fun y => by
    obtain ⟨b, rfl⟩ := UqSl2.TruncU.truncToSmall_surjective y
    exact (hx b).map _
  have hper : ∀ g : ℤ, omegaTrace ζ ℓ (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
      ((isUnit_ribbonElement ζ ℓ).unit ^ (g - ℓ) : (SmallSlTwo ζ ℓ)ˣ).val) =
      omegaTrace ζ ℓ (ofQuotient ζ ℓ (truncToSmall ζ ℓ x) *
        ((isUnit_ribbonElement ζ ℓ).unit ^ g : (SmallSlTwo ζ ℓ)ˣ).val) := fun g => by
    rw [unit_ribbonElement_zpow W hW, unit_ribbonElement_zpow W hW, ← map_mul, ← map_mul,
      omegaTrace_ofQuotient hℓ fun y => (hxc y).mul_left (hWc _ y),
      omegaTrace_ofQuotient hℓ fun y => (hxc y).mul_left (hWc _ y)]
    refine omegaValue_congr _ fun a => ?_
    rw [cartanCoeff_mul hζ.out hodd.out hxc (hWc _),
      cartanCoeff_mul hζ.out hodd.out hxc (hWc _)]
    congr 1
    conv_rhs => rw [← sub_add_cancel g (ℓ : ℤ), zpow_add, Units.val_mul,
      cartanCoeff_mul hζ.out hodd.out (hWc _) (hWc _), zpow_natCast, Units.val_pow_eq_pow_val,
      (cartanCoeff_zpow_order hℓ hW a).1, mul_one]
  have e1 := hkey x hx f
  have e2 := hkey x hx (f + ℓ)
  rw [show -(f + (ℓ : ℤ)) = -f - ℓ by ring, hper] at e2
  rw [e1, e2]
  push_cast
  ring

end QuantumGroup.SmallSlTwo

end
