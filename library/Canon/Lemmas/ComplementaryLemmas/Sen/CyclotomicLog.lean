import Canon.Lemmas.ComplementaryLemmas.Sen.Logarithm
import Canon.NumberTheory.PAdicHodge.Sen.Decompletion

/-!
# The logarithm of the cyclotomic character

`log ∘ χ` is a continuous additive character of the Galois group.
-/

open Filter Topology

namespace ComplementaryLemmas.Sen

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `(p-1)`-st power of a `p`-adic unit is close to `1`. -/
theorem norm_unit_pow_sub_one_le (u : ℤ_[p]ˣ) :
    ‖((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1‖ ≤ ‖(p : ℚ_[p])‖ := by
  have h0 : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := (u.isUnit.map PadicInt.toZMod).ne_zero
  have hm : (u : ℤ_[p]) ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card_sub_one_eq_one h0, map_one, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨x, hx⟩ := hm
  have h : ((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1 = p * (x : ℚ_[p]) := by
    have := congrArg (Subtype.val) hx
    push_cast at this
    exact this
  rw [h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) x.2

/-- The Iwasawa logarithm of a `p`-adic unit `u` is the limit of `(u^{m!} - 1)/m!`. -/
theorem tendsto_iwasawaLog (u : ℤ_[p]ˣ) :
    Tendsto (fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])⁻¹ •
      (((u : ℤ_[p]) : ℚ_[p]) ^ m.factorial - 1)) atTop (𝓝 (iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]))) := by
  have hp1 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  obtain ⟨L, hL⟩ := exists_logarithm (norm_unit_pow_sub_one_le u)
  have hlim := tendsto_quotient_factorial hp1 hL
  suffices h : iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]) = ((p - 1 : ℕ) : ℚ_[p])⁻¹ • L by rwa [h]
  have hu : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 :=
    (PadicInt.padic_norm_e_of_padicInt _).trans (PadicInt.isUnit_iff.1 u.isUnit)
  generalize ((u : ℤ_[p]) : ℚ_[p]) = x at *
  generalize ‖x ^ (p - 1) - 1‖ * ‖x ^ (p - 1) - 1‖ / ‖(p : ℚ_[p])‖ = c at hL
  -- the logarithm of `x^((p-1)j)` is `j L`
  have hj (j : ℕ) (hj : j ≠ 0) : padicLogOneUnit p ((x ^ (p - 1)) ^ j) = j * L := by
    have hj0 : (j : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hj
    have h0 : Tendsto (fun k : ℕ => ‖(j : ℚ_[p])‖ * (‖((j * p ^ k : ℕ) : ℚ_[p])‖ * c)) atTop
        (𝓝 0) := by
      have := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
        ).const_mul (j : ℚ_[p])).norm.mul_const c).const_mul ‖(j : ℚ_[p])‖
      rw [mul_zero, norm_zero, zero_mul, mul_zero] at this
      exact this.congr fun k => by rw [Nat.cast_mul, Nat.cast_pow]
    refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm (fun k => ?_) h0)).limUnder_eq
    have hk : j * p ^ k ≠ 0 := mul_ne_zero hj (pow_ne_zero k hp.out.ne_zero)
    have h : (((x ^ (p - 1)) ^ j) ^ p ^ k - 1) / (p : ℚ_[p]) ^ k - j * L =
        j * (((j * p ^ k : ℕ) : ℚ_[p])⁻¹ • ((x ^ (p - 1)) ^ (j * p ^ k) - 1) - L) := by
      rw [mul_sub, smul_eq_mul, Nat.cast_mul, mul_inv, mul_assoc, mul_inv_cancel_left₀ hj0,
        pow_mul _ j, div_eq_inv_mul, Nat.cast_pow]
    rw [norm_norm, h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hL _ hk) (norm_nonneg _)
  rw [iwasawaLog]
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop (p - 1)] with m hm
  obtain ⟨j, hj'⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hp1) hm
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact m.factorial_ne_zero (by rw [hj', mul_zero])
  rw [hu, Real.logb_one, mul_zero, round_zero, zpow_zero, div_one, hj', pow_mul, hj j hj0,
    Nat.cast_mul, smul_eq_mul]
  have : (j : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hj0
  have : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp1
  field_simp

/-- The Iwasawa logarithm is additive on `p`-adic units. -/
theorem iwasawaLog_mul (u v : ℤ_[p]ˣ) : iwasawaLog p (((u * v : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
    iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]) + iwasawaLog p ((v : ℤ_[p]) : ℚ_[p]) := by
  have hu := tendsto_iwasawaLog u
  have hv := tendsto_iwasawaLog v
  have h := (hu.add hv).add ((tendsto_factorial (p := p)).smul (hu.smul hv))
  rw [zero_smul, add_zero] at h
  refine tendsto_nhds_unique (tendsto_iwasawaLog (u * v)) (h.congr fun m => ?_)
  have hm : ((m.factorial : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  push_cast
  simp only [smul_eq_mul, mul_pow]
  field_simp
  ring

/-- The Iwasawa logarithm of a power of a `p`-adic unit. -/
theorem iwasawaLog_zpow (u : ℤ_[p]ˣ) (i : ℤ) : iwasawaLog p (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
    i * iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]) := by
  let ℓ : ℤ_[p]ˣ →* Multiplicative ℚ_[p] := MonoidHom.mk'
    (fun u => Multiplicative.ofAdd (iwasawaLog p ((u : ℤ_[p]) : ℚ_[p])))
    fun u v => congrArg Multiplicative.ofAdd (iwasawaLog_mul u v)
  have h := congrArg Multiplicative.toAdd (map_zpow ℓ u i)
  rw [toAdd_zpow, zsmul_eq_mul] at h
  exact h

/-- The Iwasawa logarithm of a unit close to `1` is small. -/
theorem norm_iwasawaLog_le {u : ℤ_[p]ˣ} (hu : ‖(u : ℤ_[p]) - 1‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖iwasawaLog p ((u : ℤ_[p]) : ℚ_[p])‖ ≤ ‖(u : ℤ_[p]) - 1‖ := by
  have hu : ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ ‖(p : ℚ_[p])‖ := hu
  refine le_of_tendsto (tendsto_iwasawaLog u).norm (Eventually.of_forall fun m => ?_)
  have hm : ((m.factorial : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hm)]
  exact norm_pow_sub_one_le_mul hu _

variable (p) (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- `log ∘ χ` is additive. -/
theorem cyclotomicCharacter_log_mul (σ τ : Gal(L/K)) : cyclotomicCharacter.log p K L (σ * τ) =
    cyclotomicCharacter.log p K L σ + cyclotomicCharacter.log p K L τ := by
  rw [cyclotomicCharacter.log, map_mul, map_mul]
  exact iwasawaLog_mul _ _

/-- `log ∘ χ` of a power. -/
theorem cyclotomicCharacter_log_pow (σ : Gal(L/K)) (n : ℕ) :
    cyclotomicCharacter.log p K L (σ ^ n) = n * cyclotomicCharacter.log p K L σ := by
  induction n with
  | zero =>
    have := cyclotomicCharacter_log_mul p K L 1 1
    rw [mul_one] at this
    rw [pow_zero, Nat.cast_zero, zero_mul, add_eq_left.1 this.symm]
  | succ n ih =>
    rw [pow_succ, cyclotomicCharacter_log_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- `log ∘ χ` is continuous. -/
theorem continuous_cyclotomicCharacter_log : Continuous (cyclotomicCharacter.log p K L) := by
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have h1 : cyclotomicCharacter.log p K L 1 = 0 := by
    simpa using cyclotomicCharacter_log_pow p K L 1 0
  have hχ := (((Units.continuous_val.comp (cyclotomicCharacter.continuous p K L)).sub
    continuous_const).norm.tendsto' 1 0 (by
      rw [Pi.sub_apply, Function.comp_apply, map_one, Units.val_one, sub_self, norm_zero]) :
      Tendsto (fun σ : Gal(L/K) => ‖((cyclotomicCharacter L p
        (MulSemiringAction.toRingAut Gal(L/K) L σ) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖) (𝓝 1) (𝓝 0))
  let ℓ : Gal(L/K) →* Multiplicative ℚ_[p] :=
    MonoidHom.mk' (fun σ => Multiplicative.ofAdd (cyclotomicCharacter.log p K L σ)) fun σ τ =>
      congrArg Multiplicative.ofAdd (cyclotomicCharacter_log_mul p K L σ τ)
  refine (continuous_of_continuousAt_one ℓ ?_ : Continuous ℓ)
  have h : Tendsto (cyclotomicCharacter.log p K L) (𝓝 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hχ
    filter_upwards [hχ.eventually_le_const hp0] with σ hσ
    exact norm_iwasawaLog_le hσ
  rw [← h1] at h
  exact h

end ComplementaryLemmas.Sen
