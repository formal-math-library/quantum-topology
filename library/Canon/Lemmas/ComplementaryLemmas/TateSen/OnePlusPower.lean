import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

open Filter Topology

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime]

/-- The continuous character `a ↦ (1 + p)^a` of `ℤ_p`. -/
noncomputable def onePlusChar : AddChar ℤ_[p] ℤ_[p] :=
  PadicInt.addChar_of_value_at_one (p : ℤ_[p]) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))

/-- `a ↦ (1 + p)^a` is continuous. -/
theorem continuous_onePlusChar : Continuous (onePlusChar p) :=
  PadicInt.continuous_addChar_of_value_at_one _

/-- For natural numbers `(1 + p)^n` is the usual power. -/
theorem onePlusChar_natCast (n : ℕ) : onePlusChar p n = (1 + (p : ℤ_[p])) ^ n := by
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, onePlusChar, PadicInt.addChar_of_value_at_one_def]

/-- `(1 + p)^a = 1` only for `a = 0`. -/
theorem eq_zero_of_onePlusChar_eq_one {a : ℤ_[p]} (ha : onePlusChar p a = 1) : a = 0 := by
  by_contra h0
  have hmul : ∀ c, onePlusChar p (c * a) = 1 := congr_fun (PadicInt.denseRange_natCast.equalizer
    ((continuous_onePlusChar p).comp (continuous_id.mul continuous_const)) continuous_const
    (funext fun n => by
      simp only [Function.comp_apply]
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ha, one_pow]))
  have h := hmul ((PadicInt.unitCoeff h0)⁻¹ : ℤ_[p]ˣ)
  have e : ((PadicInt.unitCoeff h0)⁻¹ : ℤ_[p]ˣ) * a = ((p ^ a.valuation : ℕ) : ℤ_[p]) := by
    rw [Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
    exact PadicInt.unitCoeff_spec h0
  rw [e, onePlusChar_natCast] at h
  have h' : (1 + p) ^ p ^ a.valuation = 1 := by exact_mod_cast h
  have := Nat.one_lt_pow (pow_ne_zero a.valuation hp.out.ne_zero)
    (by have := hp.out.one_lt; omega : 1 < 1 + p)
  omega

/-- The continuous homomorphism `a ↦ (1 + p)^a` from `ℤ_p` to `ℤ_p^×`. -/
noncomputable def onePlusHom : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ where
  toMonoidHom := (onePlusChar p).toMonoidHom.toHomUnits
  continuous_toFun := by
    refine Units.continuous_iff.2 ⟨(continuous_onePlusChar p).comp continuous_toAdd, ?_⟩
    have : (fun x => (((onePlusChar p).toMonoidHom.toHomUnits x)⁻¹ : ℤ_[p]ˣ).val) =
        fun x => onePlusChar p (-Multiplicative.toAdd x) := by
      funext x
      rw [← map_inv]
      rfl
    exact this ▸ (continuous_onePlusChar p).comp continuous_toAdd.neg

/-- The value of `a ↦ (1 + p)^a` as a `p`-adic integer. -/
theorem coe_onePlusHom (a : Multiplicative ℤ_[p]) :
    (onePlusHom p a : ℤ_[p]) = onePlusChar p (Multiplicative.toAdd a) := rfl

/-- `a ↦ (1 + p)^a` is injective. -/
theorem injective_onePlusHom : Function.Injective (onePlusHom p) :=
  (injective_iff_map_eq_one _).2 fun _ hx =>
    Multiplicative.toAdd.injective (eq_zero_of_onePlusChar_eq_one p (congrArg Units.val hx))

/-- The unit `1 + p`. -/
noncomputable def onePlus : ℤ_[p]ˣ := onePlusHom p (Multiplicative.ofAdd 1)

/-- The value of the unit `1 + p`. -/
theorem coe_onePlus_pow (n : ℕ) : ((onePlus p ^ n : ℤ_[p]ˣ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ n := by
  rw [onePlus, ← map_pow, coe_onePlusHom, toAdd_pow, toAdd_ofAdd, nsmul_one, onePlusChar_natCast]

/-- The powers `(1 + p)^{p^k}` tend to `1`. -/
theorem tendsto_onePlus_pow : Tendsto (fun k : ℕ => onePlus p ^ p ^ k) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have h' := ((map_continuous (onePlusHom p)).comp continuous_ofAdd).tendsto 0 |>.comp h
  have e : ∀ k : ℕ, onePlus p ^ p ^ k = onePlusHom p (Multiplicative.ofAdd ((p : ℤ_[p]) ^ k)) := by
    intro k
    rw [onePlus, ← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow]
  rw [Function.comp_apply, ofAdd_zero, map_one] at h'
  exact h'.congr fun k => (e k).symm

/-- For odd `p` the power `(1 + p)^{p^k}` is `1` modulo `p^{k+1}` but not modulo `p^{k+2}`. -/
theorem toZModPow_onePlus_pow (hp2 : p ≠ 2) (k : ℕ) :
    PadicInt.toZModPow (k + 1) ((onePlus p ^ p ^ k : ℤ_[p]ˣ) : ℤ_[p]) = 1 ∧
      PadicInt.toZModPow (k + 2) ((onePlus p ^ p ^ k : ℤ_[p]ˣ) : ℤ_[p]) ≠ 1 := by
  have h : ∀ n m : ℕ, PadicInt.toZModPow (n + 1) ((onePlus p ^ m : ℤ_[p]ˣ) : ℤ_[p]) = 1 ↔
      p ^ n ∣ m := fun n m => by
    rw [coe_onePlus_pow, map_pow, map_add, map_one, map_natCast,
      ← ZMod.orderOf_one_add_prime hp.out hp2 n, orderOf_dvd_iff_pow_eq_one]
  refine ⟨(h k _).2 dvd_rfl, fun h' => ?_⟩
  have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 ((h (k + 1) _).1 h')
  omega

end ComplementaryLemmas.TateSen
