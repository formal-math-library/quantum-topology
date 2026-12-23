import Canon.Lemmas.ComplementaryLemmas.Satake.Torus
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The multiplicative group of the `p`-adic numbers
-/

noncomputable section

namespace ComplementaryLemmas

variable (p : ℕ) [Fact p.Prime]

/-- The order of a nonzero `p`-adic number. -/
def padicOrder : ℚ_[p]ˣ →* Multiplicative ℤ where
  toFun u := .ofAdd (u : ℚ_[p]).valuation
  map_one' := by rw [Units.val_one, Padic.valuation_one, ofAdd_zero]
  map_mul' u v := by rw [Units.val_mul, Padic.valuation_mul u.ne_zero v.ne_zero, ofAdd_add]

/-- The units `ℤ_pˣ` in `ℚ_pˣ`. -/
abbrev padicUnits : Subgroup ℚ_[p]ˣ := (padicOrder p).ker

variable {p} in
/-- The units of `ℤ_p` are the `p`-adic numbers of norm `1`. -/
theorem mem_padicUnits {u : ℚ_[p]ˣ} : u ∈ padicUnits p ↔ ‖(u : ℚ_[p])‖ = 1 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [MonoidHom.mem_ker, Padic.norm_eq_zpow_neg_valuation u.ne_zero,
    zpow_eq_one_iff_right₀ (zero_le_one.trans hp.le) hp.ne', neg_eq_zero]
  exact ofAdd_eq_one

/-- `ℤ_pˣ` is open in `ℚ_pˣ`. -/
theorem isOpen_padicUnits : IsOpen (padicUnits p : Set ℚ_[p]ˣ) := by
  have e : (padicUnits p : Set ℚ_[p]ˣ) = Units.val ⁻¹' Metric.sphere (0 : ℚ_[p]) 1 := by
    ext u
    rw [Set.mem_preimage, mem_sphere_zero_iff_norm]
    exact mem_padicUnits
  rw [e]
  exact (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage Units.continuous_val

/-- `ℤ_pˣ` is compact. -/
theorem isCompact_padicUnits : IsCompact (padicUnits p : Set ℚ_[p]ˣ) := by
  have e : (padicUnits p : Set ℚ_[p]ˣ) =
      Set.range (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) := by
    ext u
    refine ⟨fun h => ⟨PadicInt.mkUnits (mem_padicUnits.1 h), Units.ext rfl⟩, ?_⟩
    rintro ⟨x, rfl⟩
    exact mem_padicUnits.2 (PadicInt.norm_units x)
  have h : Continuous (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) :=
    Continuous.units_map _ continuous_subtype_val
  rw [e]
  exact isCompact_range h

/-- The uniformiser `p` of `ℚ_p`. -/
def padicUniformizer : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- The cocharacter `n` of `GL₁` has the value `pⁿ` at the uniformiser `p`. -/
def padicValue : Multiplicative (⊤ : AddSubgroup ℤ) →* ℚ_[p]ˣ :=
  (zpowersHom ℚ_[p]ˣ (padicUniformizer p)).comp
    (AddMonoidHom.toMultiplicative (⊤ : AddSubgroup ℤ).subtype)

/-- The order of a nonzero `p`-adic number as a cocharacter. -/
def padicPosition : ℚ_[p]ˣ →* Multiplicative (⊤ : AddSubgroup ℤ) :=
  (AddMonoidHom.toMultiplicative AddSubgroup.topEquiv.symm.toAddMonoidHom).comp (padicOrder p)

/-- The order of `pⁿ` is `n`. -/
theorem padicOrder_zpow (n : ℤ) : padicOrder p (padicUniformizer p ^ n) = .ofAdd n := by
  show Multiplicative.ofAdd ((padicUniformizer p ^ n : ℚ_[p]ˣ) : ℚ_[p]).valuation = _
  rw [Units.val_zpow_eq_zpow_val, padicUniformizer, Units.val_mk0, Padic.valuation_zpow,
    Padic.valuation_p, mul_one]

/-- The position of the value at `p` of a cocharacter is the cocharacter. -/
theorem padicPosition_value (μ : Multiplicative (⊤ : AddSubgroup ℤ)) :
    padicPosition p (padicValue p μ) = μ :=
  Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd
    (padicOrder_zpow p μ.toAdd.1)))

variable {p} in
/-- The numbers of order `0` are the units of `ℤ_p`. -/
theorem padicPosition_eq_one {u : ℚ_[p]ˣ} : padicPosition p u = 1 ↔ u ∈ padicUnits p := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => congrArg (fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).1) h,
    fun h => Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd h))⟩

/-- `GL₁(ℚ_p)` with its maximal compact subgroup `ℤ_pˣ` and the dual group `ℂˣ`. -/
abbrev SatakeDatum.glOne : SatakeDatum (padicUnits p) (1 : MulAut ℂˣ) :=
  .ofTorus (isCompact_padicUnits p) (isOpen_padicUnits p) (AddEquiv.refl ℤ) (A := ⊤)
    (fun _ => iff_of_true trivial rfl) (padicValue p) (padicPosition p) (padicPosition_value p)
    (fun _ => padicPosition_eq_one) (zpowersMulHom ℂˣ).symm 1 fun _ => rfl

/-- Satake's theorem for `GL₁(ℚ_p)`. -/
theorem SatakeDatum.isDual_glOne : (SatakeDatum.glOne p).IsDual :=
  isDual_ofTorus ..

variable {p} in
/-- The Satake transform of `f` on `ℚ_pˣ` is the Laurent polynomial with coefficients `f(pⁿ)`. -/
theorem SatakeDatum.satake_glOne {f : ℚ_[p]ˣ → ℂ} (hf : f ∈ (padicUnits p).sphericalHeckeAlgebra ℂ)
    (t : Multiplicative ℤ →* ℂˣ) : (SatakeDatum.glOne p).satake f t =
      ∑ᶠ n : ℤ, f (padicUniformizer p ^ n) * (t (.ofAdd 1) ^ n : ℂˣ) := by
  refine (satake_ofTorus _ _ _ _ _ _ _ _ _ _ _ hf t).trans ?_
  rw [← finsum_comp_equiv (AddSubgroup.topEquiv (G := ℤ)).toEquiv]
  refine finsum_congr fun μ => ?_
  show f (padicUniformizer p ^ μ.1) * t (.ofAdd μ.1) = _
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

end ComplementaryLemmas
