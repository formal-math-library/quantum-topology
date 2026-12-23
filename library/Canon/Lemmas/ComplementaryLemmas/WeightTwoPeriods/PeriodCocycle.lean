import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.EichlerIntegral
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Haberland

/-!
# Periods of Eichler integrals in terms of the integrals between cusps

The period `C_f(γ)` of a cusp form `f ∈ S₂(Γ₀(N))` is a sum of the integrals `P_f(s)`, one for each
letter `S` in a word for `γ` in the generators `S` and `T` of `SL(2, ℤ)`.  The numbers `P_f(s)`
satisfy the relations of Manin.

## Main results

* `ComplementaryLemmas.Haberland.cuspPeriod_mul_S`, `ComplementaryLemmas.Haberland.cuspPeriod_add_add`
* `ComplementaryLemmas.Haberland.eichlerPeriod_eq_primitive_sub`
* `ComplementaryLemmas.Haberland.primitive_S_smul`, `ComplementaryLemmas.Haberland.primitive_T_pow_smul`
-/

open Complex Function
open UpperHalfPlane hiding I
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Real MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

section

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2)

omit [Γ.IsArithmetic] in
/-- The period `P_f(s)` depends only on the coset `Γ s`. -/
theorem cuspPeriod_mul_left {h : SL(2, ℤ)} (hh : h ∈ Γ.comap (mapGL ℝ)) (s : SL(2, ℤ)) :
    cuspPeriod f (h * s) = cuspPeriod f s := by
  simp only [cuspPeriod, slash_mul_left f hh]

/-- The relation of Manin for `S`. -/
theorem cuspPeriod_mul_S (s : SL(2, ℤ)) : cuspPeriod f (s * ModularGroup.S) = -cuspPeriod f s := by
  rw [cuspPeriod_eq, cuspPeriod_eq, (isPrimitiveFamily f).const_mul_S s]
  ring

/-- The relation of Manin for `R = S T`. -/
theorem cuspPeriod_add_add (s : SL(2, ℤ)) :
    cuspPeriod f s + cuspPeriod f (s * (ModularGroup.S * ModularGroup.T)) +
      cuspPeriod f (s * (ModularGroup.S * ModularGroup.T) ^ 2) = 0 := by
  have h := (isPrimitiveFamily f).const_add_const_add_const s
  rw [cuspPeriod_eq, cuspPeriod_eq, cuspPeriod_eq]
  linear_combination (-(2 * π * I)) * h

/-- The primitive of `2πi f ∣[2] s` that vanishes at `i∞`. -/
def primitive (s : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  2 * π * I * verticalIntegral (⇑f ∣[(2 : ℤ)] s) τ

omit [Γ.IsArithmetic] in
/-- The primitive depends only on the coset `Γ s`. -/
theorem primitive_mul_left {h : SL(2, ℤ)} (hh : h ∈ Γ.comap (mapGL ℝ)) (s : SL(2, ℤ)) :
    primitive f (h * s) = primitive f s := by
  ext τ
  simp only [primitive, slash_mul_left f hh]

/-- The primitive at `S τ`. -/
theorem primitive_S_smul (s : SL(2, ℤ)) (τ : ℍ) : primitive f s (ModularGroup.S • τ) =
    primitive f (s * ModularGroup.S) τ - cuspPeriod f s := by
  have h := (isPrimitiveFamily f).neg_inv s τ τ.im_pos
  rw [cuspPeriod_eq, primitive, primitive, modular_S_smul]
  simp only [inv_neg]
  rw [h]
  ring

/-- The primitive at `T τ`. -/
theorem primitive_T_smul (s : SL(2, ℤ)) (τ : ℍ) :
    primitive f s (ModularGroup.T • τ) = primitive f (s * ModularGroup.T) τ := by
  have h := (isPrimitiveFamily f).add_one s τ τ.im_pos
  rw [primitive, primitive, ← h, modular_T_smul, coe_vadd, ofReal_one, add_comm]

/-- The primitive at `Tⁿ τ`. -/
theorem primitive_T_pow_smul (s : SL(2, ℤ)) (n : ℕ) (τ : ℍ) :
    primitive f s (ModularGroup.T ^ n • τ) = primitive f (s * ModularGroup.T ^ n) τ := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, primitive_T_smul, ih, mul_assoc]

end

/-- The preimage in `SL(2, ℤ)` of the group `Γ₀(N)` of real matrices. -/
theorem comap_gamma0 (N : ℕ) :
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).comap (mapGL ℝ) = Gamma0 N :=
  Subgroup.comap_map_eq_self_of_injective mapGL_injective _

/-- The period of the Eichler integral in terms of the primitive that vanishes at `i∞`. -/
theorem eichlerPeriod_eq_primitive_sub {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (γ : Gamma0 N) (τ : ℍ) :
    f.eichlerPeriod γ = primitive f 1 ((γ : SL(2, ℤ)) • τ) - primitive f 1 τ := by
  have h1 (u : ℍ) : HasDerivAt
      (fun z ↦ 2 * π * I * verticalIntegral (⇑f ∣[(2 : ℤ)] (1 : SL(2, ℤ))) z)
      (2 * π * I * f u) u := by
    have h2 := ((hasDecayingPrimitive_slash f 1).hasDerivAt u.im_pos).const_mul (2 * π * I)
    simpa only [SlashAction.slash_one, ofComplex_apply] using h2
  rw [← WeightTwoPeriods.eichlerIntegral_smul_sub_self f γ τ,
    ← WeightTwoPeriods.sub_eq_eichlerIntegral_sub f h1]
  rfl

end ComplementaryLemmas.Haberland
