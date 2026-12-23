import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.VerticalIntegral
import Canon.NumberTheory.ModularForms.HeckeAlgebra.Integral

/-!
# The Petersson product of two cusp forms of weight two in terms of their periods

For a cusp form `f` of weight two and `s ∈ SL(2, ℤ)`, let `P_f(s)` be the integral of
`2πi f ∣[2] s` from `0` to `i∞`.  It depends only on the coset `Γ s`.  The Petersson product of two
cusp forms `f`, `g` is a finite sum of products of these periods (Haberland's formula in weight
two):
`48 π² i ⟨f, g⟩ = ∑_{s ∈ Γ \ SL(2, ℤ)} P_f(s) conj(P_g(s R) - P_g(s R²))`, with `R = S T`.

## Main results

* `ComplementaryLemmas.Haberland.peterssonProduct_eq_finsum_cuspPeriod`
-/

open Complex Filter Function Set MeasureTheory
open UpperHalfPlane hiding I
open ConjAct Matrix.SpecialLinearGroup
open scoped Topology Real ComplexConjugate MatrixGroups ModularForm Pointwise

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- The integral `P_f(s)` of `2πi f ∣[2] s` from `0` to `i∞`, that is
`-2π ∫₀^∞ (f ∣[2] s)(it) dt`. -/
def cuspPeriod (f : ℍ → ℂ) (s : SL(2, ℤ)) : ℂ :=
  -(2 * π) * ∫ t in Ioi (0 : ℝ), (f ∣[(2 : ℤ)] s) (ofComplex (t * I))

/-- The period `P_f(s)` in terms of the primitive from `i∞`. -/
theorem cuspPeriod_eq (f : ℍ → ℂ) (s : SL(2, ℤ)) :
    cuspPeriod f s = -(2 * π * I) * verticalIntegral (f ∣[(2 : ℤ)] s) 0 := by
  simp only [cuspPeriod, verticalIntegral, zero_add]
  linear_combination (-2 * π * ∫ t in Ioi (0 : ℝ), (f ∣[(2 : ℤ)] s) (ofComplex (t * I))) * I_sq

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

/-- The translates of a cusp form of weight two have decaying primitives. -/
theorem hasDecayingPrimitive_slash (f : CuspForm Γ 2) (s : SL(2, ℤ)) :
    HasDecayingPrimitive (⇑f ∣[(2 : ℤ)] s) := by
  have : ((toConjAct (s : GL (Fin 2) ℝ)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ s)⁻¹
  set f' := CuspForm.translate f (s : GL (Fin 2) ℝ) with hf'
  rw [← CuspForm.coe_translate]
  exact exists_isDecaying_hasDerivAt (Subgroup.strictWidthInfty_pos _)
    (SlashInvariantFormClass.periodic_comp_ofComplex f'
      (Subgroup.strictWidthInfty_mem_strictPeriods _))
    (ModularFormClass.holo f') (CuspFormClass.zero_at_infty f')

omit [Γ.IsArithmetic] in
/-- The translates of a cusp form by elements of its group. -/
theorem slash_mul_left (f : CuspForm Γ 2) {h : SL(2, ℤ)} (hh : h ∈ Γ.comap (mapGL ℝ))
    (s : SL(2, ℤ)) : ⇑f ∣[(2 : ℤ)] (h * s) = ⇑f ∣[(2 : ℤ)] s := by
  rw [SlashAction.slash_mul]
  congr 1
  exact SlashInvariantFormClass.slash_action_eq f _ hh

/-- In weight two the translates by `s` and `-s` agree. -/
theorem slash_neg (f : ℍ → ℂ) (s : SL(2, ℤ)) : f ∣[(2 : ℤ)] (-s) = f ∣[(2 : ℤ)] s := by
  ext τ
  have h1 : denom ((-s : SL(2, ℤ)) : GL (Fin 2) ℝ) (τ : ℂ) = -denom (s : GL (Fin 2) ℝ) τ := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_neg, Matrix.neg_apply,
      Matrix.neg_apply]
    push_cast
    ring
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul, h1,
    Even.neg_zpow (by decide)]

/-- The primitives from `i∞` of the translates of a cusp form of weight two. -/
theorem isPrimitiveFamily (f : CuspForm Γ 2) :
    IsPrimitiveFamily (Γ.comap (mapGL ℝ)) (fun s ↦ verticalIntegral (⇑f ∣[(2 : ℤ)] s))
      fun s ↦ verticalIntegral (⇑f ∣[(2 : ℤ)] s) 0 where
  isDecaying s := (hasDecayingPrimitive_slash f s).isDecaying
  mul_left h hh s := by simp only [slash_mul_left f hh]
  neg s := by simp only [slash_neg]
  add_one s z hz := by
    rw [SlashAction.slash_mul]
    refine (hasDecayingPrimitive_slash f s).verticalIntegral_add_one ?_ hz
    rw [← SlashAction.slash_mul]
    exact hasDecayingPrimitive_slash f _
  neg_inv s z hz := by
    rw [SlashAction.slash_mul]
    refine (hasDecayingPrimitive_slash f s).verticalIntegral_neg_inv ?_ hz
    rw [← SlashAction.slash_mul]
    exact hasDecayingPrimitive_slash f _

/-- The Petersson product as an integral over the half strip. -/
theorem peterssonProduct_eq_finsum_integral [Γ.HasDetOne] (f g : CuspForm Γ 2) :
    CuspForm.peterssonProduct Γ 2 f g = ∑ᶠ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ),
      ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ),
        deriv (verticalIntegral (⇑f ∣[(2 : ℤ)] q.out⁻¹)) (arcPoint p.1 p.2) *
          conj (deriv (verticalIntegral (⇑g ∣[(2 : ℤ)] q.out⁻¹)) (arcPoint p.1 p.2)) := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  have hf (s : SL(2, ℤ)) := hasDecayingPrimitive_slash f s
  have hg (s : SL(2, ℤ)) := hasDecayingPrimitive_slash g s
  have h1 : CuspForm.peterssonProduct Γ 2 f g = ∫ τ in ModularGroup.fd,
      (∑ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ),
        deriv (verticalIntegral (⇑f ∣[(2 : ℤ)] q.out⁻¹)) τ *
          conj (deriv (verticalIntegral (⇑g ∣[(2 : ℤ)] q.out⁻¹)) τ)) * (τ.im : ℂ) ^ 2 := by
    rw [CuspForm.peterssonProduct]
    congr 1
    ext τ
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← petersson_slash_SL, petersson, ((hf q.out⁻¹).hasDerivAt τ.im_pos).deriv,
      ((hg q.out⁻¹).hasDerivAt τ.im_pos).deriv, ofComplex_apply, zpow_ofNat]
    ring
  rw [h1, setIntegral_fd_eq fun z ↦ ∑ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ),
    deriv (verticalIntegral (⇑f ∣[(2 : ℤ)] q.out⁻¹)) z *
      conj (deriv (verticalIntegral (⇑g ∣[(2 : ℤ)] q.out⁻¹)) z), finsum_eq_sum_of_fintype]
  refine integral_finsetSum _ fun q _ ↦ ?_
  have h2 := integrableOn_strip (hf q.out⁻¹).isDecaying.deriv (hg q.out⁻¹).isDecaying.deriv
    (m := fun _ ↦ 1) continuousOn_const
  simp only [one_mul] at h2
  exact h2

/-- **Haberland's formula in weight two.**  For cusp forms `f` and `g` of weight two,
`48 π² i ⟨f, g⟩` is the sum of `P_f(s) conj(P_g(s R) - P_g(s R²))` over the cosets `Γ s` of
`SL(2, ℤ)`, where `R = S T`. -/
theorem peterssonProduct_eq_finsum_cuspPeriod [Γ.HasDetOne] (f g : CuspForm Γ 2) :
    48 * π ^ 2 * I * CuspForm.peterssonProduct Γ 2 f g = ∑ᶠ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ),
      cuspPeriod f q.out⁻¹ * conj (cuspPeriod g (q.out⁻¹ * (ModularGroup.S * ModularGroup.T)) -
        cuspPeriod g (q.out⁻¹ * (ModularGroup.S * ModularGroup.T) ^ 2)) := by
  have h1 := (isPrimitiveFamily f).finsum_integral_eq (isPrimitiveFamily g)
  rw [← peterssonProduct_eq_finsum_integral] at h1
  rw [show 48 * (π : ℂ) ^ 2 * I * CuspForm.peterssonProduct Γ 2 f g =
    4 * π ^ 2 * (12 * I * CuspForm.peterssonProduct Γ 2 f g) by ring, h1]
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [cuspPeriod_eq, map_sub, map_mul, map_neg, conj_I, conj_ofReal, map_ofNat]
  linear_combination (4 * π ^ 2 * verticalIntegral (⇑f ∣[(2 : ℤ)] q.out⁻¹) 0 *
    (conj (verticalIntegral (⇑g ∣[(2 : ℤ)] (q.out⁻¹ * (ModularGroup.S * ModularGroup.T))) 0) -
      conj (verticalIntegral
        (⇑g ∣[(2 : ℤ)] (q.out⁻¹ * (ModularGroup.S * ModularGroup.T) ^ 2)) 0))) * I_sq

end ComplementaryLemmas.Haberland
