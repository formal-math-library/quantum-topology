import Canon.Models.QuantumSl2.SmallCentralPart
import Canon.Bridge.Proofs.HenningsSmall.CentralTop
import Canon.Bridge.Proofs.HenningsSmall.RibbonShift
import Canon.Bridge.Proofs.HenningsSmall.SimpleWeights
import Canon.Models.QuantumSl2.SmallRibbon

/-!
# The left integral against the quantum trace in `ω` on the centre

With `ω(z) = ∑_i [2i+1]² p₀(z)(2i)` and the left integral `λ` one has
`λ(x v⁻¹) = c ω(x v⁻¹)` on the polynomials `x` in the Casimir element: on the Chebyshev elements
both sides are Gauss sums. It follows that `λ(z v^(-f)) = f c ω(z v^(-f))` for the elements `z`
coming from the centre of `U'` and `λ(z (v^(-ℓ) - 1)) = ℓ c ω(z)` for all central `z`.
-/

noncomputable section

open UqSl2 (toSmall toTrunc gen Gen SmallU TruncU truncToSmall ribbonV)
open Polynomial

namespace HenningsSmall

variable {k : Type*} [Field k]

section Lift

variable {q : kˣ} {ℓ : ℕ} [NeZero ℓ] [UqSl2.IsSmallRoot q ℓ]

/-- A lift of the Casimir element to `U'` commuting with `E`. -/
theorem exists_casimir_lift (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    ∃ X : TruncU q ℓ, Commute X (toTrunc q ℓ (gen .E)) ∧
      truncToSmall q ℓ X = casimir q ℓ := by
  have hq := UqSl2.SmallBasis.sq_ne_one q ℓ (by omega : 2 ≤ ℓ)
  refine ⟨toTrunc q ℓ (((q : k) - (q : k)⁻¹) ^ 2 • (gen .F * gen .E : UqSl2.U q) +
    ((q : k) • gen .K + (q : k)⁻¹ • gen .Kinv)), Commute.map ?_ _, ?_⟩
  · show _ = _
    have hK : (gen .K * gen .E : UqSl2.U q) = ((q : k) ^ 2) • (gen .E * gen .K) := by
      rw [UqSl2.K_mul_E, Units.val_pow_eq_pow_val]
    have hKi : (gen .Kinv * gen .E : UqSl2.U q) = ((q : k) ^ 2)⁻¹ • (gen .E * gen .Kinv) := by
      rw [UqSl2.E_mul_Kinv, smul_smul, Units.val_pow_eq_pow_val,
        inv_mul_cancel₀ (pow_ne_zero 2 q.ne_zero), one_smul]
    have hc : (q : k) - (q : k)⁻¹ ≠ 0 := rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ hℓ
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      UqSl2.E_mul_F_eq hq, sub_mul, hK, hKi, smul_sub, smul_smul, Units.val_inv_eq_inv_val]
    match_scalars <;> field_simp <;> ring
  · rw [UqSl2.TruncU.truncToSmall_toTrunc, casimir_eq hζ hℓ]
    simp [map_add, map_smul, map_mul]

variable [CharZero k]

/-- The top form kills the image of the centre of `U'` times the polynomials in the Casimir
element. -/
theorem topForm_truncToSmall_mul_aeval (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    {x : TruncU q ℓ} (hx : Commute x (toTrunc q ℓ (gen .E))) (P : k[X]) :
    topForm q hζ (truncToSmall q ℓ x * aeval (casimir q ℓ) P) = 0 := by
  obtain ⟨X', hX, hX'⟩ := exists_casimir_lift hζ hℓ
  rw [← hX', aeval_algHom_apply (truncToSmall q ℓ) X' P, ← map_mul]
  refine topForm_truncToSmall_eq_zero hζ hℓ (hx.mul_left ?_)
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact Algebra.commute_algebraMap_left a _
  | add P Q hP hQ => rw [map_add]; exact hP.add_left hQ
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact (Algebra.commute_algebraMap_left a _).mul_left (hX.pow_left _)

end Lift

variable (ζ : kˣ) (ℓ : ℕ) [NeZero ℓ] [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] QuantumGroup.SmallSlTwo.isSmallRoot

variable {ζ ℓ}

variable (ζ ℓ) in
/-- `ω(z) = ∑_i [2i+1]² p₀(z)(2i)`, the quantum trace in `ω = ∑ [2i+1] V_{2i}` on the centre. -/
def omegaValue (hζ : IsPrimitiveRoot (ζ : k) ℓ) : SmallU ζ ℓ →ₗ[k] k :=
  ∑ i ∈ Finset.range ((ℓ - 1) / 2),
    quantumNumber ζ ((2 * i + 1 : ℕ) : ZMod ℓ) ^ 2 • weightCoeff hζ 0 ((2 * i : ℕ) : ZMod ℓ) 0

/-- The value of `ω` at an element. -/
theorem omegaValue_apply (hζ : IsPrimitiveRoot (ζ : k) ℓ) (z : SmallU ζ ℓ) :
    omegaValue ζ ℓ hζ z = ∑ i ∈ Finset.range ((ℓ - 1) / 2),
      quantumNumber ζ ((2 * i + 1 : ℕ) : ZMod ℓ) ^ 2 *
        cartanCoeff ζ hζ z 0 ((2 * i : ℕ) : ZMod ℓ) := by
  simp [omegaValue, cartanCoeff]

/-- `ω` only depends on the Cartan part. -/
theorem omegaValue_congr (hζ : IsPrimitiveRoot (ζ : k) ℓ) {z z' : SmallU ζ ℓ}
    (h : ∀ g, cartanCoeff ζ hζ z 0 g = cartanCoeff ζ hζ z' 0 g) :
    omegaValue ζ ℓ hζ z = omegaValue ζ ℓ hζ z' := by
  simp only [omegaValue_apply, h]

/-- The trace weighted by `K⁻¹` of a central element on `V_n`. -/
theorem traceForm_smallSimple (hℓ : 3 ≤ ℓ) (n : ℕ) (hn : n < ℓ) {z : SmallU ζ ℓ}
    (hz : ∀ x, Commute z x) :
    traceForm (smallSimple ζ ℓ n hn) z =
      cartanCoeff ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) z 0 (n : ZMod ℓ) *
        quantumNumber ζ ((n : ZMod ℓ) + 1) := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have hodd : Odd ℓ := Fact.out
  set p := cartanCoeff ζ hζ z
  have e := eq_weightZeroElt_cartanCoeff hζ hodd hz
  have hρ : smallSimple ζ ℓ n hn z = p 0 (n : ZMod ℓ) • 1 := by
    conv_lhs => rw [e]
    exact smallSimple_weightZeroElt ζ ℓ n hn fun x => e ▸ hz x
  have hK : LinearMap.trace k _ (smallSimple ζ ℓ n hn (toSmall ζ ℓ (gen Gen.Kinv))) =
      ∑ r ∈ Finset.range (n + 1), rootExp ζ (-((n : ZMod ℓ) - 2 * (r : ZMod ℓ))) := by
    rw [← sum_trace_smallSimple_weightIdem ζ ℓ n hn fun h => rootExp ζ (-h),
      ← mul_one (toSmall ζ ℓ (gen Gen.Kinv)), ← sum_weightIdem hζ, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Kinv_mul_weightIdem hζ.pow_eq_one, map_smul, map_smul, smul_eq_mul]
  have hS := quantumNumber_mul_sum (q := ζ) (ℓ := ℓ) hζ.pow_eq_one n (-1)
  rw [quantumNumber_neg, quantumNumber_one hζ hℓ, neg_one_mul, mul_neg, mul_one, quantumNumber_neg,
    neg_inj] at hS
  simp only [mul_neg, mul_one] at hS
  rw [traceForm, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, map_mul, hρ, mul_smul_comm, mul_one, map_smul, smul_eq_mul, hK, hS]

/-- The Cartan parts of the ribbon element and of its inverse. -/
theorem cartanCoeff_ribbonV (hℓ : 3 ≤ ℓ) (h : ZMod ℓ) :
    cartanCoeff ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (ribbonV ζ ℓ) 0 h =
        rootExp ζ (-(h + (2 : ZMod ℓ)⁻¹ * h * h)) ∧
      cartanCoeff ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (Ring.inverse (ribbonV ζ ℓ)) 0 h =
        rootExp ζ (h + (2 : ZMod ℓ)⁻¹ * h * h) := by
  obtain ⟨p, p', -, -, e, e', h0, h0'⟩ := exists_ribbonV_cartan
    (q := ζ) (ℓ := ℓ) Fact.out Fact.out hℓ
  rw [e', e, cartanCoeff_weightZeroElt _ _ (NeZero.pos ℓ),
    cartanCoeff_weightZeroElt _ _ (NeZero.pos ℓ)]
  exact ⟨h0 h, h0' h⟩

/-- The left integral at `x_n v⁻¹`. -/
theorem topForm_chebyshevElt_mul (hℓ : 3 ≤ ℓ) (n : ℕ) (hn : n < ℓ) :
    topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ)
        (chebyshevElt ζ ℓ n * Ring.inverse (ribbonV ζ ℓ)) =
      topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (Ring.inverse (ribbonV ζ ℓ)) *
        (rootExp ζ (-((n : ZMod ℓ) + (2 : ZMod ℓ)⁻¹ * (n : ZMod ℓ) * (n : ZMod ℓ))) *
          quantumNumber ζ ((n : ZMod ℓ) + 1)) := by
  rw [← traceElt_eq_chebyshevElt Fact.out Fact.out hℓ (smallSimple ζ ℓ n hn) hn
    (sum_trace_smallSimple_weightIdem ζ ℓ n hn)
    (fun a _ h => trace_smallSimple_weightMon_support ζ ℓ n hn a h), traceElt,
    integral_lid_rTensor_mul_inverse_ribbonV (isLeftIntegralOn_topForm _),
    traceForm_smallSimple hℓ n hn fun x => UqSl2.ribbonV_commute x, (cartanCoeff_ribbonV hℓ _).1]

/-- `ω` at `x_n v⁻¹` as a Gauss sum. -/
theorem omegaValue_chebyshevElt_mul (hℓ : 3 ≤ ℓ) (n : ℕ) :
    2 * (((ζ : k) - (ζ : k)⁻¹) * ((ζ : k) - (ζ : k)⁻¹) *
        omegaValue ζ ℓ Fact.out (chebyshevElt ζ ℓ n * Ring.inverse (ribbonV ζ ℓ))) =
      2 * gaussHalf ζ ℓ 1 *
        rootExp ζ (-(2 : ZMod ℓ)⁻¹ * (((n : ZMod ℓ) + 1) * ((n : ZMod ℓ) + 1)) -
          2 * (2 : ZMod ℓ)⁻¹) *
        (rootExp ζ (-((n : ZMod ℓ) + 1)) - rootExp ζ ((n : ZMod ℓ) + 1)) := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have hodd : Odd ℓ := Fact.out
  set N : ZMod ℓ := (n : ZMod ℓ) + 1
  have h2 := two_mul_inv (ℓ := ℓ) hodd
  have hsum : omegaValue ζ ℓ hζ (chebyshevElt ζ ℓ n * Ring.inverse (ribbonV ζ ℓ)) =
      ∑ i ∈ Finset.range ((ℓ - 1) / 2), omegaSummand ζ ℓ N ((2 * i + 1 : ℕ) : ZMod ℓ) := by
    rw [omegaValue_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨p, hp, -, hp0⟩ := exists_chebyshevElt_coeff (q := ζ) hζ hodd hℓ n
    rw [cartanCoeff_mul hζ hodd (commute_chebyshevElt hζ hℓ n) commute_inverse_ribbonV,
      (cartanCoeff_ribbonV hℓ _).2, hp, cartanCoeff_weightZeroElt hζ _ (NeZero.pos ℓ), hp0,
      omegaSummand]
    have hx : ((2 * i + 1 : ℕ) : ZMod ℓ) = ((2 * i : ℕ) : ZMod ℓ) + 1 := by push_cast; ring
    rw [hx]
    generalize ((2 * i : ℕ) : ZMod ℓ) = h
    rw [← quantumNumber_mul_sum hζ.pow_eq_one n (h + 1), charValue,
      show (2 : ZMod ℓ)⁻¹ * (h + 1) * (h + 1) - (2 : ZMod ℓ)⁻¹ =
        h + (2 : ZMod ℓ)⁻¹ * h * h by linear_combination h * h2]
    ring
  have heven : ∀ x : ZMod ℓ, omegaSummand ζ ℓ N (-x) = omegaSummand ζ ℓ N x := fun x => by
    simp only [omegaSummand, mul_neg, neg_mul, neg_neg, quantumNumber_neg]
  have h0 : omegaSummand ζ ℓ N 0 = 0 := by simp [omegaSummand, quantumNumber_zero]
  have e := two_mul_sum_odd hodd (omegaSummand ζ ℓ N) heven
  rw [h0, sub_zero, ← hsum] at e
  rw [← mul_assoc, mul_comm (2 : k), mul_assoc, e, sum_omegaSummand hζ hodd hℓ]

variable [CharZero k]

/-- `ω(v⁻¹)` does not vanish. -/
theorem omegaValue_inverse_ribbonV_ne_zero (hℓ : 3 ≤ ℓ) :
    omegaValue ζ ℓ Fact.out (Ring.inverse (ribbonV ζ ℓ)) ≠ 0 := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  intro h0
  have e := omegaValue_chebyshevElt_mul (ζ := ζ) hℓ 0
  rw [show chebyshevElt ζ ℓ 0 = 1 from rfl, one_mul, h0, mul_zero, mul_zero, Nat.cast_zero,
    zero_add, rootExp_neg hζ.pow_eq_one, rootExp_one hζ.pow_eq_one] at e
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (gaussHalf_ne_zero hζ Fact.out).1) (rootExp_ne_zero _)) ?_ e.symm
  exact sub_ne_zero.2 fun e' => rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ hℓ (sub_eq_zero.2 e'.symm)

/-- On the polynomials in the Casimir element times `v⁻¹` the left integral is a multiple
of `ω`. -/
theorem topForm_aeval_mul_inverse_ribbonV (hℓ : 3 ≤ ℓ) (P : k[X]) :
    topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ)
        (aeval (casimir ζ ℓ) P * Ring.inverse (ribbonV ζ ℓ)) =
      topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (Ring.inverse (ribbonV ζ ℓ)) /
          omegaValue ζ ℓ Fact.out (Ring.inverse (ribbonV ζ ℓ)) *
        omegaValue ζ ℓ Fact.out (aeval (casimir ζ ℓ) P * Ring.inverse (ribbonV ζ ℓ)) := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have hodd : Odd ℓ := Fact.out
  set w := Ring.inverse (ribbonV ζ ℓ)
  set c := topForm ζ hζ w / omegaValue ζ ℓ hζ w
  refine sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker
    ((topForm ζ hζ - c • omegaValue ζ ℓ hζ) ∘ₗ LinearMap.mulRight k w))).2 ?_
    (aeval_casimir_mem_span hζ hodd hℓ P))
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
  rw [topForm_chebyshevElt_mul hℓ n hn]
  refine (mul_left_inj' (omegaValue_inverse_ribbonV_ne_zero (ζ := ζ) hℓ)).1 ?_
  simp only [c, w, div_mul_eq_mul_div]
  rw [mul_div_cancel_right₀ _ (omegaValue_inverse_ribbonV_ne_zero (ζ := ζ) hℓ), mul_assoc]
  congr 1
  have e0 := omegaValue_chebyshevElt_mul (ζ := ζ) hℓ 0
  have en := omegaValue_chebyshevElt_mul (ζ := ζ) hℓ n
  rw [show chebyshevElt ζ ℓ 0 = 1 from rfl, one_mul, Nat.cast_zero, zero_add, mul_one] at e0
  have hc := rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ hℓ
  have hexp : rootExp ζ (-((n : ZMod ℓ) + (2 : ZMod ℓ)⁻¹ * (n : ZMod ℓ) * (n : ZMod ℓ))) *
      rootExp ζ (-(2 : ZMod ℓ)⁻¹ * 1 - 2 * (2 : ZMod ℓ)⁻¹) =
      rootExp ζ (-(2 : ZMod ℓ)⁻¹ * (((n : ZMod ℓ) + 1) * ((n : ZMod ℓ) + 1)) -
          2 * (2 : ZMod ℓ)⁻¹) := by
    rw [← rootExp_add hζ.pow_eq_one]
    congr 1
    linear_combination (n : ZMod ℓ) * two_mul_inv (ℓ := ℓ) hodd
  refine mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := k)) (mul_ne_zero hc hc)) ?_
  calc 2 * (((ζ : k) - (ζ : k)⁻¹) * ((ζ : k) - (ζ : k)⁻¹)) *
        (rootExp ζ (-((n : ZMod ℓ) + (2 : ZMod ℓ)⁻¹ * (n : ZMod ℓ) * (n : ZMod ℓ))) *
          quantumNumber ζ ((n : ZMod ℓ) + 1) * omegaValue ζ ℓ hζ w)
      = rootExp ζ (-((n : ZMod ℓ) + (2 : ZMod ℓ)⁻¹ * (n : ZMod ℓ) * (n : ZMod ℓ))) *
          quantumNumber ζ ((n : ZMod ℓ) + 1) *
          (2 * (((ζ : k) - (ζ : k)⁻¹) * ((ζ : k) - (ζ : k)⁻¹) * omegaValue ζ ℓ hζ w)) := by ring
    _ = 2 * (((ζ : k) - (ζ : k)⁻¹) * ((ζ : k) - (ζ : k)⁻¹) *
          omegaValue ζ ℓ hζ (chebyshevElt ζ ℓ n * w)) := by
      rw [e0, en, ← hexp, quantumNumber, rootExp_neg hζ.pow_eq_one 1,
        rootExp_one hζ.pow_eq_one, show (ζ : k)⁻¹ - ζ = -((ζ : k) - (ζ : k)⁻¹) by ring]
      generalize (ζ : k) - (ζ : k)⁻¹ = d at hc
      field_simp
      ring
    _ = _ := by ring

/-- The left integral at `z v^(-f)`, for `z` central whose products with the polynomials in the
Casimir element it kills. -/
theorem topForm_mul_zpow (hℓ : 3 ≤ ℓ) :
    ∃ c : k, c ≠ 0 ∧ ∀ (z : SmallU ζ ℓ), (∀ x, Commute z x) →
      (∀ P : k[X], topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ)
        (z * aeval (casimir ζ ℓ) P) = 0) →
      ∀ (W : (SmallU ζ ℓ)ˣ), (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ) → ∀ f : ℤ,
        topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (z * ((W ^ f : (SmallU ζ ℓ)ˣ) : _)) =
          (f : k) * c * omegaValue ζ ℓ Fact.out (z * ((W ^ f : (SmallU ζ ℓ)ˣ) : _)) := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have hodd : Odd ℓ := Fact.out
  set w := Ring.inverse (ribbonV ζ ℓ) with hw
  set c := topForm ζ hζ w / omegaValue ζ ℓ hζ w with hc
  have hu : IsUnit (ribbonV ζ ℓ) := UqSl2.ribbonV_isUnit
  have hwc : ∀ x, Commute w x := commute_inverse_ribbonV
  have hvc : ∀ x, Commute (ribbonV ζ ℓ) x := fun x => UqSl2.ribbonV_commute x
  have hom : ∀ {z z' : SmallU ζ ℓ},
      (∀ h, cartanCoeff ζ hζ z 0 h = cartanCoeff ζ hζ z' 0 h) →
        omegaValue ζ ℓ hζ z = omegaValue ζ ℓ hζ z' := fun h => omegaValue_congr hζ h
  have hlam := topForm_aeval_casimir (q := ζ) (ℓ := ℓ) hζ hodd hℓ
  have hpos := topForm_aeval_mul_inverse_ribbonV (ζ := ζ) hℓ
  have hneg := form_mul_inv hζ hodd hℓ hom hlam hwc hvc (Ring.inverse_mul_cancel _ hu) hpos
  have hc0 : c ≠ 0 := fun h0 => topForm_ribbonV_ne_zero (q := ζ) hζ hodd hℓ (by
    have e := hneg 1
    rw [map_one, one_mul] at e
    rw [e, ← hc, h0, neg_zero, zero_mul])
  refine ⟨c, hc0, fun z hz hgood W hW f => ?_⟩
  have hwork : ∀ (y : SmallU ζ ℓ) (d : k), (∀ x, Commute y x) →
      (∀ P : k[X], topForm ζ hζ (aeval (casimir ζ ℓ) P * y) =
        d * omegaValue ζ ℓ hζ (aeval (casimir ζ ℓ) P * y)) →
      ∀ n : ℕ, topForm ζ hζ (z * y ^ n) = n * d * omegaValue ζ ℓ hζ (z * y ^ n) := by
    intro y d hy h1 n
    obtain ⟨P, hP⟩ := exists_aeval_cartanCoeff_eq hζ hodd hℓ hz
    have hyn : ∀ x, Commute (y ^ n) x := fun x => (hy x).pow_left n
    obtain ⟨S, hS⟩ := exists_aeval_cartanCoeff_eq hζ hodd hℓ hyn
    have hPc := commute_aeval_casimir (q := ζ) hζ hℓ P
    have hSc := commute_aeval_casimir (q := ζ) hζ hℓ S
    have e : (z - aeval (casimir ζ ℓ) P) * (y ^ n - aeval (casimir ζ ℓ) S) = 0 := by
      refine mul_eq_zero_of_cartanCoeff hζ hodd hℓ (fun x => ?_) (fun x => ?_)
        (fun h => by rw [cartanCoeff_sub, hP, sub_self])
        (fun h => by rw [cartanCoeff_sub, hS, sub_self])
      · rw [small_sub_eq]; exact (hz x).add_left ((hPc x).smul_left _)
      · rw [small_sub_eq]; exact (hyn x).add_left ((hSc x).smul_left _)
    have e2 : topForm ζ hζ (z * y ^ n) = topForm ζ hζ (aeval (casimir ζ ℓ) P * y ^ n) := by
      rw [small_sub_eq, small_sub_eq, mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, ← map_mul (aeval (casimir ζ ℓ))] at e
      have e3 := congrArg (topForm ζ hζ) e
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hgood S, hlam] at e3
      linear_combination e3
    rw [e2, form_mul_pow hζ hodd hℓ hom hlam hy h1 P n]
    congr 1
    exact hom fun h => by
      rw [cartanCoeff_mul hζ hodd hPc hyn, cartanCoeff_mul hζ hodd hz hyn, hP]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg f
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, hW, hwork w c hwc hpos n, Int.cast_natCast]
  · have hWi : ((W⁻¹ : (SmallU ζ ℓ)ˣ) : SmallU ζ ℓ) = ribbonV ζ ℓ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hW]; exact Ring.inverse_mul_cancel _ hu)
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hWi,
      hwork _ (-c) hvc hneg n, Int.cast_neg, Int.cast_natCast]
    ring

omit [CharZero k] in
/-- The powers `v^(±ℓ)` have Cartan part `1`. -/
theorem cartanCoeff_zpow_order (hℓ : 3 ≤ ℓ) {W : (SmallU ζ ℓ)ˣ}
    (hW : (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ)) (h : ZMod ℓ) :
    cartanCoeff ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) ((W : SmallU ζ ℓ) ^ ℓ) 0 h = 1 ∧
      cartanCoeff ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (ribbonV ζ ℓ ^ ℓ) 0 h = 1 := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have key : ∀ x : ZMod ℓ, rootExp ζ x ^ ℓ = (1 : k) := fun x => by
    rw [rootExp, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hW, cartanCoeff_pow hζ Fact.out commute_inverse_ribbonV,
    cartanCoeff_pow hζ Fact.out fun x => UqSl2.ribbonV_commute x,
    (cartanCoeff_ribbonV hℓ h).1, (cartanCoeff_ribbonV hℓ h).2]
  exact ⟨key _, key _⟩

omit [CharZero k] in
/-- `λ(z (v^(-ℓ) - 1)) = ℓ c ω(z)` for the constant of `topForm_mul_zpow`. -/
theorem topForm_mul_pow_order_sub_one (hℓ : 3 ≤ ℓ) {c : k}
    (hc : ∀ (z : SmallU ζ ℓ), (∀ x, Commute z x) →
      (∀ P : k[X], topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ)
        (z * aeval (casimir ζ ℓ) P) = 0) →
      ∀ (W : (SmallU ζ ℓ)ˣ), (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ) → ∀ f : ℤ,
        topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ) (z * ((W ^ f : (SmallU ζ ℓ)ˣ) : _)) =
          (f : k) * c * omegaValue ζ ℓ Fact.out (z * ((W ^ f : (SmallU ζ ℓ)ˣ) : _)))
    {z : SmallU ζ ℓ} (hz : ∀ x, Commute z x) :
    topForm ζ (Fact.out : IsPrimitiveRoot (ζ : k) ℓ)
        (z * (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1)) =
      (ℓ : k) * c * omegaValue ζ ℓ Fact.out z := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have hodd : Odd ℓ := Fact.out
  obtain ⟨P, hP⟩ := exists_aeval_cartanCoeff_eq hζ hodd hℓ hz
  have hPc := commute_aeval_casimir (q := ζ) hζ hℓ P
  have hu : IsUnit (Ring.inverse (ribbonV ζ ℓ)) :=
    ⟨(UqSl2.ribbonV_isUnit (q := ζ) (ℓ := ℓ)).unit⁻¹, (Ring.inverse_of_isUnit _).symm⟩
  set W := hu.unit
  have hW : (W : SmallU ζ ℓ) = Ring.inverse (ribbonV ζ ℓ) := hu.unit_spec
  have hy : ∀ x, Commute (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1) x := fun x => by
    rw [small_sub_eq]
    exact ((commute_inverse_ribbonV x).pow_left ℓ).add_left ((Commute.one_left x).smul_left _)
  have hy0 : ∀ h, cartanCoeff ζ hζ (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1) 0 h = 0 := fun h => by
    rw [cartanCoeff_sub, ← hW, (cartanCoeff_zpow_order hℓ hW h).1, cartanCoeff_one, sub_self]
  have e : (z - aeval (casimir ζ ℓ) P) * (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1) = 0 := by
    refine mul_eq_zero_of_cartanCoeff hζ hodd hℓ (fun x => ?_) hy
      (fun h => by rw [cartanCoeff_sub, hP, sub_self]) hy0
    rw [small_sub_eq]; exact (hz x).add_left ((hPc x).smul_left _)
  have e1 := hc _ hPc (fun Q => by
    rw [← map_mul (aeval (casimir ζ ℓ))]; exact topForm_aeval_casimir hζ hodd hℓ _) W hW (ℓ : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, hW, Int.cast_natCast,
    omegaValue_congr hζ (z' := z) fun h => by
      rw [cartanCoeff_mul hζ hodd hPc fun x => (commute_inverse_ribbonV x).pow_left ℓ, ← hW,
        (cartanCoeff_zpow_order hℓ hW h).1, hP, mul_one]] at e1
  rw [small_sub_eq z, add_mul, smul_mul_assoc] at e
  have e2 := congrArg (topForm ζ hζ) e
  rw [map_add, map_smul, map_zero] at e2
  have e3 : topForm ζ hζ (aeval (casimir ζ ℓ) P * (Ring.inverse (ribbonV ζ ℓ) ^ ℓ - 1)) =
      (ℓ : k) * c * omegaValue ζ ℓ hζ z := by
    rw [small_sub_eq, mul_add, mul_smul_comm, mul_one, map_add, map_smul, e1,
      topForm_aeval_casimir hζ hodd hℓ, smul_zero, add_zero]
  rw [e3, smul_eq_mul] at e2
  linear_combination e2

end HenningsSmall

end
