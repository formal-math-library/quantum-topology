import Canon.Lemmas.ComplementaryLemmas.DirectImage.LineAdjoint
import Canon.Lemmas.ComplementaryLemmas.HolonomicParts.Parts
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Holonomic D-modules on the affine line

Over a field of characteristic zero, a D-module on the affine line with one generator `u` and one
equation `q(∂) u = 0` with constant coefficients, `q ≠ 0`, is holonomic
(`isHolonomicDModule_of_cyclic`).  Examples are the functions (`isHolonomicDModule_line`, `q = ∂`)
and the exponential D-module (`q = ∂ - 1`).
-/

universe u

noncomputable section

namespace ComplementaryLemmas.HolonomicParts

open CategoryTheory Algebra MulOpposite Polynomial

/-- A cyclic module with one relation that is not a zero divisor has extensions by the ring in
degree one only. -/
theorem subsingleton_ext_of_cyclic {R : Type u} [Ring R] {M : ModuleCat.{u} R} {m : M} {P : R}
    (hm : ∀ x : M, ∃ Q : R, Q • m = x) (hP : ∀ Q : R, Q • m = 0 ↔ ∃ S, S * P = Q)
    (hl : ∀ Q, P * Q = 0 → Q = 0) (hr : ∀ Q, Q * P = 0 → Q = 0) {j : ℕ} (hj : j ≠ 1) :
    Subsingleton (Abelian.Ext.{u} M (ModuleCat.of R R) j) := by
  have h0 : P • m = 0 := (hP P).2 ⟨1, one_mul P⟩
  rcases j with _ | _ | j
  · refine Abelian.Ext.homEquiv₀.subsingleton_congr.2 (subsingleton_of_forall_eq 0 fun g => ?_)
    have h1 : g.hom m = 0 := hl _ (by rw [← smul_eq_mul, ← map_smul, h0, map_zero])
    ext x
    obtain ⟨Q, rfl⟩ := hm x
    rw [map_smul, h1, smul_zero]
    rfl
  · exact absurd rfl hj
  · let S : ShortComplex (ModuleCat.{u} R) := .mk
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R R P))
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) (by
        ext
        simpa using h0)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff S).2 fun Q hQ => (hP Q).1 hQ
        mono_f := (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 hr)
        epi_g := (ModuleCat.epi_iff_surjective _).2 hm }
    have : Projective S.X₁ := (IsProjective.iff_projective (R := R) R).1 inferInstance
    have : Projective S.X₂ := (IsProjective.iff_projective (R := R) R).1 inferInstance
    have := hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
    exact HasProjectiveDimensionLT.subsingleton S.X₃ 2 _ (by omega) _

section Line

open LineAdjoint

variable {k : Type u} [Field k]

/-- `∑ cᵢ q(ξ) ξⁱ ↦ (∑ cᵢ ∂ⁱ) q(∂)`. -/
theorem sumOp_mul_map_C (c : k[X][X]) (q : k[X]) :
    sumOp k (c * q.map C) = sumOp k c * aeval (dOp k) q := by
  induction c using Polynomial.induction_on' with
  | add c d hc hd => rw [add_mul, map_add, map_add, add_mul, hc, hd]
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [Polynomial.map_add, mul_add, map_add, map_add, mul_add, hq, hr]
    | monomial j b =>
      rw [map_monomial, monomial_mul_monomial, sumOp_monomial, sumOp_monomial, aeval_monomial,
        ← Algebra.smul_def, mul_comm, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm,
        mul_assoc, pow_add]

/-- The value of `∑ cᵢ ∂ⁱ` at the function `1`. -/
theorem sumOp_apply_one (c : k[X][X]) : (sumOp k c).1 1 = c.coeff 0 := by
  induction c using Polynomial.induction_on' with
  | add c d hc hd => rw [map_add, coeff_add, ← hc, ← hd]; rfl
  | monomial i a =>
    rw [sumOp_monomial]
    rcases i with _ | i
    · rw [pow_zero, mul_one, coeff_monomial_same]
      exact mul_one a
    · rw [pow_succ, coeff_monomial_of_ne _ i.succ_ne_zero.symm]
      change (mulOp k a).1 ((dOp k ^ i).1 (derivative 1)) = 0
      rw [derivative_one, map_zero, map_zero]

theorem ringKrullDim_polynomial : ringKrullDim k[X] = 1 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

variable [CharZero k]

/-- An operator `q(∂)` with constant coefficients is not a zero divisor. -/
theorem eq_zero_of_mul_aeval {q : k[X]} (hq : q ≠ 0) {Q : diffOp k k[X]}
    (h : Q * aeval (dOp k) q = 0) : Q = 0 := by
  obtain ⟨c, rfl⟩ := (bijective_sumOp k).2 Q
  rw [← sumOp_mul_map_C] at h
  have h1 := (bijective_sumOp k).1 (h.trans (map_zero (sumOp k)).symm)
  have h2 : q.map C ≠ 0 := (Polynomial.map_ne_zero_iff C_injective).2 hq
  rw [(mul_eq_zero.1 h1).resolve_right h2, map_zero]

/-- An operator `q(∂)` with constant coefficients is not a zero divisor. -/
theorem eq_zero_of_aeval_mul {q : k[X]} (hq : q ≠ 0) {Q : diffOp k k[X]}
    (h : aeval (dOp k) q * Q = 0) : Q = 0 := by
  have h1 : shiftedAdjoint 0 (op (aeval (dOp k) q)) = aeval (dOp k) (q.comp (-X)) := by
    rw [shiftedAdjoint_op, ← aeval_algHom_apply, toOp_dOp, map_zero, add_zero, aeval_op_apply,
      unop_op, aeval_comp, map_neg, aeval_X]
  have h2 : shiftedAdjoint 0 (op Q) = 0 := by
    refine eq_zero_of_mul_aeval (q := q.comp (-X)) (fun h2 => hq ?_) ?_
    · rw [← comp_neg_X_comp_neg_X q, h2, zero_comp]
    · rw [← h1, ← map_mul, ← op_mul, h, op_zero, map_zero]
  exact op_injective ((shiftedAdjoint 0).injective (h2.trans (map_zero _).symm))

/-- A D-module on the line with one generator and one equation with constant coefficients is
holonomic. -/
theorem isHolonomicDModule_of_cyclic
    {hA : ∀ p ∈ minimalPrimes k[X], ringKrullDim (k[X] ⧸ p) = ringKrullDim k[X]}
    {M : ModuleCat.{u} (diffOp k k[X])} {m : M} {q : k[X]} (hq : q ≠ 0)
    (hm : ∀ x : M, ∃ Q : diffOp k k[X], Q • m = x)
    (hP : ∀ Q : diffOp k k[X], Q • m = 0 ↔ ∃ S, S * aeval (dOp k) q = Q) :
    IsHolonomicDModule k k[X] hA M := by
  refine ⟨.of_surjective (LinearMap.toSpanSingleton (diffOp k k[X]) M m) hm, fun j hj => ?_⟩
  refine subsingleton_ext_of_cyclic hm hP (fun Q => eq_zero_of_aeval_mul hq)
    (fun Q => eq_zero_of_mul_aeval hq) fun h => hj ?_
  rw [ringKrullDim_polynomial, h, Nat.cast_one]

/-- **The functions on the affine line are a holonomic D-module.** -/
theorem isHolonomicDModule_line
    (hA : ∀ p ∈ minimalPrimes k[X], ringKrullDim (k[X] ⧸ p) = ringKrullDim k[X]) :
    IsHolonomicDModule k k[X] hA (ModuleCat.of (diffOp k k[X]) k[X]) := by
  refine isHolonomicDModule_of_cyclic (m := (1 : k[X])) (q := X) X_ne_zero
    (fun a => ⟨mulOp k a, mul_one a⟩) fun Q => ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := (bijective_sumOp k).2 Q
    have h1 : c.coeff 0 = 0 := (sumOp_apply_one c).symm.trans h
    refine ⟨sumOp k c.divX, ?_⟩
    rw [← sumOp_mul_map_C, map_X]
    conv_rhs => rw [← c.divX_mul_X_add, h1, map_zero, add_zero]
  · rintro ⟨S, rfl⟩
    change S.1 ((aeval (dOp k) X : diffOp k k[X]).1 1) = 0
    rw [aeval_X]
    exact (congrArg S.1 derivative_one).trans (map_zero S.1)

/-- The class of `1` generates the module with the equation `p u = 0`, and its annihilator is the
left ideal of `p`. -/
theorem cyclic_quotient {R : Type u} [Ring R] {ι : Type*} [Nonempty ι] {P : ι → R} {p : R}
    (hP : ∀ i, P i = p) :
    (∀ x : R ⧸ Submodule.span R (Set.range P), ∃ Q : R, Q • Submodule.Quotient.mk 1 = x) ∧
      ∀ Q : R, Q • (Submodule.Quotient.mk 1 : R ⧸ Submodule.span R (Set.range P)) = 0 ↔
        ∃ S, S * p = Q := by
  have h1 : Set.range P = {p} := by rw [funext hP, Set.range_const]
  refine ⟨fun x => ?_, fun Q => ?_⟩
  · obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Q, congrArg Submodule.Quotient.mk (mul_one Q)⟩
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, h1,
      Submodule.mem_span_singleton]
    rfl

end Line

end ComplementaryLemmas.HolonomicParts
