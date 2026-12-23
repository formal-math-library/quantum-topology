/-
The invariant inner products on the representation compactly induced from a cuspidal type.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.Irreducible
import Canon.RepresentationTheory.Smooth.DiscreteSeries

/-!
# Invariant inner products on a compactly induced representation

## Main results

* `ComplementaryLemmas.CuspidalType.form_point`: the values of an invariant sesquilinear form, which is
  therefore unique up to a factor.
* `ComplementaryLemmas.CuspidalType.exists_isInvariantInnerProduct`: there is an invariant inner product.
-/

noncomputable section

open Representation ComplexConjugate

namespace ComplementaryLemmas.CuspidalType

variable {G : Type*} [Group G] [TopologicalSpace G] (T : CuspidalType G) [IsTopologicalGroup G]

theorem rep_point_one (j : T.J) : T.rep j (T.point 1) = (T.χ j : ℂ) • T.point 1 := by
  have := T.point_mul j⁻¹ 1
  rw [map_inv, Units.val_inv_eq_inv_val, inv_inv] at this
  rw [rep_point, one_mul, ← this, mul_one, InvMemClass.coe_inv]

omit [IsTopologicalGroup G] in
theorem conj_mul_self (j : T.J) : conj (T.χ j : ℂ) * T.χ j = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.unitary]
  simp

/-- An invariant sesquilinear form is determined by one value. -/
theorem form_point {B : T.Space →ₗ⋆[ℂ] T.Space →ₗ[ℂ] ℂ}
    (hB : ∀ g v w, B (T.rep g v) (T.rep g w) = B v w) (a b m : G) :
    B (T.point a) (T.rep m (T.point b)) = B (T.point 1) (T.point 1) * T.ext (a * m * b⁻¹) := by
  have key (x : G) : B (T.point 1) (T.rep x (T.point 1)) =
      B (T.point 1) (T.point 1) * T.ext x := by
    by_cases hx : x ∈ T.J
    · rw [T.rep_point_one ⟨x, hx⟩, map_smul, T.ext_of_mem hx, smul_eq_mul, mul_comm]
    · rw [T.ext_of_notMem hx, mul_zero]
      obtain ⟨k, -, h, hne⟩ := T.intertwine x hx
      by_contra h0
      have h₁ := hB (x * k * x⁻¹) (T.point 1) (T.rep x (T.point 1))
      rw [T.rep_point_one ⟨_, h⟩, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
        Module.End.mul_apply, T.rep_point_one k, (T.rep x).map_smul, (B _).map_smul,
        B.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h₁
      have h₂ : conj (T.χ ⟨_, h⟩ : ℂ) * T.χ k = 1 := by
        rw [mul_comm]
        exact mul_right_cancel₀ h0 (h₁.trans (one_mul _).symm)
      have h₃ := T.conj_mul_self ⟨_, h⟩
      exact hne (Units.ext (mul_left_cancel₀ (left_ne_zero_of_mul (h₃.trans_ne one_ne_zero))
        (h₃.trans h₂.symm)))
  have h₁ : T.point a = T.rep a⁻¹ (T.point 1) := by rw [rep_point, one_mul, inv_inv]
  have h₂ : T.rep m (T.point b) = T.rep a⁻¹ (T.rep (a * m * b⁻¹) (T.point 1)) := by
    rw [rep_point, rep_point, rep_point]
    congr 1
    group
  rw [h₁, h₂, hB, key]

/-- The product of the values of two vectors on a coset `J x`. -/
def coefficient (u v : T.Space) (q : Quotient (QuotientGroup.rightRel T.J)) : ℂ :=
  conj (u.1 q.out) * v.1 q.out

omit [IsTopologicalGroup G] in
theorem coefficient_mk (u v : T.Space) (x : G) :
    T.coefficient u v (Quotient.mk _ x) = conj (u.1 x) * v.1 x := by
  have h : x * (Quotient.mk (QuotientGroup.rightRel T.J) x).out⁻¹ ∈ T.J :=
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)
  have (w : T.Space) := T.apply_mul w ⟨_, h⟩ (Quotient.mk (QuotientGroup.rightRel T.J) x).out
  simp only [inv_mul_cancel_right] at this
  rw [this u, this v, map_mul, mul_mul_mul_comm, T.conj_mul_self, one_mul, coefficient]

theorem finite_coefficient (u v : T.Space) : (Function.support (T.coefficient u v)).Finite := by
  obtain ⟨C, hC, hfC⟩ := v.2.2.2
  obtain ⟨S, hS⟩ := T.exists_finset hC
  refine (S.finite_toSet.image (Quotient.mk _)).subset fun q hq => ?_
  obtain ⟨j, hj, c, hc, e⟩ := hfC (right_ne_zero_of_mul hq)
  obtain ⟨s, hs, h⟩ := hS c hc
  refine ⟨s, hs, ?_⟩
  rw [← q.out_eq, ← e]
  exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by
    simpa only [mul_assoc] using mul_mem hj h))

/-- The inner product for which the vectors supported on one coset, of absolute value one there, are
orthonormal. -/
def form : T.Space →ₗ⋆[ℂ] T.Space →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => ∑ᶠ q, T.coefficient u v q)
    (fun u u' v => by
      rw [← finsum_add_distrib (T.finite_coefficient u v) (T.finite_coefficient u' v)]
      exact finsum_congr fun q => by simp [coefficient, add_mul])
    (fun c u v => by
      rw [smul_eq_mul, mul_finsum]
      exact finsum_congr fun q => by simp [coefficient, mul_assoc])
    (fun u v v' => by
      rw [← finsum_add_distrib (T.finite_coefficient u v) (T.finite_coefficient u v')]
      exact finsum_congr fun q => by simp [coefficient, mul_add])
    (fun c u v => by
      rw [RingHom.id_apply, smul_eq_mul, mul_finsum]
      exact finsum_congr fun q => by simp [coefficient, mul_left_comm])

theorem form_apply (u v : T.Space) : T.form u v = ∑ᶠ q, T.coefficient u v q := rfl

/-- **The representation compactly induced from a cuspidal type is unitary.** -/
theorem isInvariantInnerProduct_form : IsInvariantInnerProduct T.rep T.form := by
  refine ⟨⟨fun u v => ?_⟩, fun v hv => ?_, fun g v w => ?_⟩
  · rw [form_apply, form_apply, finsum_eq_sum _ (T.finite_coefficient u v), map_sum,
      finsum_eq_sum_of_support_subset (s := (T.finite_coefficient u v).toFinset) _ fun q hq => ?_]
    · exact Finset.sum_congr rfl fun q _ => by simp [coefficient, mul_comm]
    · have := mul_ne_zero_iff.1 (show T.coefficient v u q ≠ 0 from hq)
      simpa [coefficient, and_comm] using this
  · obtain ⟨x, hx⟩ : ∃ x, v.1 x ≠ 0 := by
      by_contra! h
      exact hv (Subtype.ext (funext h))
    have hq (q) : (T.coefficient v v q).re = Complex.normSq (v.1 q.out) := by
      rw [coefficient, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [form_apply, finsum_eq_sum _ (T.finite_coefficient v v), Complex.re_sum]
    refine Finset.sum_pos' (fun q _ => by rw [hq]; exact Complex.normSq_nonneg _)
      ⟨Quotient.mk _ x, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset, Function.mem_support, coefficient_mk]
      simpa using hx
    · rw [coefficient_mk, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hx
  · let e : Quotient (QuotientGroup.rightRel T.J) ≃ Quotient (QuotientGroup.rightRel T.J) :=
      Quotient.congr (Equiv.mulRight g) fun a b => by
        have h : b * g * (a * g)⁻¹ = b * a⁻¹ := by group
        exact QuotientGroup.rightRel_apply.trans
          (h ▸ (QuotientGroup.rightRel_apply (x := a * g) (y := b * g)).symm)
    rw [form_apply, form_apply, ← finsum_comp_equiv e (f := T.coefficient v w)]
    refine finsum_congr fun q => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      exact (T.coefficient_mk (T.rep g v) (T.rep g w) x).trans
        (T.coefficient_mk v w (x * g)).symm

theorem form_point_one : T.form (T.point 1) (T.point 1) = 1 := by
  rw [form_apply, finsum_eq_single _ (Quotient.mk _ 1) fun q hq => ?_, coefficient_mk, point_apply,
    inv_one, mul_one, T.ext_one, map_one, mul_one]
  refine mul_eq_zero_of_right _ (T.ext_of_notMem fun h => hq ?_)
  rw [← q.out_eq]
  exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using inv_mem h))

end ComplementaryLemmas.CuspidalType
