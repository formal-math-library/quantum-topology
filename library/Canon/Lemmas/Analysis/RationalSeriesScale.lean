/-
The value of a rational series in a scaled variable.
-/
import Canon.Lemmas.QuantumGroup.GTL.Sequence

/-!
# The value of a rational series in a scaled variable

Multiplying the coefficient of `u^(-r-1)` by `a^(r+1)` is replacing `u` by `u / a`.
-/

namespace RationalSeries

open Polynomial LinearRecurrence QuantumGroup.GTL

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The value of a scaled series.** -/
theorem value_scale {a : ℂ} (ha : a ≠ 0) (c : ℕ → V) (w : ℂ) :
    value (fun r => a ^ (r + 1) • c r) (a * w) = value c w := by
  have hcomp : ∀ (d : ℕ → V) (b : ℂ) (g : ℂ[X]),
      evalSeq (fun r => b ^ (r + 1) • d r) g = b • evalSeq d (g.comp (C b * X)) := by
    intro d b g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_comp, map_add, smul_add, hp, hq]
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_comp, X_pow_comp, mul_pow, ← map_pow,
        ← smul_eq_C_mul, map_smul, map_smul, map_smul, evalSeq_X_pow, evalSeq_X_pow, smul_smul,
        smul_smul, smul_smul]
      congr 1
      ring
  have hgen : ∀ (d : ℕ → V) {b : ℂ}, b ≠ 0 → ∀ {g : ℂ[X]},
      IsGeneratingPoly g (fun r => b ^ (r + 1) • d r) → IsGeneratingPoly (g.comp (C b * X)) d := by
    intro d b hb g hg
    refine isGeneratingPoly_iff.2 fun k => ?_
    have := isGeneratingPoly_iff.1 hg (k.comp (C b⁻¹ * X))
    rw [hcomp, mul_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul, comp_X] at this
    exact (smul_eq_zero.1 this).resolve_left hb
  by_cases hex : ∃ g : ℂ[X], IsGeneratingPoly g (fun r => a ^ (r + 1) • c r) ∧ g.eval (a * w) ≠ 0
  · obtain ⟨g', hg', hgw'⟩ := hex
    have hg : IsGeneratingPoly (g'.comp (C a * X)) c := hgen c ha hg'
    have hgw : (g'.comp (C a * X)).eval w ≠ 0 := by simpa [eval_comp] using hgw'
    obtain ⟨P, K, hP, hPc⟩ := exists_isAdapted
      ⟨_, fun e => hgw (by rw [e, eval_zero]), hg⟩
    obtain ⟨P', K', hP', hPc'⟩ := exists_isAdapted ⟨g', fun e => hgw' (by rw [e, eval_zero]), hg'⟩
    have hw : w ∉ P := fun hwP => hgw ((hPc ▸ Finset.mem_coe.2 hwP : w ∈ poles c) _ hg)
    have hw' : a * w ∉ P' := fun hwP => hgw'
      ((hPc' ▸ Finset.mem_coe.2 hwP : a * w ∈ poles (fun r => a ^ (r + 1) • c r)) _ hg')
    rw [hP'.value_eq hw', hP.value_eq hw]
    have key := hP'.evalSeq_resolvent_mul hw' ((resolvent P K w).comp (C a⁻¹ * X))
    rw [hcomp, hcomp, mul_comp, mul_comp, comp_assoc, mul_comp, C_comp, X_comp, sub_comp, C_comp,
      X_comp, ← mul_assoc (C a⁻¹), ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, comp_X] at key
    set S := (resolvent P' K' (a * w)).comp (C a * X)
    rw [hcomp, ← hP.evalSeq_resolvent_mul hw S]
    refine Eq.trans ?_ (smul_right_injective V ha key)
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    rw [map_mul]
    ring
  · rw [value, dif_neg hex, value, dif_neg]
    rintro ⟨g, hg, hgw⟩
    refine hex ⟨g.comp (C a⁻¹ * X), hgen _ (inv_ne_zero ha) ?_, ?_⟩
    · convert hg using 1
      funext r
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]
    · simpa [eval_comp, ← mul_assoc, inv_mul_cancel₀ ha] using hgw

end RationalSeries
