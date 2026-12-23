/-
A circle-valued function off a link whose windings are linking numbers.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.SolidAngleCutoff

/-!
# Angle functions of links

The product of the cut off solid angles of the components of a link of `ℝ³` is a function to the
unit circle of `ℂ`, continuous off the link and one far away; along a closed curve in a given
bounded set its turns are the sum of the linking numbers of the curve with the components.

## Main results

* `Knot.Link.exists_angleFunction`: the function.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

/-- **The angle function of a link.** -/
theorem exists_angleFunction {m : ℕ} (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Bornology.IsBounded Q) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℂ) (R : ℝ), ContinuousOn f C.carrierᶜ ∧ (∀ x, ‖f x‖ = 1) ∧
      (∀ x, R ≤ ‖x‖ → f x = 1) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 γ → Function.Periodic γ (2 * Real.pi) →
        (∀ t, γ t ∈ Q) → (∀ t, γ t ∉ C.carrier) →
        ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t * Complex.I) = f (γ t)) ∧
          ℓ (2 * Real.pi) - ℓ 0 = 2 * Real.pi * ∑ c, (curveLinkingNumber (C c) γ : ℝ) := by
  choose u R hu huR huQ using fun c : Fin m =>
    exists_circle_map_solidAngle (C.contDiff c) (C.periodic c) hQ
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ c, R c ≤ R₀ :=
    ⟨∑ c, |R c|, fun c => (le_abs_self _).trans
      (Finset.single_le_sum (fun b _ => abs_nonneg (R b)) (Finset.mem_univ c))⟩
  refine ⟨fun x => ∏ c, (u c x : ℂ), R₀, ?_, fun x => ?_, fun x hx => ?_, fun γ hγ hγp hγQ hγC => ?_⟩
  · refine continuousOn_finsetProd _ fun c _ => (hu c).continuousOn.mono ?_
    exact compl_subset_compl.2 fun x ⟨t, ht⟩ => mem_iUnion.2 ⟨c, t, ht⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun c _ => Circle.norm_coe _
  · refine Finset.prod_eq_one fun c _ => ?_
    rw [huR c x ((hR₀ c).trans hx), Circle.coe_one]
  have hC1 : ∀ c, ContDiff ℝ 1 (C c) := fun c => (C.contDiff c).of_le (by simp)
  have hne : ∀ c s t, C c s ≠ γ t := fun c s t e => hγC t (mem_iUnion.2 ⟨c, s, e⟩)
  choose F hF hFΩ hF2 using fun c : Fin m =>
    exists_lift_solidAngleAt (hC1 c) (C.periodic c) hγ (hne c)
  choose a ha using fun c : Fin m => QuotientAddGroup.mk_surjective (solidAngleAt (C c) (γ 0))
  have hval : ∀ c t, Complex.exp ((((F c t + a c) / 2 : ℝ) : ℂ) * Complex.I) = (u c (γ t) : ℂ) := by
    intro c t
    rw [huQ c _ (hγQ t), ← Circle.coe_exp]
    congr 1
    have h2 : solidAngleAt (C c) (γ t) = ((F c t + a c : ℝ) : AddCircle (4 * Real.pi)) := by
      have hc : ((a c : ℝ) : AddCircle (4 * Real.pi)) = solidAngleAt (C c) (γ 0) := ha c
      rw [AddCircle.coe_add, hFΩ, hc]
      abel
    rw [h2, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
    ring
  refine ⟨fun t => ∑ c, (F c t + a c) / 2, by fun_prop, fun t => ?_, ?_⟩
  · rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun c _ => hval c t
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨k, hk⟩ := exists_int_linkingIntegral (hC1 c) hγ (C.periodic c) hγp (hne c)
    have hlk : curveLinkingNumber (C c) γ = k := by
      rw [curveLinkingNumber, hk, mul_div_cancel_left₀ _ (by positivity), round_intCast]
    rw [hlk]
    linear_combination (1 / 2) * hF2 c + (1 / 2) * hk

end Knot.Link
