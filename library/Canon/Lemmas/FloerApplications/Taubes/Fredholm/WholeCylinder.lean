/-
The Cauchy-Riemann operator on the whole cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Gap
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SimpleKernel

/-!
# The operator with one loop on the whole cylinder

For a loop `A` of symmetric maps the equation `∂ₛ f + i ∂ₜ f + A f = g` on the cylinder has exactly
one solution among the functions that decay exponentially as the height tends to infinity and grow
less than every exponential as it tends to minus infinity.

## Main results

* `FarFloer.Taubes.existsUnique_cylinderOperator`
-/

open EmbeddedContact.Ends Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ} {f g : ℝ → ℝ → ℂ}

/-- A function on the cylinder seen from the other end. -/
private theorem cylinderOperator_neg_neg (s t : ℝ) :
    cylinderOperator (fun _ t => -A (-t)) (fun s t => f (-s) (-t)) s t =
      -cylinderOperator (fun _ => A) f (-s) (-t) := by
  have h1 : deriv (fun s' => f (-s') (-t)) s = -deriv (fun s' => f s' (-t)) (-s) :=
    deriv_comp_neg (fun s' => f s' (-t)) s
  have h2 : deriv (fun t' => f (-s) (-t')) t = -deriv (f (-s)) (-t) := deriv_comp_neg (f (-s)) t
  simp only [cylinderOperator, h1, h2, neg_apply]
  ring

/-- An exponential bound as a bound with a weight. -/
private theorem norm_exp_mul_le {c C : ℝ} (h : ∀ s t, ‖f s t‖ ≤ C * Real.exp (-c * s)) (s t : ℝ) :
    ‖Real.exp (c * s) * f s t‖ ≤ C := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h s t) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Small constants make a loop nondegenerate. -/
private theorem exists_nondegenerate_add (hA : IsSymmetricLoop A) : ∃ ε > 0, ∀ c : ℝ, c ≠ 0 →
    |c| ≤ ε → IsNondegeneratePotential fun t => A t + c • ContinuousLinearMap.id ℝ ℂ := by
  obtain ⟨ε, hε, h⟩ := exists_nondegenerate_sub hA.contDiff hA.periodic hA.inner_apply
  refine ⟨ε, hε, fun c hc hcε => ?_⟩
  have h1 := h (-c) (neg_ne_zero.2 hc) (by rwa [abs_neg])
  have h2 : (fun t => A t - (-c) • ContinuousLinearMap.id ℝ ℂ) =
      fun t => A t + c • ContinuousLinearMap.id ℝ ℂ := funext fun t => by
    ext1 z
    simp
  rwa [h2] at h1

/-- The operator with a weight. -/
private theorem cylinderOperator_weight (hf : IsPeriodicField f) (c s t : ℝ) :
    cylinderOperator (fun _ t => A t + (-c) • .id ℝ ℂ) (fun s t => Real.exp (c * s) * f s t) s t =
      Real.exp (c * s) * cylinderOperator (fun _ => A) f s t := by
  have h : (fun (_ : ℝ) t => A t + (-c) • ContinuousLinearMap.id ℝ ℂ +
      c • ContinuousLinearMap.id ℝ ℂ) = fun _ => A := funext fun _ => funext fun t => by
    ext1 z
    simp
  rw [cylinderOperator_exp_mul (fun t => A t + (-c) • .id ℝ ℂ) hf.smooth.contDiffAt, h]

/-- Solutions that grow slowly at the other end. -/
private theorem exists_growth_le (hA : IsSymmetricLoop A) :
    ∃ ε > 0, ∀ {f : ℝ → ℝ → ℂ} {a c B D : ℝ}, IsPeriodicField f → 0 < a → a ≤ c → c ≤ ε →
      (∀ s t, ‖f s t‖ ≤ B * Real.exp (-c * s)) →
        (∀ s t, ‖cylinderOperator (fun _ => A) f s t‖ ≤ D * Real.exp (-a * s)) →
          ∃ C, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s) := by
  have hA' : IsSymmetricLoop fun t => -A (-t) :=
    ⟨(hA.contDiff.comp contDiff_neg).neg, fun t => by
      have h := hA.periodic (-(t + 1))
      rw [neg_add_rev, neg_add_cancel_comm] at h
      rw [h, neg_add_rev], fun t v w => by
      rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right, hA.inner_apply]⟩
  obtain ⟨ε, hε, h⟩ := exists_nondegenerate_add hA'
  refine ⟨ε, hε, fun {f a c B D} hf ha hac hc hB hD => ?_⟩
  have hf' : IsPeriodicField fun s t => f (-s) (-t) :=
    ⟨hf.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd.neg), fun s t => by
      have h := hf.periodic (-s) (-(t + 1))
      rw [neg_add_rev, neg_add_cancel_comm] at h
      rw [h, neg_add_rev]⟩
  obtain ⟨E, hE⟩ := hf'.isEndField.hasGrowth hA' hac
    (fun x hx => h x (ha.trans_le hx.1).ne' (by
      rw [abs_of_pos (ha.trans_le hx.1)]
      exact hx.2.trans hc))
    ⟨B, .of_forall fun s t => by simpa using hB (-s) (-t)⟩ ⟨D, .of_forall fun s t => by
      rw [cylinderOperator_neg_neg, norm_neg]
      simpa using hD (-s) (-t)⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1 hE
  obtain ⟨K, hK⟩ := hf.exists_bound (max R 0)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0)
  refine ⟨max (max B E) K, fun s t => ?_⟩
  rcases le_total 0 s with hs | hs
  · exact (hB s t).trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      (hB0.trans ((le_max_left _ _).trans (le_max_left _ _))))
  rcases le_total R (-s) with hs' | hs'
  · have h8 : ‖f (- -s) (- -t)‖ ≤ E * Real.exp (a * -s) := hR (-s) hs' (-t)
    rw [neg_neg, neg_neg, mul_neg, ← neg_mul] at h8
    exact h8.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (Real.exp_pos _).le)
  · refine (hK s t (abs_le.2 ⟨?_, ?_⟩)).trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (hB0.trans ((le_max_left _ _).trans (le_max_left _ _))) (Real.one_le_exp (by nlinarith))))
    · linarith [le_max_left R 0]
    · linarith [le_max_right R 0]

/-- **The equation on the whole cylinder** has exactly one solution that decays as the height tends
to infinity and grows less than every exponential as it tends to minus infinity. -/
theorem existsUnique_cylinderOperator (hA : IsSymmetricLoop A) (hg : g ∈ cylinderFields) :
    ∃! f, f ∈ cylinderFields ∧ cylinderOperator (fun _ => A) f = g := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_nondegenerate_add hA
  obtain ⟨ε₂, hε₂, h2⟩ := exists_growth_le hA
  have h3 {c : ℝ} (hc : 0 < c) (hcε : c ≤ ε₁) := exists_bounded_solution_potential
    (hA.add_smul_id (-c)).contDiff (hA.add_smul_id (-c)).periodic (hA.add_smul_id (-c)).inner_apply
      (h1 (-c) (neg_ne_zero.2 hc.ne') (by rwa [abs_neg, abs_of_pos hc]))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨δ, hδ, hgb⟩ := exists_exp_bound hg
    set c := min (min ε₁ ε₂) δ
    have hc : 0 < c := lt_min (lt_min hε₁ hε₂) hδ
    obtain ⟨D, hD⟩ := hgb c hc (min_le_right _ _)
    obtain ⟨_, -, h4⟩ := h3 hc ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨F, hF, ⟨B, hB⟩, hFg⟩ := h4 _ (operator_exp_mul (isPeriodicField_of_mem hg) c 0 0 0).1
      ⟨D, norm_exp_mul_le hD⟩
    have hf := (operator_exp_mul hF (-c) 0 0 0).1
    set f : ℝ → ℝ → ℂ := fun s t => Real.exp (-c * s) * F s t
    have hfF : (fun s t => Real.exp (c * s) * f s t) = F := funext₂ fun s t => by
      simp only [f]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    have hfg : cylinderOperator (fun _ => A) f = g := funext₂ fun s t => by
      have h7 := cylinderOperator_weight (A := A) hf c s t
      rw [hfF, hFg] at h7
      exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h7).symm
    refine ⟨f, mem_cylinderFields hf hc fun a ha hac => ?_, hfg⟩
    obtain ⟨D, hD⟩ := hgb a ha (hac.trans (min_le_right _ _))
    refine h2 (B := B) hf ha hac ((min_le_left _ _).trans (min_le_right _ _)) (fun s t => ?_)
      (hfg ▸ hD)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le
  · rintro f₁ f₂ ⟨hf₁, hfg₁⟩ ⟨hf₂, hfg₂⟩
    obtain ⟨δ₁, hδ₁, h4⟩ := exists_exp_bound hf₁
    obtain ⟨δ₂, hδ₂, h5⟩ := exists_exp_bound hf₂
    set c := min ε₁ (min δ₁ δ₂)
    have hc : 0 < c := lt_min hε₁ (lt_min hδ₁ hδ₂)
    obtain ⟨C, h6, -⟩ := h3 hc (min_le_left _ _)
    obtain ⟨B₁, hB₁⟩ := h4 c hc ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨B₂, hB₂⟩ := h5 c hc ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hd, h7⟩ := loop_cylinderOperator_sub hA (isPeriodicField_of_mem hf₁)
      (isPeriodicField_of_mem hf₂)
    have h8 := h6 (fun s t => Real.exp (c * s) * (f₁ s t - f₂ s t))
      (operator_exp_mul hd c 0 0 0).1 ⟨B₁ + B₂, fun s t => by
        rw [mul_sub]
        exact (norm_sub_le _ _).trans
          (add_le_add (norm_exp_mul_le hB₁ s t) (norm_exp_mul_le hB₂ s t))⟩ 0 fun s t => by
        have h9 : cylinderOperator (fun _ => A) (fun s t => f₁ s t - f₂ s t) s t =
            cylinderOperator (fun _ => A) f₁ s t - cylinderOperator (fun _ => A) f₂ s t :=
          congrFun (congrArg Subtype.val (h7 s).2) t
        rw [cylinderOperator_weight hd, h9, hfg₁, hfg₂, sub_self, mul_zero, norm_zero]
    funext s t
    have h9 := h8 s t
    rw [mul_zero, norm_le_zero_iff] at h9
    exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left
      (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'))

end FarFloer.Taubes
