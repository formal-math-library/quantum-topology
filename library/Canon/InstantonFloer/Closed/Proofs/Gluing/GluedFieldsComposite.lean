/-
Two solutions of interpolating data, glued on the fields with smooth weights.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsAfter
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedComposite

/-!
# The corrected fields of a spliced pair of solutions

Two fields with brackets, each constant on both rays and equal to one field between them, and two
solutions with uniquely solvable linearised equations give, with smooth weights of a slope small
against their rate, the composite solution.  For every long neck the spliced path has exactly one
small weighted correction, exponentially small, and near it the linearised equation with the slope
of the weights is uniquely solvable with one bound.

## Main results

* `FarTopology.InstantonClosed.exists_gluedComposite_field`: the composite of two fields with
  smooth weights.
-/

open Set Filter Topology InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {i : S →ₗ[ℝ] X} {A A' : ℝ → S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X}
  {Φ Φ' : ℝ → X → X} {Λ Λ' : ℝ → X →L[ℝ] X →L[ℝ] X} {p p' g g' : ℝ → X} {b : X}

/-- **The composite of two fields with smooth weights.**  Fields constant on both rays of time and
one between them, two solutions with uniquely solvable linearised equations and pieces of a rate
`μ` glue, with the smooth weights of some rate `δ` with `2 δ < μ`, for all long necks. -/
theorem exists_gluedComposite_field
    (hpieces : ∃ (μ C : ℝ) (d d' : ℝ → X), 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hA : ∀ s, 1 ≤ s → A s = A₁) (hA' : ∀ s, s ≤ -1 → A' s = A₁)
    (hΦr : (∀ s, 1 ≤ s → Φ s = Φ 1) ∧ ∀ s, s ≤ 0 → Φ s = Φ 0)
    (hΦr' : (∀ s, 1 ≤ s → Φ' s = Φ' 1) ∧ ∀ s, s ≤ 0 → Φ' s = Φ' 0)
    (hΛr : ∀ s, 1 ≤ s → Λ s = Λ 1) (hΛr' : ∀ s, s ≤ 0 → Λ' s = Λ' 0)
    (hmid : Φ' 0 = Φ 1 ∧ Λ' 0 = Λ 1)
    (hΦd : ∀ s, Differentiable ℝ (Φ s)) (hΦd' : ∀ s, Differentiable ℝ (Φ' s))
    (hΦc : Continuous (Function.uncurry Φ)) (hΦc' : Continuous (Function.uncurry Φ'))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)))
    (hΦD' : Continuous (Function.uncurry fun t => fderiv ℝ (Φ' t)))
    (hΛc : Continuous Λ) (hΛc' : Continuous Λ')
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    (hΦb' : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ' t x - Φ' t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ' t) x - fderiv ℝ (Φ' t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ' t x - Λ' t y‖ ≤ k * ‖x - y‖)
    (hwp : IsWeakPath i A 0 (fun s => g s - -Φ s (p s)) p)
    (hwp' : IsWeakPath i A' 0 (fun s => g' s - -Φ' s (p' s)) p')
    (hR₀ : ∀ B : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B s = -(fderiv ℝ (Φ s) (p s) + Λ s (p s))) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X), ∀ f v : ℝ →ᵇ X, IsWeakPath i A B f v ↔ v = R f)
    (hR₁ : ∀ B : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B s = -(fderiv ℝ (Φ' s) (p' s) + Λ' s (p' s))) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X), ∀ f v : ℝ →ᵇ X, IsWeakPath i A' B f v ↔ v = R f) :
    ∃ δ μ T₀ C' c ρ : ℝ, 0 < δ ∧ 2 * δ < μ ∧ 0 < ρ ∧ 2 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      ∃ P w v : ℝ →ᵇ X,
        (∀ t, P t = preglue b p p' T t) ∧
        (∀ t, v t = Real.exp (-(weightExponent (-δ) 0 (t + T) + weightExponent 0 δ (t - T))) •
          w t) ∧
        IsWeakPath i (gluedField A A' T) 0 (fun t => preglue 0 g g' T t +
          gluedField Φ Φ' T t (P t + v t) + gluedField Λ Λ' T t (P t) (v t))
          (fun t => P t + v t) ∧
        ‖w‖ ≤ C' * Real.exp (-μ * T) ∧
        (∀ u : ℝ →ᵇ X, ‖u‖ ≤ ρ → IsWeakPath i (gluedField A A' T) 0
            (fun t => preglue 0 g g' T t +
              gluedField Φ Φ' T t (P t + Real.exp (-(weightExponent (-δ) 0 (t + T) +
                weightExponent 0 δ (t - T))) • u t) +
              gluedField Λ Λ' T t (P t) (Real.exp (-(weightExponent (-δ) 0 (t + T) +
                weightExponent 0 δ (t - T))) • u t))
            (fun t => P t + Real.exp (-(weightExponent (-δ) 0 (t + T) +
              weightExponent 0 δ (t - T))) • u t) → u = w) ∧
        ∀ (x : ℝ → X) (B : ℝ →ᵇ (X →L[ℝ] X)), (∀ t, ‖x t‖ ≤ ρ) →
          (∀ t, B t = -(fderiv ℝ (gluedField Φ Φ' T t) (P t + x t) +
              gluedField Λ Λ' T t (P t + x t)) -
            (deriv (weightExponent (-δ) 0) (t + T) + deriv (weightExponent 0 δ) (t - T)) •
              ContinuousLinearMap.id ℝ X) →
          (∀ f u : ℝ →ᵇ X, IsWeakPath i (gluedField A A' T) B f u → ‖u‖ ≤ c * ‖f‖) ∧
          ∀ f : ℝ →ᵇ X, ∃ u : ℝ →ᵇ X, IsWeakPath i (gluedField A A' T) B f u := by
  obtain ⟨μ, C, d, d', hμ, hp, hp'⟩ := hpieces
  obtain ⟨Bp, hBp⟩ := exists_linearisedTerm hΦD hΛc hΦb hΦr hp.continuous hp.norm_le
  obtain ⟨Bp', hBp'⟩ := exists_linearisedTerm hΦD' hΛc' hΦb' hΦr'
    (p := p') (by simpa [Function.comp_def] using hp'.continuous.comp continuous_neg)
    (fun s => by simpa using hp'.norm_le (-s))
  obtain ⟨R₀, hR₀⟩ := hR₀ Bp hBp
  obtain ⟨R₁, hR₁⟩ := hR₁ Bp' hBp'
  obtain ⟨D, hD, hwb⟩ := exists_weightExponent_end_bounds
  obtain ⟨δ, hδ, hδμ, h₀, h₁⟩ : ∃ δ, 0 < δ ∧ 2 * δ < μ ∧ D * δ * ‖R₀‖ ≤ 1 / 2 ∧
      D * δ * ‖R₁‖ ≤ 1 / 2 := by
    set N := (D + 1) * (‖R₀‖ + ‖R₁‖ + 1) with hN
    have hN0 : 0 < N := by positivity
    obtain ⟨δ, hδ, hδN, hδμ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 / (2 * N) ∧ δ ≤ μ / 4 :=
      ⟨_, lt_min (by positivity) (by linarith), min_le_left _ _, min_le_right _ _⟩
    have h : ∀ r, 0 ≤ r → r ≤ ‖R₀‖ + ‖R₁‖ + 1 → D * δ * r ≤ 1 / 2 := fun r hr hr' => by
      have := (le_div_iff₀ (by positivity)).1 hδN
      nlinarith [mul_le_mul (show D ≤ D + 1 by linarith) hr' hr (by linarith)]
    exact ⟨δ, hδ, by linarith, h _ R₀.opNorm_nonneg (by linarith [R₁.opNorm_nonneg]),
      h _ R₁.opNorm_nonneg (by linarith [R₀.opNorm_nonneg])⟩
  have hdc : ∀ a b : ℝ, Continuous (deriv (weightExponent a b)) := fun a b =>
    (contDiff_infty_iff_deriv.1 (contDiff_weightExponent a b)).2.continuous
  obtain ⟨B₀, S₀, hB₀, hS₀⟩ := exists_weightedSolutionPiece hR₀ (hdc (-δ) 0)
    (fun s => (hwb δ hδ.le s).1.2.2.2.1) h₀
  obtain ⟨B₁, S₁, hB₁, hS₁⟩ := exists_weightedSolutionPiece hR₁ (hdc 0 δ)
    (fun s => (hwb δ hδ.le s).2.1.2.2.2.1) h₁
  obtain ⟨k, hk, hk'⟩ := hΦb (C + 1)
  obtain ⟨k₂, hk₂, hk₂'⟩ := hΦb' (C + 1)
  have hneg : ∀ {f : X → X} (x : X), fderiv ℝ (fun y => -f y) x = -fderiv ℝ f x := fun x =>
    fderiv_fun_neg
  obtain ⟨T₀, C', c, ρ, hρ, hT₀, hall⟩ := exists_gluedComposite
    (G := fun s x => -Φ s x) (G' := fun s x => -Φ' s x) (G₂ := fun x => -Φ 1 x)
    (K := k.toNNReal) (E := fun s x => -Λ s x) (E' := fun s x => -Λ' s x)
    (E₂ := fun x => -Λ 1 x) (k := max k k₂) (B₀ := B₀) (B₁ := B₁)
    (φ₀ := weightExponent (-δ) 0) (φ₁ := weightExponent 0 δ)
    hp hp' hμ hA hA' (fun s hs => funext fun x => by rw [hΦr.1 s hs])
    (fun s hs => funext fun x => by rw [hΦr'.2 s (by linarith), hmid.1])
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk, neg_sub_neg, norm_sub_rev x y]
      rw [mem_closedBall_zero_iff] at hx hy
      exact (hk' 1 y x (hy.trans (le_add_of_nonneg_right zero_le_one))
        (hx.trans (le_add_of_nonneg_right zero_le_one))).1)
    (fun s hs => funext fun x => by rw [hΛr s hs])
    (fun s hs => funext fun x => by rw [hΛr' s (by linarith), hmid.2])
    (fun s => (hΦd s).neg) (fun s => (hΦd' s).neg) hΦc.neg hΦc'.neg
    (by simpa only [hneg, Function.uncurry_def, Pi.neg_def] using hΦD.neg)
    (by simpa only [hneg, Function.uncurry_def, Pi.neg_def] using hΦD'.neg)
    ((hΛc.comp continuous_fst).clm_apply continuous_snd).neg
    ((hΛc'.comp continuous_fst).clm_apply continuous_snd).neg
    (hk.trans (le_max_left k k₂))
    (fun s x y hx hy => by
      simp only [hneg, neg_sub_neg]
      rw [norm_sub_rev x y]
      exact ⟨(hk' s y x hy hx).2.1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        (hk' s y x hy hx).2.2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)
    (fun s x y hx hy => by
      simp only [hneg, neg_sub_neg]
      rw [norm_sub_rev x y]
      exact ⟨(hk₂' s y x hy hx).2.1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
        (hk₂' s y x hy hx).2.2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩)
    (fun s => ⟨(hwb δ hδ.le s).1.1, (hwb δ hδ.le s).1.2.1⟩)
    (fun s => ⟨(hwb δ hδ.le s).2.1.1, (hwb δ hδ.le s).2.1.2.1⟩) (hdc _ _) (hdc _ _)
    (fun s hs => (hwb δ hδ.le s).1.2.2.2.2 (by linarith))
    (fun s hs => (hwb δ hδ.le s).2.1.2.2.2.2 (by linarith)) hwp hwp'
    (fun s => by rw [hB₀, hBp, hneg, neg_add]) (fun s => by rw [hB₁, hBp', hneg, neg_add])
    hS₀ hS₁
  refine ⟨δ, μ, T₀, C', c, ρ, hδ, hδμ, hρ, hT₀, fun T hT => ?_⟩
  obtain ⟨P, w, v, hP, hv, heq, hw, huniq, hlin⟩ := hall T hT
  have hG : ∀ t, gluedField (fun s x => -Φ s x) (fun s x => -Φ' s x) T t =
      fun x => -gluedField Φ Φ' T t x := fun t => by
    unfold gluedField
    split <;> rfl
  have hE : ∀ t x, gluedField (fun s x => -Λ s x) (fun s x => -Λ' s x) T t x =
      -gluedField Λ Λ' T t x := fun t x => by
    unfold gluedField
    split <;> rfl
  refine ⟨P, w, v, hP, hv, ?_, hw, fun u hu hu' => huniq u hu ?_,
    fun x B hx hB => hlin x B hx fun t => ?_⟩
  · simpa only [hG, hE, sub_neg_eq_add, neg_apply] using heq
  · simpa only [hG, hE, sub_neg_eq_add, neg_apply] using hu'
  · rw [hB, hG, hE, hneg, neg_add]

end FarTopology.InstantonClosed

end
