/-
The linearised equations near a spliced pair of solutions, without weights.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsComposite

/-!
# No kernel near a spliced pair

Two fields with brackets as in the composite of two solutions, with uniquely solvable linearised
equations along the solutions, have on a long neck no bounded kernel near the spliced path.  No
weight enters, so sections which decay at any rate are covered.

## Main results

* `FarTopology.InstantonClosed.eventually_eq_zero_of_gluedField`: no kernel near the spliced path.
-/

open Set Filter Topology InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {i : S →ₗ[ℝ] X} {A A' : ℝ → S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X}
  {Φ Φ' : ℝ → X → X} {Λ Λ' : ℝ → X →L[ℝ] X →L[ℝ] X} {p p' : ℝ → X} {b : X}

/-- **No kernel near the spliced path.**  Where the linearised equations along two pieces are
uniquely solvable, those near the spliced path of a long neck have no bounded kernel. -/
theorem eventually_eq_zero_of_gluedField
    (hpieces : ∃ (μ C : ℝ) (d d' : ℝ → X), 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hA : ∀ s, 1 ≤ s → A s = A₁) (hA' : ∀ s, s ≤ -1 → A' s = A₁)
    (hΦr : (∀ s, 1 ≤ s → Φ s = Φ 1) ∧ ∀ s, s ≤ 0 → Φ s = Φ 0)
    (hΦr' : (∀ s, 1 ≤ s → Φ' s = Φ' 1) ∧ ∀ s, s ≤ 0 → Φ' s = Φ' 0)
    (hΛr : ∀ s, 1 ≤ s → Λ s = Λ 1) (hΛr' : ∀ s, s ≤ 0 → Λ' s = Λ' 0)
    (hmid : Φ' 0 = Φ 1 ∧ Λ' 0 = Λ 1)
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)))
    (hΦD' : Continuous (Function.uncurry fun t => fderiv ℝ (Φ' t)))
    (hΛc : Continuous Λ) (hΛc' : Continuous Λ')
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    (hΦb' : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ' t x - Φ' t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ' t) x - fderiv ℝ (Φ' t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ' t x - Λ' t y‖ ≤ k * ‖x - y‖)
    (hR₀ : ∀ B : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B s = -(fderiv ℝ (Φ s) (p s) + Λ s (p s))) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X), ∀ f v : ℝ →ᵇ X, IsWeakPath i A B f v ↔ v = R f)
    (hR₁ : ∀ B : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B s = -(fderiv ℝ (Φ' s) (p' s) + Λ' s (p' s))) →
      ∃ R : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X), ∀ f v : ℝ →ᵇ X, IsWeakPath i A' B f v ↔ v = R f) :
    ∃ T₀ ρ : ℝ, 0 < ρ ∧ ∀ T, T₀ ≤ T → ∀ x : ℝ → X, Continuous x → (∀ t, ‖x t‖ ≤ ρ) →
      ∀ u : ℝ →ᵇ X, IsWeakPath i (gluedField A A' T)
        (fun t => -(fderiv ℝ (gluedField Φ Φ' T t) (preglue b p p' T t + x t) +
          gluedField Λ Λ' T t (preglue b p p' T t + x t))) 0 u → u = 0 := by
  obtain ⟨μ, C, d, d', hμ, hp, hp'⟩ := hpieces
  obtain ⟨Bp, hBp⟩ := exists_linearisedTerm hΦD hΛc hΦb hΦr hp.continuous hp.norm_le
  obtain ⟨Bp', hBp'⟩ := exists_linearisedTerm hΦD' hΛc' hΦb' hΦr'
    (p := p') (by simpa [Function.comp_def] using hp'.continuous.comp continuous_neg)
    (fun s => by simpa using hp'.norm_le (-s))
  obtain ⟨R₀, hR₀⟩ := hR₀ Bp hBp
  obtain ⟨R₁, hR₁⟩ := hR₁ Bp' hBp'
  obtain ⟨c, L, ε, -, hL, hε, hborder⟩ := exists_centredBorder hA hA' hR₀ hR₁
  obtain ⟨LP, hLP, hP⟩ := exists_norm_preglue_sub_le hp hp'
  obtain ⟨k₁, hk₁, hk₁'⟩ := hΦb (C + 1)
  obtain ⟨k₂, hk₂, hk₂'⟩ := hΦb' (C + 1)
  set ρ := min 1 (ε / (4 * (k₁ + k₂) + 4)) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hlim := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.2 hμ))).const_mul (2 * C * Real.exp (μ * (L + 1))))
  rw [mul_zero] at hlim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (L + 2)).and
    (hlim.eventually_le_const (by positivity : 0 < ε / (4 * (k₁ + k₂) + 4))))
  refine ⟨max T₀ 2, ρ, hρ0, fun T hT x hxc hx u hu => ?_⟩
  obtain ⟨hTL, hnear⟩ := hT₀ T ((le_max_left _ _).trans hT)
  have hD : ∀ s, 1 ≤ s → fderiv ℝ (Φ s) = fderiv ℝ (Φ 1) := fun s hs => by rw [hΦr.1 s hs]
  have hD' : ∀ s, s ≤ -1 → fderiv ℝ (Φ' s) = fderiv ℝ (Φ 1) := fun s hs => by
    rw [hΦr'.2 s (by linarith), hmid.1]
  have hE : ∀ s, s ≤ -1 → Λ' s = Λ 1 := fun s hs => by rw [hΛr' s (by linarith), hmid.2]
  have hDG : ∀ t, fderiv ℝ (gluedField Φ Φ' T t) =
      gluedField (fun s => fderiv ℝ (Φ s)) (fun s => fderiv ℝ (Φ' s)) T t := fun t => by
    unfold gluedField
    split <;> rfl
  have hPn : ∀ t, ‖preglue b p p' T t + x t‖ ≤ C + 1 := fun t =>
    (norm_add_le _ _).trans (add_le_add (norm_preglue_le hp hp' T t)
      ((hx t).trans (min_le_left _ _)))
  -- The term near the spliced path is near the terms of the pieces.
  have hside : ∀ t, (t ≤ L →
      ‖-(fderiv ℝ (gluedField Φ Φ' T t) (preglue b p p' T t + x t) +
        gluedField Λ Λ' T t (preglue b p p' T t + x t)) - Bp (t + T)‖ ≤ ε) ∧ (-L ≤ t →
      ‖-(fderiv ℝ (gluedField Φ Φ' T t) (preglue b p p' T t + x t) +
        gluedField Λ Λ' T t (preglue b p p' T t + x t)) - Bp' (t - T)‖ ≤ ε) := fun t => by
    obtain ⟨h1, h2⟩ := norm_preglue_add_sub_le hp hp' hμ.le (L := L) (T := T) (s := t + T)
      (by linarith) hTL (x t)
    rw [add_sub_cancel_right] at h1 h2
    rw [show t + T - 2 * T = t - T by ring] at h2
    have hfar : ∀ {k : ℝ} {y : X}, 0 ≤ k → k ≤ k₁ + k₂ → ‖preglue b p p' T t + x t - y‖ ≤
        2 * C * Real.exp (-μ * (T - L - 1)) + ‖x t‖ →
        2 * k * ‖preglue b p p' T t + x t - y‖ ≤ ε := fun {k y} hk hk' hy => by
      have he : 2 * C * Real.exp (-μ * (T - L - 1)) =
          2 * C * Real.exp (μ * (L + 1)) * Real.exp (-μ * T) := by
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
        ring_nf
      have h : ‖preglue b p p' T t + x t - y‖ ≤ 2 * (ε / (4 * (k₁ + k₂) + 4)) := by
        linarith [(hx t).trans (min_le_right _ _), he ▸ hy,
          show 2 * C * Real.exp (μ * (L + 1)) * Real.exp (-μ * T) ≤ _ from hnear]
      have h' : ε / (4 * (k₁ + k₂) + 4) * (4 * (k₁ + k₂) + 4) = ε :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 * k),
        div_pos hε (by positivity : (0 : ℝ) < 4 * (k₁ + k₂) + 4)]
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rw [hDG, gluedField_eq_left hD hD' (by linarith), gluedField_eq_left hΛr hE (by linarith),
        hBp, neg_sub_neg, norm_sub_rev]
      exact (norm_linearTerm_sub_le (fun s x y hx hy => (hk₁' s x y hx hy).2) _ (hPn t)
        ((hp.norm_le _).trans (le_add_of_nonneg_right zero_le_one))).trans
          (hfar hk₁ (le_add_of_nonneg_right hk₂) (h1 (by linarith)))
    · rw [hDG, gluedField_eq_right hD hD' (by linarith),
        gluedField_eq_right hΛr hE (by linarith), hBp', neg_sub_neg, norm_sub_rev]
      exact (norm_linearTerm_sub_le (fun s x y hx hy => (hk₂' s x y hx hy).2) _ (hPn t)
        (le_trans (by simpa using hp'.norm_le (-(t - T)))
          (le_add_of_nonneg_right zero_le_one))).trans
          (hfar hk₂ (le_add_of_nonneg_left hk₁) (h2 (by linarith)))
  have hc₁ : Continuous (Function.uncurry (gluedField (fun s y => Λ s y) (fun s y => Λ' s y) T)) :=
    continuous_uncurry_gluedField (F := fun s y => Λ s y) (F' := fun s y => Λ' s y)
      (F₀ := fun y => Λ 1 y) (fun s hs => by rw [hΛr s hs])
      (fun s hs => by rw [hE s hs]) ((hΛc.comp continuous_fst).clm_apply continuous_snd)
      ((hΛc'.comp continuous_fst).clm_apply continuous_snd) (by linarith)
  have hc₂ : Continuous (Function.uncurry fun t => fderiv ℝ (gluedField Φ Φ' T t)) := by
    simp only [hDG]
    exact continuous_uncurry_gluedField hD hD' hΦD hΦD' (by linarith)
  have hPc : Continuous fun t => preglue b p p' T t + x t :=
    Continuous.add ((LipschitzWith.of_dist_le_mul (K := LP.toNNReal) fun t t' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal LP hLP, Real.norm_eq_abs]
      simpa using hP T T t t').continuous) hxc
  let B : ℝ →ᵇ (X →L[ℝ] X) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => -(fderiv ℝ (gluedField Φ Φ' T t) (preglue b p p' T t + x t) +
      gluedField Λ Λ' T t (preglue b p p' T t + x t)))
    ((hc₂.comp (continuous_id.prodMk hPc)).add ((hc₁.comp (continuous_id.prodMk hPc)).congr
      fun t => by
        simp only [Function.comp_apply, Function.uncurry, id, gluedField]
        split <;> rfl)).neg
    (‖Bp‖ + ‖Bp'‖ + ε) fun t => by
      rcases le_total t 0 with ht | ht
      · refine (norm_le_norm_add_norm_sub' _ (Bp (t + T))).trans ?_
        linarith [Bp.norm_coe_le_norm (t + T), (hside t).1 (by linarith), norm_nonneg Bp']
      · refine (norm_le_norm_add_norm_sub' _ (Bp' (t - T))).trans ?_
        linarith [Bp'.norm_coe_le_norm (t - T), (hside t).2 (by linarith), norm_nonneg Bp]
  have h := (hborder T (by linarith) B (fun t ht => (hside t).1 ht)
    fun t ht => (hside t).2 ht).1 0 u hu
  rw [norm_zero, mul_zero] at h
  exact norm_le_zero_iff.1 h

end FarTopology.InstantonClosed

end
