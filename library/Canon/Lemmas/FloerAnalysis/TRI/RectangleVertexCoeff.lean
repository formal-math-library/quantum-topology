/-
The glued coefficients of a rectangle and a disc at an infinite end, at the height of the rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CoefficientsClose
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexHeight
import Canon.Lemmas.FloerAnalysis.TRI.StripCoeffAlong
import Canon.Lemmas.FloerAnalysis.GLUB.CoefficientValues
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients

/-!
# The glued coefficients at the height of the rectangle

At the height `h + c₀` of the rectangle the equation in the glued chart family, divided by
`1 + c₀ w`, is on the side of the rectangle that of its piece.  On the side of the disc it is that
of the path of the vertex moved by a parameter that tends to zero as the neck grows, so it tends to
that of the disc.

## Main results

* `FloerAnalysis.IsJoinedRectangleVertex.eventually_glued_coefficients`: the glued coefficients.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

/-- A family on two elements from its values at one and at the other. -/
theorem exists_boolFamily {α : Bool → Type*} (j : Bool) (a : α j) (b : α !j) :
    ∃ f : ∀ k, α k, f j = a ∧ f (!j) = b := by
  cases j
  · exact ⟨fun k => match k with | false => a | true => b, rfl, rfl⟩
  · exact ⟨fun k => match k with | false => b | true => a, rfl, rfl⟩

namespace IsJoinedRectangleVertex

open Punctured
open GLUB (Coefficients)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X} {j : Bool} {h c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)} {ρ R R₀ R₂ r : ℝ}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {Jc₁ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {η₁ M₁ L₁ : ℝ} {σ₁ : ℝ → ℝ} {U₁ : Set ℝ} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- **The glued coefficients.**  At the height of the rectangle the divided coefficients of the
glued chart family tend, within one bound, to those of the pieces as the neck grows. -/
theorem eventually_glued_coefficients
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (hR₀ : max R₂ 0 ≤ R₀)
    (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hrad : ∀ k, (P k).coeff.radius = r) (hr : r < ρ)
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hK : ∀ s ∈ Icc (0 : ℝ) 1, Jc₁ 0 s = K s)
    (ha₁ : ∀ q e, (P j).coeff.a q e =
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ • heightLead h (Φ j) J q (c₀, e))
    (hb₁ : ∀ q e, (P j).coeff.b q e =
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
        scaledZero (C j) (heightZero h (Φ j) J) q (c₀, e))
    (ha₂ : ∀ q e, (P !j).coeff.a q e =
      TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    (hb₂ : ∀ q e, (P !j).coeff.b q e =
      scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e)) :
    ∃ B, ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q e, c.a q e =
          (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
          heightLead h (glueVertex j T Φ) J (moveTime (glueShift T j) q) (c₀, e)) ∧
        ∀ q e, c.b q e = (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
          scaledZero (C j) (heightZero h (glueVertex j T Φ) J) (moveTime (glueShift T j) q)
            (c₀, e) := by
  have hh := H.rectangle.height_pos
  have hR := H.rectangle.time_nonneg
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  have hL := h₁.bound_nonneg
  have hc₀ : |c₀ - c₀| ≤ η₁ := by rw [sub_self, abs_zero]; exact h₁.radius_pos.le
  have h0S : (0 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
  obtain ⟨B, hB, hmk, hdist⟩ := exists_coefficients_along p hpar
    (S := Icc (-(1 / 4) : ℝ) (1 / 4)) isCompact_Icc (convex_Icc _ _) hU₁ hr0 hr
  refine ⟨max (P j).coeff.bound B, fun δ hδ => ?_⟩
  have hsmall : Tendsto (fun T : ℝ => L₁ * Real.exp (-(π * (T / 2)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.atTop_div_const two_pos).const_mul_atTop Real.pi_pos)).const_mul L₁
  filter_upwards [hsmall.eventually_le_const (show (0 : ℝ) < min (1 / 4) (δ / (B + 1)) by
      positivity), eventually_gt_atTop (2 * R + 6 * h), eventually_gt_atTop (2 * M₁),
    eventually_ge_atTop (0 : ℝ)] with T hTs hTR hTM hT0 hN
  -- the parameter along the disc
  set τ : ℝ × ℝ → ℝ := fun q =>
    σ₁ c₀ * Real.exp (-(π * max |q.2 + 2 * GLUA.pieceShift T j| (T / 2))) with hτdef
  have hτle : ∀ q, |τ q| ≤ L₁ * Real.exp (-(π * (T / 2))) := fun q => by
    rw [hτdef, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (h₁.bound c₀ hc₀) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (le_max_right _ _) Real.pi_pos.le))) (Real.exp_pos _).le hL
  have hτS : ∀ q, τ q ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun q =>
    abs_le.1 (((hτle q).trans hTs).trans (min_le_left _ _))
  have hτc : Continuous τ := by fun_prop
  by_contra hG
  obtain ⟨K₁, hK₁r, hK₁B, hK₁a, hK₁b, hK₁Da, hK₁Db⟩ := hmk τ hτc hτS
  obtain ⟨K₀, hK₀r, -, hK₀a, hK₀b, hK₀Da, hK₀Db⟩ := hmk (fun _ => 0) continuous_const
    fun _ => h0S
  obtain ⟨Q₁, hQ₁r, hQ₁B, hQ₁a, hQ₁b, hQ₁c⟩ : ∃ Q : Coefficients (puncturedMeasure (C !j)) p
      (Fin d → ℂ), Q.radius = r ∧ Q.bound = B ∧
      (∀ q e, Q.a q e = TR.chartLead (Φ !j) Jc₁ q (τ q, e)) ∧
      (∀ q e, Q.b q e = scaledZero (C !j) (TR.chartZero (Φ !j) Jc₁) q (τ q, e)) ∧
      AreClose Q (P !j).coeff R₀ r δ := by
    suffices key : ∀ (C' : Finset ℝ), C' = ∅ → ∀ c : Coefficients (puncturedMeasure C') p
        (Fin d → ℂ), c.radius = r →
        (∀ q e, c.a q e =
          TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e)) →
        (∀ q e, c.b q e =
          scaledZero C' (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e)) →
        ∃ Q : Coefficients (puncturedMeasure C') p (Fin d → ℂ), Q.radius = r ∧ Q.bound = B ∧
          (∀ q e, Q.a q e = TR.chartLead (Φ !j) Jc₁ q (τ q, e)) ∧
          (∀ q e, Q.b q e = scaledZero C' (TR.chartZero (Φ !j) Jc₁) q (τ q, e)) ∧
          AreClose Q c R₀ r δ from
      key (C !j) hC₀ (P !j).coeff (hrad !j) ha₂ hb₂
    rintro C' rfl c hcr hca hcb
    refine ⟨K₁, hK₁r, hK₁B, hK₁a, hK₁b, AreClose.of_eq (K' := K₀) ?_ hr0 hK₀r hcr ?_⟩
    · filter_upwards [ae_mem_puncturedStrip ∅] with q hq e he
      obtain ⟨k₁, k₂, k₃, k₄⟩ := hdist q (puncturedStrip_subset hq) _ (hτS q) _ h0S e he
      have hle : B * ‖τ q - 0‖ ≤ δ := by
        rw [sub_zero, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (((hτle q).trans hTs).trans (min_le_right _ _))
          hB).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      rw [hK₁a, hK₁b, hK₁Da, hK₁Db, hK₀a, hK₀b, hK₀Da, hK₀Db]
      simp only [scaledZero, scale_empty, one_smul]
      refine ⟨k₁.trans hle, k₂.trans hle, k₃.trans hle, k₄.trans (mul_le_mul hle
        (add_le_add le_rfl (indicator_le_indicator_of_subset (f := (1 : ℝ × ℝ → ℝ))
          (fun a ha => ?_) (fun _ => zero_le_one) q)) (add_nonneg (norm_nonneg e)
            (indicator_nonneg (fun _ _ => zero_le_one) _)) hδ.le)⟩
      exact ⟨⟨ha.1.1, abs_le.1 ((abs_le.2 ha.1.2).trans hR₀)⟩, by simp⟩
    · filter_upwards [ae_mem_puncturedStrip ∅] with q hq
      have hs := hK q.1 (puncturedStrip_subset hq).1
      exact ⟨fun u => by rw [hca, hK₀a]; simp [TR.chartLead, GLUB.chartA, GLUB.flatPath, hs],
        fun u => by
          rw [hcb, hK₀b]; simp [scaledZero, TR.chartZero, GLUB.chartB, GLUB.flatPath, hs]⟩
  obtain ⟨Q, hQj, hQn⟩ := exists_boolFamily
    (α := fun k => Coefficients (puncturedMeasure (C k)) p (Fin d → ℂ)) j (P j).coeff Q₁
  set C' := gluePunctures C T
  have hg : C' = (C j).image (· + glueShift T j) := gluePunctures_eq_image hC₀
  have hQr : ∀ k, (Q k).radius = (P k).coeff.radius := fun k => by
    rcases Bool.eq_or_eq_not k j with rfl | rfl
    · rw [hQj]
    · rw [hQn, hQ₁r, hrad]
  have hQB : ∀ k, (Q k).bound ≤ max (P j).coeff.bound B := fun k => by
    rcases Bool.eq_or_eq_not k j with rfl | rfl
    · rw [hQj]; exact le_max_left _ _
    · rw [hQn, hQ₁B]; exact le_max_right _ _
  have hside : ∀ k, ∀ᵐ q ∂puncturedMeasure C', q.2 ∈ neckSide T k →
      ∀ e ∈ closedBall (0 : Fin d → ℂ) (P k).coeff.radius,
        (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
            heightLead h (glueVertex j T Φ) J (moveTime (glueShift T j) q) (c₀, e) =
          (Q k).a (moveTime (glueShift T k) q) e ∧
        (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
            scaledZero (C j) (heightZero h (glueVertex j T Φ) J) (moveTime (glueShift T j) q)
              (c₀, e) =
          scaleRatio (C k) C' (glueShift T k) q • (Q k).b (moveTime (glueShift T k) q) e := by
    intro k
    filter_upwards [ae_mem_puncturedStrip C'] with q hq hmem e he
    set a := moveTime (glueShift T j) q with hadef
    have ha : a ∈ puncturedStrip (C j) := (moveTime_mem_puncturedStrip_iff hg q).2 hq
    rw [hrad] at he
    have heρ : e ∈ ball (0 : Fin d → ℂ) ρ := closedBall_subset_ball hr he
    rcases Bool.eq_or_eq_not k j with rfl | rfl
    · have hrect : IsRectangleSide k T R a.2 := by
        cases k <;> simp only [neckSide, IsRectangleSide, hadef, moveTime, glueShift, cond_true,
          cond_false, mem_Ici, mem_Iic] at hmem ⊢ <;> linarith
      have hm : a ∈ rectangleStrip h := by rw [rectangleStrip_eq, ← hCj]; exact ha
      obtain ⟨e₁, e₂⟩ := H.rectangle_coefficients (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
        hm hrect (a := ((0, c₀), e)) heρ
      rw [hQj, ha₁, hb₁, scaleRatio_translate hg, one_smul]
      simp only [scaledZero, heightLead, heightZero, e₁, e₂]
      exact ⟨rfl, rfl⟩
    · have hd : T / 2 ≤ |a.2| ∧ IsDiscSide j (T / 3) a.2 := by
        cases j <;> simp only [neckSide, IsDiscSide, hadef, moveTime, glueShift, cond_true,
          cond_false, Bool.not_false, Bool.not_true, mem_Ici, mem_Iic, sub_zero] at hmem ⊢
        · exact ⟨le_trans hmem (le_abs_self _), by linarith⟩
        · exact ⟨le_trans (by linarith) (neg_le_abs _), by linarith⟩
      have hsideM : IsDiscSide j M₁ a.2 ∧ IsDiscSide j R a.2 := by
        have := hd.2
        have := le_abs_self a.2
        have := neg_le_abs a.2
        cases j <;> simp only [neckSide, IsDiscSide, hadef, moveTime, glueShift, cond_true,
          cond_false, Bool.not_false, Bool.not_true, mem_Ici, mem_Iic, sub_zero] at hmem ⊢ <;>
          constructor <;> linarith
      have hband : 3 * h < |a.2| := by linarith [hd.1]
      have hw : deriv (rectangleBandWeight h) a.2 = 0 := by
        have hev : rectangleBandWeight h =ᶠ[𝓝 a.2] fun _ => (0 : ℝ) :=
          mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hband)
            fun t (ht : 3 * h < |t|) =>
              bandWeight_eq_zero hh ((lt_abs.1 ht).symm.imp (fun e => by linarith) le_of_lt)
        rw [hev.deriv_eq, deriv_const]
      obtain ⟨e₁, e₂⟩ := h₁.glued_coefficients (T := T) H hc₀ (puncturedStrip_subset ha) hband
        hsideM.1 hsideM.2 heρ
      have hm : moveTime (glueShift T !j) q = discMove j T a := by
        cases j <;> simp [hadef, moveTime, glueShift, discMove, GLUA.pieceShift, Prod.ext_iff,
          sub_eq_add_neg]
      have hτ : τ (discMove j T a) = σ₁ c₀ * Real.exp (-(π * |a.2|)) := by
        simp only [hτdef, discMove, Prod.snd_add, neg_add_cancel_right, max_eq_left hd.1]
      have hscale : scaleRatio (C !j) C' (glueShift T !j) q = scale (C j) a := by
        have hu : unscale C' q = unscale (C j) a := unscale_translate hg q
        rw [scaleRatio, hC₀, show unscale (∅ : Finset ℝ) (moveTime (glueShift T !j) q) = 1 by
          simp [unscale, puncturedDensity], mul_one, scale, hu, ← scale]
      rw [hQn, hQ₁a, hQ₁b, hm, hτ, hscale]
      simp only [scaledZero, hC₀, scale_empty, one_smul, hw, mul_zero, add_zero, inv_one, e₁, e₂]
      exact ⟨trivial, trivial⟩
  obtain ⟨c, hca, hcb, hc⟩ := exists_gluedCoefficients_near P hN R₀ δ Q hQr
    (by rw [hrad, hrad]) _ _ hside (fun k => by
      rcases Bool.eq_or_eq_not k j with rfl | rfl
      · rw [hQj]
        exact AreClose.refl (P k).coeff hδ.le
      · rw [hQn, hrad]
        exact hQ₁c)
  exact hG ⟨c, ⟨hc.radius_eq, hc.bound_le.trans (max_le (hQB false) (hQB true)), hc.near⟩,
    fun q e => by rw [hca], fun q e => by rw [hcb]⟩

end IsJoinedRectangleVertex

end FloerAnalysis
