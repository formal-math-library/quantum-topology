/-
Small zeros of the equation glued at the first vertex are near the spliced section.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomCoefficients
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.GluedNear

/-!
# Small zeros at the first vertex

The equation of the family glued at the first vertex, read in the frame of the triangle, is a
translate of glued coefficients of the disc and the triangle.  So its zeros with values near the
spliced section read in that frame are near it in the space of sections.

## Main results

* `FarFloer.Signs.op_eq_shiftValue_puncturedMap`: the translated equation.
* `FarFloer.Signs.IsJoinedBottom.exists_frame_coefficients`: the coefficients in the frame.
* `FarFloer.Signs.IsJoinedBottom.exists_norm_sub_frame_le_of_zero`: small zeros are near.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An equation on translated punctures is translated to the quasilinear map of the translated
coefficients. -/
theorem op_eq_shiftValue_puncturedMap {C C' : Finset ℝ} {τ : ℝ} {hC : IsSpaced C}
    {hC' : IsSpaced C'} (h : C' = C.image (· + τ)) (hp : 2 < p) (hp' : p ≠ ⊤) {P' : Type}
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {U : Set P'} {ρ R : ℝ}
    {a : TR.LeadCoeff d P'} {b : TR.ZeroCoeff d P'} (hab : IsPuncturedCoeff C U ρ R a b) {c : P'}
    (hc : c ∈ U) {Jt : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    (hJt : IsStoredJets Jt) {K : Coefficients (puncturedMeasure C') p (Fin d → ℂ)}
    (hKa : ∀ q e, K.a q e = a (moveTime τ q) (c, e))
    (hKb : ∀ q e, K.b q e = scaledZero C b (moveTime τ q) (c, e))
    {η : PuncturedSections d hC' p} (hin : K.InBall Jt η) {r : ℝ} (hr : r < ρ)
    (hη : ∀ x, ‖rep (shiftSections (hC' := hC)
      (isShiftCut_translate (image_translate_symm h)) η) x‖ ≤ r) :
    K.op Jt η = shiftValue (isShiftCut_translate h) (puncturedMap a b (c,
      shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) η)) := by
  have hjets := coeFn_shiftJets_translate (image_translate_symm h)
    (η : Lp (TR.Jet d) p (puncturedMeasure C'))
  rw [← coe_shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) η] at hjets
  set ξ := shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) η
  have hmap := puncturedMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, r, hr, hη⟩
  refine Lp.ext ((K.coeFn_op Jt hin).trans ?_)
  filter_upwards [ae_moveTime hmap C' τ, ae_moveTime hjets C' τ,
    coeFn_shiftValue_translate h (puncturedMap a b (c, ξ)), hJt η] with q e₁ e₂ e₃ hj
  rw [e₃, e₁]
  simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, hKa, hKb, e₂,
    moveTime_neg_moveTime, hj.1, hj.2.1, hj.2.2]

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X} {x x' y v : X} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ r : ℝ}

/-- **The coefficients in the frame.**  For late necks there are glued coefficients, with one
bound and as near the moved ones of the pieces as wished, whose quasilinear map is the translated
equation of the family glued at the first vertex. -/
theorem IsJoinedBottom.exists_frame_coefficients
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hJ : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C false = ∅) (hC₂ : C true = {0})
    (hr : r < ρ) (hrad : ∀ k, (P k).coeff.radius = r)
    (ha₁ : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (hb₁ : ∀ q w, (P false).coeff.b q w =
      scaledZero (C false) (TR.chartZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (ha₂ : ∀ q w, (P true).coeff.a q w =
      triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb₂ : ∀ q w, (P true).coeff.b q w =
      scaledZero (C true) (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (R₀ : ℝ) :
    ∃ B, ∀ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        ∀ Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
          (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets Jt →
          ∀ η, c.InBall Jt η → c.op Jt η = shiftValue
            (isShiftCut_translate (gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁))
            (puncturedMap (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (0, frameSections (j := true) hC hC₁ hN η)) := by
  obtain ⟨T₀, hKab, -⟩ := hS.late
  have hKab' : ∀ q ∈ FloerAnalysis.triangleStrip, q.2 < -T₀ →
      K (trianglePoint q) = Jab q.1 := fun q hq h => by
    simpa only [trianglePoint, ← Orientation.stripPoint_eq_stripMap] using hKab q hq.1 h.le
  obtain ⟨B, hB⟩ := hJ.exists_glued_coefficients (R₀ := R₀) hC₁ hrad hb₁ hC₂ hr hKab' ha₁ ha₂ hb₂
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  refine ⟨B, fun δ' hδ' => ?_⟩
  filter_upwards [hB, eventually_ge_atTop (R + 1)] with T hcT hTR hN
  obtain ⟨c, hc, hca, hcb⟩ := hcT hN
  refine ⟨c, ⟨hc.radius_eq, hc.bound_le, fun k => ?_⟩, fun Jt hst η hin => ?_⟩
  · refine (hc.near k).mono fun x hx hside w hw => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx hside w hw
    refine ⟨h₁.trans hδ'.le, h₂.trans hδ'.le, h₃.trans hδ'.le, h₄.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hδ'.le
      (add_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
  · have himg := gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁
    have hrep : ∀ x, ‖rep η x‖ ≤ r := fun x => by
      refine norm_rep_le_of_ae_norm_le η hr0.le ?_ x
      filter_upwards [hin, hst η] with y hy hj
      rw [← hj.1, ← ((hc.radius_eq false).trans (hrad false))]
      exact mem_closedBall_zero_iff.1 hy
    obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ (hJ.isTriangleChart_glue (T := T) hTR)
    rw [← hC₂] at hab
    refine op_eq_shiftValue_puncturedMap (hC := hC true) (c := 0) himg hp hp' hab
      (mem_univ _) hst (fun q w => hca q w) (fun q w => ?_) hin hr (fun x => ?_)
    · rw [hcb, scaledZero, ← show scale (gluePunctures C T) q =
        scale (C true) (moveTime (glueShift T true) q) from
        congrArg (fun s => s⁻¹) (unscale_translate himg q)]
      rfl
    · exact le_of_eq_of_le (congrArg norm (rep_frameSections hC₁ hN η x)) (hrep _)

/-- **Small zeros are near.**  A zero of the equation in the family glued at the first vertex
whose values are near those of the spliced section read in the frame of the triangle is near it in
the space of sections. -/
theorem IsJoinedBottom.exists_norm_sub_frame_le_of_zero [∀ k, CompleteSpace (G k)]
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hJ : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hR₀ : R < R₀) (hC₁ : C false = ∅) (hC₂ : C true = {0})
    (hr : r < ρ) (hrad : ∀ k, (P k).coeff.radius = r) (hreg : ∀ k, (P k).IsNondegenerate)
    (ha₁ : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (hb₁ : ∀ q w, (P false).coeff.b q w =
      scaledZero (C false) (TR.chartZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (ha₂ : ∀ q w, (P true).coeff.a q w =
      triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb₂ : ∀ q w, (P true).coeff.b q w =
      scaledZero (C true) (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hfun : ∀ k, ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L * m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (ξ : PuncturedSections d (hC true) p),
      puncturedMap (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ) = 0 →
      (∀ q, ‖rep ξ q - rep (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) q‖ ≤ m) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δ := by
  obtain ⟨B, hB⟩ := hJ.exists_frame_coefficients hS hp hp' hC₁ hC₂ hr hrad ha₁ hb₁ ha₂ hb₂ R₀
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) (j := true) hC₁
  obtain ⟨m, hm, hev⟩ := exists_norm_glued_op_zero_le (B := B) hp hp' hrad
    (hJ.isJoinedPieces hR₀ hrad hb₁ hp hp') hreg
    (Z := fun T hN η => puncturedMap
      (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (0, frameSections (j := true) hC hC₁ hN η) = 0)
    (fun δ' hδ' => (hB δ' hδ').mono fun T h hN => (h hN).imp fun c hc =>
      ⟨hc.1, fun Jt hst η hin h0 =>
        (hc.2 Jt hst η hin).trans ((congrArg _ h0).trans (map_zero _))⟩) hfun
    (div_pos hδ (show 0 < Kf + 1 by linarith))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  refine ⟨m, hm, T₁, fun T hT hN ξ h0 hm' => ?_⟩
  obtain ⟨η, rfl⟩ := (bijective_frameSections hC₁ hN).2 ξ
  have hsub : ∀ q, ‖rep (η - gluedSection P hN) q‖ ≤ m := fun q => by
    have h := hm' (q + (0, -glueShift T true))
    simp only [rep_frameSections] at h
    rw [show q + (0, -glueShift T true) + (0, glueShift T true) = q by ext <;> simp] at h
    rwa [map_sub, Pi.sub_apply]
  rw [← map_sub]
  refine ((hfr T hN _).1.trans (mul_le_mul_of_nonneg_left
    (hT₁ T hT.le hN _ (by rwa [add_sub_cancel]) hsub) hKf)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

end FarFloer.Signs

end
