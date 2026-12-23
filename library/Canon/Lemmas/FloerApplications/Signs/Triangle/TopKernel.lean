/-
The sign of a form at the disc on the kernel vector of a glued triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedKernel
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# The kernel vector of a glued triangle at the disc

Let a form be positive on a kernel vector of a disc at a point.  When the disc is glued at the top
vertex of a triangle with a long neck, the form at the moved point is positive on the kernel
vector of the glued linearisation with the same normalisation.

## Main results

* `FarFloer.Signs.exists_form_kernel_pos`: the value on the glued kernel vector.
* `FarFloer.Signs.exists_top_linearisation`: the pairing of the disc completes the linearisation,
  and the form is positive on the kernel vector with pairing one.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))

/-- **A form positive on the kernel vector of the disc is positive on that of the glued
linearisation**, at the point moved to the disc. -/
theorem exists_form_kernel_pos [∀ k, CompleteSpace (G k)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : IsClosed (chartSpace (CR.realSubspace d) p :
      Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))))
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) {R₀ : ℝ} (hP : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) {x : PuncturedSections d (hC true) p}
    (hx : (P true).coeff.deriv (P true).jets (P true).inBall x = 0) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀)) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets J →
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ (h : c.InBall J (gluedSection P hN + η)) w, c.deriv J h w = 0 →
      gluedFunctional P hN false w = 0 → gluedFunctional P hN true w = (P true).functional x →
      0 < ℓ (rep w (p₀ + (0, 2 * T))) := by
  obtain ⟨K, hK, hKb⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hKb' : ∀ {C' : Finset ℝ} {h : IsSpaced C'}, C' = {0} →
      ∀ (ξ : PuncturedSections d h p) q, ‖rep ξ q‖ ≤ K * ‖ξ‖ := by
    rintro C' h rfl
    exact hKb
  set a := ℓ (rep x p₀)
  obtain ⟨δ, hδ, hev⟩ := exists_norm_kernel_sub_ins_le P hp' hR hP hreg B true hx
    (ε := a / (2 * (‖ℓ‖ * K + 1))) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (4 * |p₀.2|),
    eventually_ge_atTop (4 * (P true).window), eventually_ge_atTop (4 * (P false).window)]
    with T hT h4 hTp hTw hTw' hN J hJ c hc η hη h w hw hl₀ hl₁
  have hmem : p₀ + (0, glueShift T true) ∈ puncturedStrip (gluePunctures C T) := by
    rw [puncturedStrip_glue hC₁ hC₂]
    refine ⟨⟨by simpa using hp₀.1, mem_univ _⟩, fun h0 => ?_⟩
    have h2 : p₀.2 + 2 * T = 0 := by simpa [glueShift] using congrArg Prod.snd h0
    linarith [neg_abs_le p₀.2]
  obtain ⟨hins, hoth⟩ := gluedFunctional_ins P hN (k := true) hTw
  have hl : ∀ j, gluedFunctional P hN j w =
      gluedFunctional P hN j (shiftSections (hN.isShiftCut_ins true) x) := by
    intro j
    cases j
    · rw [hl₀, (gluedFunctional_ins P hN (k := false) hTw').2 true (by simp) x]
    · rw [hl₁, hins x]
  have hd := hT hN J hJ c hc η hη h w hw hl
  have hval : rep (shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_ins true) x)
      (p₀ + (0, glueShift T true)) = rep x p₀ :=
    rep_ins_disc_eq hC₂ h4 hTp hN x le_rfl hmem
  have hdiff : ‖rep (w - shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_ins true) x)
      (p₀ + (0, glueShift T true))‖ ≤ K * (a / (2 * (‖ℓ‖ * K + 1))) :=
    (hKb' (by simp [gluePunctures, hC₁, hC₂]) _ _).trans (mul_le_mul_of_nonneg_left hd hK)
  rw [map_sub, Pi.sub_apply, hval] at hdiff
  have hle : |ℓ (rep w (p₀ + (0, glueShift T true))) - a| ≤ a / 2 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    refine (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans ?_)
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  simp only [glueShift, cond_true] at hle
  linarith [(abs_le.1 hle).1]

/-- **The linearisation of a triangle glued at the top with a disc.**  A pairing that vanishes with
the normalisation of the disc completes it to a bijection, and a form that is positive on the
kernel vector of the disc with pairing one is positive on the glued one. -/
theorem exists_top_linearisation [∀ k, CompleteSpace (G k)] [Subsingleton (G false)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hR : IsClosed (chartSpace (CR.realSubspace d) p :
      Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))))
    (hC₁ : C false = {0}) (hC₂ : C true = ∅) {R₀ : ℝ} (hP : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) {π : PuncturedSections d (hC true) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P true).functional ξ = 0 ↔ π ξ = 0) {x : PuncturedSections d (hC true) p}
    (hx : (P true).coeff.deriv (P true).jets (P true).inBall x = 0) (hπ : π x = 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀)) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets J →
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ h : c.InBall J (gluedSection P hN + η),
        (Function.Bijective fun w =>
          (c.deriv J h w, π (shiftSections (hN.isShiftCut_res true) w))) ∧
        ∀ w, c.deriv J h w = 0 → π (shiftSections (hN.isShiftCut_res true) w) = 1 →
          0 < ℓ (rep w (p₀ + (0, 2 * T))) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_form_kernel_pos P hp hp' hR hC₁ hC₂ hP hreg B hx hp₀ hpos
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_bijective_glued_augmented P hp' hR hP hreg B
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop (4 * (P true).window)]
    with T hT₁ hT₂ hTw hN J hJ c hc η hη h
  have hc' : ∀ {δ}, min δ₁ δ₂ ≤ δ → IsGluedCoefficients P c R₀ B δ := fun {δ} hle =>
    { radius_eq := hc.radius_eq
      bound_le := hc.bound_le
      near := fun k => (hc.near k).mono fun y hy hk z hz => by
        obtain ⟨a₁, a₂, a₃, a₄⟩ := hy hk z hz
        refine ⟨a₁.trans hle, a₂.trans hle, a₃.trans hle,
          a₄.trans (mul_le_mul_of_nonneg_right hle (add_nonneg (norm_nonneg z) ?_))⟩
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _ }
  obtain ⟨hinj, hsurj⟩ := hT₂ hN J hJ c (hc' (min_le_right _ _)) η (hη.trans (min_le_right _ _)) h
  -- a normalised kernel vector has the normalisation of the kernel vector of the disc
  have hnorm : ∀ w t, π (shiftSections (hN.isShiftCut_res true) w) = t →
      gluedFunctional P hN true w = t • (P true).functional x := fun w t hwt => by
    rw [← map_smul, gluedFunctional, ContinuousLinearMap.comp_apply, ← sub_eq_zero, ← map_sub,
      hfun, map_sub, map_smul, hwt, hπ, smul_eq_mul, mul_one, sub_self]
  refine ⟨⟨fun w w' hww => ?_, fun y => ?_⟩, fun w hw hwπ => hT₁ hN J hJ c
    (hc' (min_le_left _ _)) η (hη.trans (min_le_left _ _)) h w hw (Subsingleton.elim _ _)
    (by rw [hnorm w 1 hwπ, one_smul])⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj hww
    refine hinj (Prod.ext e₁ (funext fun k => ?_))
    cases k
    · exact Subsingleton.elim _ _
    · exact (hnorm w _ e₂).trans (hnorm w' _ rfl).symm
  · obtain ⟨w₀, hw₀⟩ := hsurj (y.1, 0)
    obtain ⟨w₁, hw₁⟩ := hsurj (0, fun k => gluedFunctional P hN k
      (shiftSections (hN.isShiftCut_ins true) x))
    obtain ⟨e₀, -⟩ := Prod.mk.inj hw₀
    obtain ⟨e₁, f₁⟩ := Prod.mk.inj hw₁
    have hne : π (shiftSections (hN.isShiftCut_res true) w₁) ≠ 0 := fun h0 => by
      have hz : gluedFunctional P hN true w₁ = 0 := by rw [hnorm w₁ 0 h0, zero_smul]
      have hw : w₁ = 0 := hinj (Prod.ext (by simpa using e₁) (funext fun k => by
        cases k
        · exact Subsingleton.elim _ _
        · simpa using hz))
      have hf := congrFun f₁ true
      rw [hw, map_zero, eq_comm] at hf
      rw [(gluedFunctional_ins P hN hTw).1 x, hfun, hπ] at hf
      exact one_ne_zero hf
    refine ⟨w₀ + ((y.2 - π (shiftSections (hN.isShiftCut_res true) w₀)) /
      π (shiftSections (hN.isShiftCut_res true) w₁)) • w₁, Prod.ext ?_ ?_⟩
    · simp [e₀, e₁]
    · simp [div_mul_cancel₀ _ hne]

end FarFloer.Signs
