/-
Definitions and first lemmas: the frame of the rectangle on a glued strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# The frame of the rectangle on a glued strip: definitions and first lemmas

## Main definitions

* `FloerAnalysis.Punctured.frameSections`: glued sections in the frame of the piece with punctures.

## Main results

* `FloerAnalysis.Punctured.rep_shiftSections_translate`: the values of a translated section.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Manifold ContDiff Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C C' : Finset ℝ} {τ : ℝ}

/-! ### Translations -/

/-- The constant one is a cutoff of a translation of the punctures. -/
theorem isShiftCut_translate (h : C' = C.image (· + τ)) : IsShiftCut C C' (fun _ => 1) τ := by
  refine ⟨⟨contDiff_const, fun _ => (abs_one (α := ℝ)).le, 0, fun t => by simp⟩,
    fun _ _ _ _ => rfl, fun c _ => ?_⟩
  subst h
  simp [sub_eq_add_neg]

/-- The translation back. -/
theorem image_translate_symm (h : C' = C.image (· + τ)) : C = C'.image (· + -τ) := by
  subst h
  rw [Finset.image_image]
  simp [Function.comp_def]

/-- A translation does not change the scales. -/
theorem unscale_translate (h : C' = C.image (· + τ)) (x : ℝ × ℝ) :
    unscale C' x = unscale C (moveTime τ x) := by
  subst h
  simp only [unscale, puncturedDensity, Finset.sum_image fun a _ b _ he => add_right_cancel he]
  refine congrArg (fun s => √(1 + s)) (Finset.sum_congr rfl fun c _ => ?_)
  rw [← cornerDeriv_moveTime (c + τ) τ, add_sub_cancel_right]

/-- The ratio of the scales of a translation is one. -/
theorem scaleRatio_translate (h : C' = C.image (· + τ)) (x : ℝ × ℝ) :
    scaleRatio C C' τ x = 1 := by
  rw [scaleRatio, ← unscale_translate h]
  exact (scale_spec C' x).2.2

/-- A translation carries the strips without the punctures to each other. -/
theorem moveTime_mem_puncturedStrip_iff (h : C' = C.image (· + τ)) (x : ℝ × ℝ) :
    moveTime τ x ∈ puncturedStrip C ↔ x ∈ puncturedStrip C' := by
  subst h
  have hs : moveTime τ x ∈ strip ↔ x ∈ strip := by simp [strip, moveTime]
  refine and_congr hs ⟨fun hx c hc => ?_, fun hx c hc => ?_⟩
  · obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hc
    rw [← cornerSize_moveTime (c + τ) τ, add_sub_cancel_right]
    exact hx c hc'
  · rw [← add_sub_cancel_right c τ, cornerSize_moveTime]
    exact hx _ (Finset.mem_image_of_mem _ hc)

section Moved

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A translated value of the equation is the value at the translated point. -/
theorem coeFn_shiftValue_translate (h : C' = C.image (· + τ)) (f : Lp V p (puncturedMeasure C)) :
    shiftValue (isShiftCut_translate h) f =ᵐ[puncturedMeasure C']
      fun x => f (moveTime τ x) :=
  (coeFn_shiftValue_smul (isShiftCut_translate h) f).mono fun x hx => by
    simp only [hx, scaleRatio_translate h, one_smul]

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- So are translated jets. -/
theorem coeFn_shiftJets_translate (h : C' = C.image (· + τ))
    (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    shiftJets (isShiftCut_translate h) ξ =ᵐ[puncturedMeasure C']
      fun x => ξ (moveTime τ x) :=
  (coeFn_shiftJets (isShiftCut_translate h) ξ).mono fun x hx => by
    have e : (scale C' x : ℂ) * unscale C (moveTime τ x) = 1 := by
      exact_mod_cast scaleRatio_translate h x
    simp only [hx, shiftField, e]
    simp [jetPull_one]

end Moved

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C} {hC' : IsSpaced C'}

/-- The representative of a translated section. -/
theorem rep_shiftSections_translate (h : C' = C.image (· + τ)) (ξ : PuncturedSections d hC p)
    (x : ℝ × ℝ) :
    rep (shiftSections (hC' := hC') (isShiftCut_translate h) ξ) x = rep ξ (moveTime τ x) := by
  by_cases hx : x ∈ puncturedStrip C'
  · refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) ((continuousOn_rep ξ).comp
      (by unfold moveTime; fun_prop)
      fun y hy => (moveTime_mem_puncturedStrip_iff h y).2 hy) hx
    filter_upwards [rep_shiftSections_ae (hC' := hC') (isShiftCut_translate h) ξ] with y hy
    simp only [hy, one_smul, Function.comp_apply]
  · rw [rep_of_notMem _ hx, rep_of_notMem _ fun h' => hx ((moveTime_mem_puncturedStrip_iff h x).1 h')]

/-- Translating back gives back the section. -/
theorem shiftSections_translate_translate (h : C' = C.image (· + τ)) (h' : C = C'.image (· + -τ))
    (ξ : PuncturedSections d hC p) :
    shiftSections (hC' := hC) (isShiftCut_translate h')
      (shiftSections (hC' := hC') (isShiftCut_translate h) ξ) = ξ := by
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_shiftSections, coe_shiftSections]
  filter_upwards [coeFn_shiftJets_translate h' (shiftJets (isShiftCut_translate h)
      (ξ : Lp (TR.Jet d) p (puncturedMeasure C))),
    ae_moveTime (coeFn_shiftJets_translate h (ξ : Lp (TR.Jet d) p (puncturedMeasure C))) C (-τ)]
    with x h₁ h₂
  rw [h₁, h₂, moveTime_moveTime_neg]

/-- A translation of sections is bounded by the number of the punctures alone. -/
theorem norm_shiftSections_translate_le (h : C' = C.image (· + τ)) (ξ : PuncturedSections d hC p) :
    ‖shiftSections (hC' := hC') (isShiftCut_translate h) ξ‖ ≤
      (3 + 0 + 18 * (C.card : ℝ)) * (1 + 9 * C.card) * ‖ξ‖ :=
  ContinuousLinearMap.le_of_opNorm_le
    (shiftSections (p := p) (hC := hC) (hC' := hC') (R := CR.realSubspace d)
      (isShiftCut_translate h))
    (norm_shiftSections_le (p := p) (R := CR.realSubspace d) (hC := hC) (hC' := hC')
      (isShiftCut_translate h) le_rfl (h ▸ Finset.card_image_le)
      (fun t => by simp : ∀ t : ℝ, |deriv (fun _ : ℝ => (1 : ℝ)) t| ≤ 0)).1 ξ

/-! ### The frame -/

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {j : Bool} {T : ℝ}

/-- When the other piece brings no punctures the glued ones are those of the piece `j`, moved. -/
theorem gluePunctures_eq_image (hC₀ : C (!j) = ∅) :
    gluePunctures C T = (C j).image (· + glueShift T j) := by
  cases j <;> simp_all [gluePunctures, glueShift]

/-- The glued sections in the frame of the piece `j`. -/
def frameSections (hC : ∀ k, IsSpaced (C k)) (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T) :
    PuncturedSections d (hN.isSpaced hC) p →L[ℝ] PuncturedSections d (hC j) p :=
  shiftSections (isShiftCut_translate (image_translate_symm (gluePunctures_eq_image hC₀)))

/-- A point of the glued strip from a point of the frame. -/
theorem moveTime_frame (q : ℝ × ℝ) :
    moveTime (-glueShift T j) q = q + (0, glueShift T j) := by
  simp [moveTime, Prod.ext_iff]

/-- The values in the frame. -/
theorem rep_frameSections (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T)
    (ξ : PuncturedSections d (hN.isSpaced hC) p) (q : ℝ × ℝ) :
    rep (frameSections hC hC₀ hN ξ) q = rep ξ (q + (0, glueShift T j)) := by
  rw [frameSections, rep_shiftSections_translate (image_translate_symm
    (gluePunctures_eq_image hC₀)), moveTime_frame]

/-- Every section of the frame is the reading of exactly one glued section. -/
theorem bijective_frameSections (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T) :
    Function.Bijective (frameSections (d := d) (p := p) hC hC₀ hN) := by
  have h := gluePunctures_eq_image (T := T) hC₀
  refine Function.bijective_iff_has_inverse.2
    ⟨shiftSections (isShiftCut_translate h), fun ξ => ?_,
      fun ξ => shiftSections_translate_translate h (image_translate_symm h) ξ⟩
  have e : gluePunctures C T = (C j).image (· + - -glueShift T j) := by simpa using h
  simpa only [neg_neg, frameSections] using
    shiftSections_translate_translate (hC := hN.isSpaced hC) (hC' := hC j)
      (image_translate_symm h) e ξ

/-- The reading in the frame changes the norms by a factor independent of the neck. -/
theorem exists_norm_frameSections_le (hC₀ : C (!j) = ∅) :
    ∃ K ≥ (0 : ℝ), ∀ (T : ℝ) (hN : IsLongNeck C T) (ξ : PuncturedSections d (hN.isSpaced hC) p),
      ‖frameSections hC hC₀ hN ξ‖ ≤ K * ‖ξ‖ ∧ ‖ξ‖ ≤ K * ‖frameSections hC hC₀ hN ξ‖ := by
  refine ⟨(3 + 0 + 18 * ((C j).card : ℝ)) * (1 + 9 * (C j).card), by positivity,
    fun T hN ξ => ?_⟩
  have h := gluePunctures_eq_image (T := T) hC₀
  have hcard : (gluePunctures C T).card = (C j).card :=
    h ▸ Finset.card_image_of_injective _ (add_left_injective _)
  refine ⟨?_, ?_⟩
  · have h₁ := norm_shiftSections_translate_le (hC := hN.isSpaced hC) (hC' := hC j)
      (image_translate_symm h) ξ
    rw [hcard] at h₁
    exact h₁
  · by_contra hG
    obtain ⟨η, hη⟩ := (bijective_frameSections hC₀ hN).2 (frameSections hC hC₀ hN ξ)
    have e : gluePunctures C T = (C j).image (· + - -glueShift T j) := by simpa using h
    have h₂ := norm_shiftSections_translate_le (hC := hC j) (hC' := hN.isSpaced hC) e
      (frameSections hC hC₀ hN ξ)
    refine hG ?_
    rwa [frameSections, shiftSections_translate_translate (image_translate_symm h) e] at h₂

end FloerAnalysis.Punctured
