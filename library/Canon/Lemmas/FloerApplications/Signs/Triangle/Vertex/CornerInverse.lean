/-
The completed linearisation near the turned spliced section at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomSlice
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.InverseChange
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedCoeff

/-!
# The inverse at the middle vertex

Coefficients whose turn back is, read on the glued strip of the neck `T - log 2 / (2 π)`, near a
disc and a triangle turned twice have, near the turned spliced section, a linearisation that a
form not vanishing on the kernel vector of the disc completes, with a bound of the inverse
independent of the neck: the spliced section is almost a zero, so the inverse of the frame turns,
and the point of the disc is the corner point moved back by twice the neck.

## Main results

* `FarFloer.Signs.norm_op_frame_le`: the equation in the frame at the spliced section.
* `FarFloer.Signs.exists_turned_glued_inverse`: the completed linearisation at nearby sections.
* `FarFloer.Signs.eventually_corner_near`: the corner point of a moved back point.
* `FarFloer.Signs.deriv_eq_fderiv_triangleEquation`: it is the derivative of the equation.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open FarFloer.ContactIndependence (cornerPoint)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The equation in the frame.**  Coefficients translated to the frame keep the spliced section
in their ball, with the equation bounded by the one on the glued strip. -/
theorem norm_op_frame_le {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
    {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) (hC₁ : C false = ∅)
    {r : ℝ} (hrad : ∀ k, (P k).coeff.radius = r) {T : ℝ} (hN : IsLongNeck C T)
    {Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p)} (hst : IsStoredJets Jt)
    {J : Jets (puncturedMeasure (C true)) p (Fin d → ℂ) (PuncturedSections d (hC true) p)}
    (hJ : IsStoredJets J) {c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)}
    (hc : c.radius = r) {c' : Coefficients (puncturedMeasure (C true)) p (Fin d → ℂ)}
    (hc' : c'.radius = r)
    (heq : ∀ q, c'.a q = c.a (q + (0, 2 * T)) ∧ c'.b q = c.b (q + (0, 2 * T))) :
    c.InBall Jt (gluedSection P hN) ∧
      c'.InBall J (frameSections (j := true) hC hC₁ hN (gluedSection P hN)) ∧
      ‖c'.op J (frameSections (j := true) hC hC₁ hN (gluedSection P hN))‖ ≤
        (3 + 0 + 18 * ((C true).card : ℝ)) * (1 + 9 * (C true).card) *
          ‖c.op Jt (gluedSection P hN)‖ := by
  have hr : 0 < r := hc ▸ c.radius_pos
  have himg := gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁
  have hsym := image_translate_symm himg
  set w := gluedSection P hN
  have hval := ae_norm_val_gluedSection_le P hN hrad hst
  have hin : c.InBall Jt w := by
    filter_upwards [hval] with y hy
    rw [mem_closedBall_zero_iff, hc]
    linarith
  have hin' : c'.InBall J (frameSections (j := true) hC hC₁ hN w) := by
    have hrep : ∀ᵐ y ∂puncturedMeasure (gluePunctures C T), ‖rep w y‖ ≤ r / 2 := by
      filter_upwards [hval, hst w, rep_ae_eq w] with y hy h₁ h₂
      rwa [h₁.1, h₂] at hy
    filter_upwards [ae_moveTime hrep (C true) (-glueShift T true),
      hJ (frameSections (j := true) hC hC₁ hN w),
      rep_ae_eq (frameSections (j := true) hC hC₁ hN w)] with y hy h₁ h₂
    rw [mem_closedBall_zero_iff, hc', h₁.1, h₂, rep_frameSections, ← moveTime_frame]
    linarith
  refine ⟨hin, hin', ?_⟩
  have hop := op_translate_eq hsym hst hJ
    (fun y => by rw [moveTime_frame]; exact heq y) hin hin'
  have hb := norm_shiftValue_translate_le (d := d) (p := p) (hN.isSpaced hC) (hC true) hsym
  have hcard : (gluePunctures C T).card = (C true).card :=
    himg ▸ Finset.card_image_of_injective _ (add_left_injective _)
  rw [hcard] at hb
  exact (congrArg norm hop).trans_le (ContinuousLinearMap.le_of_opNorm_le _ hb _)

/-- A positive size below a given one that a constant keeps below `1 / 2`. -/
theorem exists_small_size {δ₁ a : ℝ} (hδ₁ : 0 < δ₁) (ha : 0 ≤ a) :
    ∃ δ > 0, δ ≤ δ₁ ∧ a * δ ≤ 1 / 2 := by
  refine ⟨min δ₁ (1 / (2 * a + 1)), lt_min hδ₁ (by positivity), min_le_left _ _, ?_⟩
  have h : (2 * a + 1) * min δ₁ (1 / (2 * a + 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity))
  linarith [le_min hδ₁.le (show (0 : ℝ) ≤ 1 / (2 * a + 1) by positivity)]

/-- A completion by values that are a function is one by a functional. -/
theorem exists_completion_functional {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (E : W ≃L[ℝ] Y × ℝ) {L : W → Y} {g : W → ℝ}
    (hE : ∀ w, E w = (L w, g w)) :
    ∃ f : W →L[ℝ] ℝ, (∀ w, f w = g w) ∧ ∀ w, E w = (L w, f w) :=
  ⟨(ContinuousLinearMap.snd ℝ Y ℝ).comp (E : W →L[ℝ] Y × ℝ), fun w => congrArg Prod.snd (hE w),
    fun w => (hE w).trans (Prod.ext rfl (congrArg Prod.snd (hE w)).symm)⟩

/-- The arithmetic of the defect. -/
theorem defect_arith {κ K δ ε x : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hx : x ≤ K * (δ + δ))
    (h : κ * K / ε * δ ≤ 1 / 2) : κ * x ≤ ε := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h
  linarith [mul_le_mul_of_nonneg_left hx hκ]

/-- **The inverse in the frame with a small defect.**  The completed linearisation at the spliced
section has one bound of the inverse, and the equation there is as small as wanted. -/
theorem exists_frame_inverse {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
    {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) (hC₁ : C false = ∅)
    (hC₂ : C true = {0}) [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ r : ℝ} (hP : IsJoinedPieces P R₀)
    (hrad : ∀ k, (P k).coeff.radius = r) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ)
    {π₀ : PuncturedSections d (hC false) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π₀ ξ = 0) {x : PuncturedSections d (hC false) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall x = 0) (hπ : π₀ x = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀))
    {J : Jets (puncturedMeasure (C true)) p (Fin d → ℂ) (PuncturedSections d (hC true) p)}
    (hJ : IsStoredJets J) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ cg : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P cg R₀ B δ →
      ∀ c' : Coefficients (puncturedMeasure (C true)) p (Fin d → ℂ), c'.radius = cg.radius →
      (∀ q, c'.a q = cg.a (q + (0, 2 * T)) ∧ c'.b q = cg.b (q + (0, 2 * T)) ∧
        c'.Da q = cg.Da (q + (0, 2 * T)) ∧ c'.Db q = cg.Db (q + (0, 2 * T))) →
      ∀ q : ℝ × ℝ, q + (0, 2 * T) ∈ strip → ‖q + (0, 2 * T) - p₀‖ ≤ δ →
      ∃ (hin : c'.InBall J (frameSections (j := true) hC hC₁ hN (gluedSection P hN)))
        (f : PuncturedSections d (hC true) p →L[ℝ] ℝ)
        (E : PuncturedSections d (hC true) p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (C true)) × ℝ),
        (∀ w, f w = ℓ (rep w q)) ∧ (∀ w, E w = (c'.deriv J hin w, f w)) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure (C true)) × ℝ →L[ℝ]
          PuncturedSections d (hC true) p)‖ ≤ M ∧
        ‖c'.op J (frameSections (j := true) hC hC₁ hN (gluedSection P hN))‖ ≤ ε := by
  have hR := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  obtain ⟨M₁, δ₁, hδ₁, hbot⟩ :=
    exists_bottom_inverse P hC₁ hC₂ hp hp' hR hP hreg B hfun hx hπ hp₀ hpos
  obtain ⟨Kd, hKd, hdef⟩ := exists_norm_op_gluedSection_le P hp' hP (B := B)
  refine ⟨|M₁|, abs_nonneg _, fun ε hε => ?_⟩
  have hκ : 0 ≤ (3 + 0 + 18 * ((C true).card : ℝ)) * (1 + 9 * (C true).card) :=
    mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (C true).card])
      (by linarith [Nat.cast_nonneg (α := ℝ) (C true).card])
  obtain ⟨δ, hδ, hδ₁', hsmall⟩ := exists_small_size hδ₁
    (a := (3 + 0 + 18 * ((C true).card : ℝ)) * (1 + 9 * (C true).card) * Kd / ε)
    (div_nonneg (mul_nonneg hκ hKd) hε.le)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbot, hdef δ hδ] with T hb hd hN cg hcg c' hr' heq q hq hnear
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  have hcgr : cg.radius = r := (hcg.radius_eq false).trans (hrad false)
  obtain ⟨hin, hinU, hopU⟩ := norm_op_frame_le P hC₁ hrad hN hst hJ hcgr (c' := c')
    (hr'.trans hcgr) fun q => ⟨(heq q).1, (heq q).2.1⟩
  obtain ⟨E, hE, hn⟩ := hb hN cg (hcg.mono hδ₁') c' hr'
    (fun q => ⟨(heq q).1, (heq q).2.2.1, (heq q).2.2.2⟩) J hJ 0 (by simpa using hδ₁.le)
    (by rw [add_zero]; exact hinU) (q + (0, 2 * T)) hq (hnear.trans hδ₁')
  simp only [add_zero, add_sub_cancel_right] at hE
  obtain ⟨f, hf, hEf⟩ := exists_completion_functional E hE
  have hD := hd hN Jt hst cg δ hδ.le hcg hin
  refine ⟨hinU, f, E, hf, hEf, hn.trans (le_abs_self _), hopU.trans ?_⟩
  exact defect_arith hκ hε hD hsmall

variable {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p (G k))

/-- The completed linearisation in the frame, turned: at the turned spliced section, at a point
whose moved coordinate is near the point of the disc. -/
theorem exists_inverse_turnedFrame [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ r : ℝ} (hP : IsJoinedPieces P R₀)
    (hrad : ∀ k, (P k).coeff.radius = r) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ)
    {π₀ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π₀ ξ = 0)
    {x : PuncturedSections d (isSpaced_vertexPunctures (!false)) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall x = 0) (hπ : π₀ x = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀))
    {J : Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
      (PuncturedSections d isSpaced_singleton p)} (hJ : IsStoredJets J) :
    ∃ M : ℝ, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck (fun k => vertexPunctures (!k)) T,
      ∀ cg : Coefficients (puncturedMeasure (gluePunctures (fun k => vertexPunctures (!k)) T)) p
        (Fin d → ℂ), IsGluedCoefficients P cg R₀ B δ →
      ∀ c₂ c : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
      c₂.bound ≤ B → IsTurnedCoeff c₂ c → c₂.radius = cg.radius →
      (∀ q, c₂.a q = cg.a (q + (0, 2 * T)) ∧ c₂.b q = cg.b (q + (0, 2 * T)) ∧
        c₂.Da q = cg.Da (q + (0, 2 * T)) ∧ c₂.Db q = cg.Db (q + (0, 2 * T))) →
      ∀ x₁ ∈ FloerAnalysis.triangleStrip, ‖cornerCoord x₁ + (0, 2 * T) - p₀‖ ≤ δ →
      ∃ (hin : c.InBall J (turnedFrame hN (gluedSection P hN)))
        (f : PuncturedSections d isSpaced_singleton p →L[ℝ] ℝ)
        (E : PuncturedSections d isSpaced_singleton p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ),
        (∀ w, f w = ℓ (rep w x₁)) ∧ (∀ w, E w = (c.deriv J hin w, f w)) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          PuncturedSections d isSpaced_singleton p)‖ ≤ M := by
  have hJ' : ∀ ξ : PuncturedSections d isSpaced_singleton p,
      ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), J.val ξ y = rep ξ y ∧
        J.ds ξ y = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) y).2.1 ∧
        J.dt ξ y = ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (puncturedMeasure ({0} : Finset ℝ))) y).2.2 := fun ξ => by
    filter_upwards [hJ ξ, rep_ae_eq ξ] with y h₁ h₂
    exact ⟨h₁.1.trans h₂, h₁.2⟩
  obtain ⟨M₁, hM₁, hfr⟩ := exists_frame_inverse P (show vertexPunctures (!false) = ∅ from rfl)
    (show vertexPunctures (!true) = {0} from rfl) hp hp' hP hrad hreg B hfun hx hπ hp₀ hpos
    (J := J) hJ
  obtain ⟨Ct, hCt, hturn⟩ := exists_turned_inverse (J := J) hp hp' B J.supConst
  obtain ⟨δ, hδ, hev⟩ := hfr (1 / (Ct * M₁ + 1)) (by positivity)
  refine ⟨Ct * M₁, δ, hδ, ?_⟩
  filter_upwards [hev] with T hT hN cg hcg c₂ c hB₂ hturned hr₂ heq x₁ hx₁ hnear
  obtain ⟨hin, f, E, hf, hE, hn, hop⟩ := hT hN cg hcg c₂ hr₂ heq (cornerCoord x₁)
    ⟨by simpa using cornerCoord_fst_mem hx₁, mem_univ _⟩ hnear
  obtain ⟨E₂, hE₂, hn₂⟩ := hturn c₂ c hB₂ hturned hJ' le_rfl _ hin f E hE M₁ hn
    ((mul_le_mul_of_nonneg_left hop (by positivity)).trans (by
      rw [mul_one_div, div_le_one (by positivity)]; linarith))
  have hval : ∀ w : PuncturedSections d isSpaced_singleton p,
      rep ((turnSections (d := d) (p := p)).symm w) (cornerCoord x₁) = rep w x₁ := fun w =>
    rep_turnedBack (d := d) (p := p) w hx₁
  exact ⟨hturned.inBall hJ' hin,
    f.comp ((turnSections (d := d) (p := p)).symm : PuncturedSections d isSpaced_singleton p →L[ℝ]
      PuncturedSections d isSpaced_singleton p), E₂,
    fun w => (hf _).trans (congrArg ℓ (hval w)), hE₂, hn₂⟩

/-- Turned spliced sections have a bound for all necks. -/
theorem exists_norm_turnedFrame_gluedSection_le :
    ∃ A ≥ (0 : ℝ), ∀ T ≥ (1 : ℝ), ∀ hN : IsLongNeck (fun k => vertexPunctures (!k)) T,
      ‖turnedFrame hN (gluedSection P hN)‖ ≤ A := by
  obtain ⟨Af, hAf, hfr⟩ := exists_norm_turnedFrame_le (d := d) (p := p)
  obtain ⟨c, hc, hgl⟩ := exists_glue_norm_le p (CR.realSubspace d)
    (C := fun k => vertexPunctures (!k)) (fun k => isSpaced_vertexPunctures (!k))
  refine ⟨Af * (c * (‖(P false).sol‖ + ‖(P true).sol‖)), by positivity, fun T hT hN =>
    (hfr T hN _).trans (mul_le_mul_of_nonneg_left ?_ hAf)⟩
  rw [gluedSection, Fintype.sum_bool, add_comm, mul_add]
  exact norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (hgl T hT hN false).2.2.1 _)
    (ContinuousLinearMap.le_of_opNorm_le _ (hgl T hT hN true).2.2.1 _)

/-- **The inverse near the turned spliced section.**  For long necks, coefficients that are the
turn of ones translated from glued coefficients near the two pieces have at every section near the
turned spliced section a linearisation completed by the form at a point whose coordinate, moved, is
near the point of the disc, with one bound of the inverse. -/
theorem exists_turned_glued_inverse [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₀ r : ℝ} (hP : IsJoinedPieces P R₀)
    (hrad : ∀ k, (P k).coeff.radius = r) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ)
    {π₀ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π₀ ξ = 0)
    {x : PuncturedSections d (isSpaced_vertexPunctures (!false)) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall x = 0) (hπ : π₀ x = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀))
    {J : Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
      (PuncturedSections d isSpaced_singleton p)} (hJ : IsStoredJets J) :
    ∃ M : ℝ, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck (fun k => vertexPunctures (!k)) T,
      ∀ cg : Coefficients (puncturedMeasure (gluePunctures (fun k => vertexPunctures (!k)) T)) p
        (Fin d → ℂ), IsGluedCoefficients P cg R₀ B δ →
      ∀ c₂ c : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ),
      c₂.bound ≤ B → c.bound ≤ B → IsTurnedCoeff c₂ c → c₂.radius = cg.radius →
      (∀ q, c₂.a q = cg.a (q + (0, 2 * T)) ∧ c₂.b q = cg.b (q + (0, 2 * T)) ∧
        c₂.Da q = cg.Da (q + (0, 2 * T)) ∧ c₂.Db q = cg.Db (q + (0, 2 * T))) →
      ∀ x₁ ∈ FloerAnalysis.triangleStrip, ‖cornerCoord x₁ + (0, 2 * T) - p₀‖ ≤ δ →
      ∀ g₀ : PuncturedSections d isSpaced_singleton p,
      ‖g₀ - turnedFrame hN (gluedSection P hN)‖ ≤ δ → ∀ h : c.InBall J g₀,
      ∃ E : PuncturedSections d isSpaced_singleton p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ,
        (∀ w, E w = (c.deriv J h w, ℓ (rep w x₁))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
          PuncturedSections d isSpaced_singleton p)‖ ≤ M := by
  have := completeSpace_puncturedSections (d := d) (hC := isSpaced_singleton) hp hp'
  obtain ⟨M₂, δ₂, hδ₂, hU⟩ :=
    exists_inverse_turnedFrame P hp hp' hP hrad hreg B hfun hx hπ hp₀ hpos hJ
  obtain ⟨A, hA, hAle⟩ := exists_norm_turnedFrame_gluedSection_le P
  set S := max J.supConst 1
  have hS : J.supConst ≤ S ∧ ‖J.dt‖ ≤ S ∧ ‖J.val‖ ≤ S :=
    ⟨le_max_left _ _, hJ.norm_le.2.2.trans (le_max_right _ _),
      hJ.norm_le.1.trans (le_max_right _ _)⟩
  have hS₀ : 0 ≤ S := zero_le_one.trans (le_max_right _ _)
  obtain ⟨δ, hδ, hδ₂', hsmall⟩ := exists_small_size hδ₂
    (a := |M₂| * (|B| * S * S * (3 + A))) (by positivity)
  refine ⟨2 * |M₂|, δ, hδ, ?_⟩
  filter_upwards [hU, eventually_ge_atTop (1 : ℝ)] with T hT h1 hN cg hcg c₂ c hB₂ hBc hturned hr₂
    heq x₁ hx₁ hnear g₀ hg h
  obtain ⟨hin, f, E₂, hf, hE₂, hn₂⟩ :=
    hT hN cg (hcg.mono hδ₂') c₂ c hB₂ hturned hr₂ heq x₁ hx₁ (hnear.trans hδ₂')
  have hAU : ‖J.dt (turnedFrame hN (gluedSection P hN))‖ ≤ A :=
    ((J.dt.le_of_opNorm_le hJ.norm_le.2.2 _).trans_eq (one_mul _)).trans (hAle T h1 hN)
  obtain ⟨E, hE, hn⟩ := exists_equiv_deriv_of_close (c := c) (c' := c) (δ := 0) (ε := δ) hin h h
    (hBc.trans (le_abs_self B)) hS hAU le_rfl
    (Eventually.of_forall fun _ z _ => ⟨by simp,
      by rw [sub_self]; exact le_of_eq ContinuousLinearMap.opNorm_zero, by simp⟩)
    hg E₂ hE₂ (hn₂.trans (le_abs_self M₂))
    (by linarith)
  exact ⟨E, fun w => (hE w).trans (Prod.ext rfl (hf w)), hn⟩

/-- The moved coordinate of the corner point of a moved back point tends to the point. -/
theorem eventually_corner_near {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, cornerPoint (p₀.1, p₀.2 - 2 * T) ∈ FloerAnalysis.triangleStrip ∧
      ‖cornerCoord (cornerPoint (p₀.1, p₀.2 - 2 * T)) +
        (0, 2 * (T - Real.log 2 / (2 * π))) - p₀‖ ≤ δ := by
  obtain ⟨e, L₁, he, hcoord⟩ := exists_cornerCoord_corner
  obtain ⟨L₂, hL₂⟩ := exists_forall_norm_le_of_endLimit he hδ
  filter_upwards [eventually_ge_atTop (max L₁ L₂ / 2 + p₀.2 / 2)] with T hT
  have hy : ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) ∈ strip := ⟨hp₀.1, mem_univ _⟩
  obtain ⟨hmem, heq⟩ := hcoord _ hy (by simp only; linarith [le_max_left L₁ L₂])
  refine ⟨hmem, le_of_eq_of_le (congrArg norm ?_)
    (hL₂ _ hy (by simp; linarith [le_max_right L₁ L₂]))⟩
  rw [heq]
  ext <;> simp
  field_simp
  ring

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- With a margin in the values, the linearisation of the coefficients of the equation is its
derivative. -/
theorem deriv_eq_fderiv_triangleEquation
    {J : Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
      (PuncturedSections d isSpaced_zero p)} (hJ : IsStoredJets J)
    {c : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)}
    (ha : ∀ q w, c.a q w = triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb : ∀ q w, c.b q w = scaledZero {(0 : ℝ)}
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    {g : PuncturedSections d isSpaced_zero p} (hg : c.InBall J g) {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ q, ‖rep g q‖ + m ≤ c.radius) :
    c.deriv J hg = fderiv ℝ (triangleEquation (p := p) Φ K) g := by
  have hmar : ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), ‖J.val g y‖ + m ≤ c.radius := by
    filter_upwards [hJ g, rep_ae_eq g] with y h₁ h₂
    rw [h₁.1, h₂]
    exact hmargin y
  have hev : triangleEquation (p := p) Φ K =ᶠ[𝓝 g] c.op J :=
    (eventually_inBall_of_margin J c hm hmar).mono fun z hz =>
      (op_eq_puncturedMap (fun ξ => by
        filter_upwards [hJ ξ, rep_ae_eq ξ] with y h₁ h₂
        exact ⟨h₁.1.trans h₂, h₁.2⟩) ha hb hz).symm
  exact (((hasFDerivAt_op J c hg hm hmar).congr_of_eventuallyEq hev).fderiv).symm

end FarFloer.Signs
