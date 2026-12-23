/-
Gauges on the triangle turned at two of the corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Phases
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Potential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign

/-!
# Turned gauges

A gauge turned at the two ends, or at the middle corner and the right end, is a gauge for the
framed tori with the angle of the first, or of the middle, pair shifted by as many turns.  Its
potential is the turned potential and borders read in it are the turned borders.

## Main definitions

* `FarFloer.Signs.FramedTriple.turnFirst`, `FarFloer.Signs.FramedTriple.turnMiddle`: the shifted
  framed tori.

## Main results

* `FarFloer.Signs.IsTriangleGauge.turn_sides`, `FarFloer.Signs.IsTriangleGauge.turn_middle`: turned
  gauges.
* `FarFloer.Signs.IsTriangleGauge.gaugePotential_mul_phase`: the potential of a turned gauge.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- The framed tori with the angle of the first pair shifted by `k` whole turns. -/
def FramedTriple.turnFirst (F : FramedTriple (d := d) Tα Tβ Tγ) (k : ℤ) :
    FramedTriple (d := d) Tα Tβ Tγ where
  ab := shiftAngle F.ab k
  bc := F.bc
  ac := F.ac
  frame_α := F.frame_α
  frame_β := F.frame_β
  frame_γ := F.frame_γ

/-- The framed tori with the angle of the middle pair shifted by `k` whole turns. -/
def FramedTriple.turnMiddle (F : FramedTriple (d := d) Tα Tβ Tγ) (k : ℤ) :
    FramedTriple (d := d) Tα Tβ Tγ where
  ab := F.ab
  bc := shiftAngle F.bc k
  ac := F.ac
  frame_α := F.frame_α
  frame_β := F.frame_β
  frame_γ := F.frame_γ

/-- The limit of a gauge after a turn is that of the shifted angle. -/
theorem mul_endRotation_shift (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : Fin d → ℝ) (k k' : ℤ)
    (s : ℝ) :
    A * FloerAnalysis.TR.endRotation (shiftEnd k a) s *
        FloerAnalysis.TR.endRotation (shiftEnd k' (0 : Fin d → ℝ)) s =
      A * FloerAnalysis.TR.endRotation (shiftEnd (k + k') a) s := by
  rw [mul_assoc, endRotation_mul_endRotation, shiftEnd_add_turn, add_comm k' k]

variable {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

namespace IsTriangleGauge

/-- The limits of a gauge in the charts at the three corners, with all derivatives. -/
theorem endLimit_frameInChart (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] :
    EndLimit (fun p => r.frameInChart x p * G p) (fun s => (F.ab.frameβ x).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (F.ab.angle x) s) (-1) ∧
      EndLimit (fun q => r.frameInChart y (cornerPoint q) * G (cornerPoint q))
        (fun s => (F.bc.frameβ y).restrictScalars ℝ *
          FloerAnalysis.TR.endRotation (F.bc.angle y) s) (-1) ∧
      EndLimit (fun p => r.frameInChart v p * G p) (fun s => (F.ac.frameβ v).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (shiftEnd k (F.ac.angle v)) s) 1 := by
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φc, hφc⟩ := exists_isOver_corner hr hK
  have hl : ∀ (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : Fin d → ℝ),
      ContDiffOn ℝ ∞ (fun s => A * FloerAnalysis.TR.endRotation a s) (Icc 0 1) := fun A a =>
    contDiffOn_const.clm_comp (contDiffOn_rotation a)
  refine ⟨?_, ?_, ?_⟩
  · have hg := hG.isGauge_leftFold (δ := 1 / 4) (by norm_num) (by norm_num)
    refine (hg.endLimit_frameInChart_mul hφl hφl.2.2.2.2.2.1 (hl _ _) hg.left).congr (T₀ := 1)
      fun p _ hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have e : leftFold (1 / 4) p = p :=
      (leftFold_eq (by norm_num) (by norm_num) p).1 (Or.inl (by linarith))
    show r.frameInChart x p * G p =
      (reparam r (leftFold (1 / 4))).frameInChart x p * G (leftFold (1 / 4) p)
    show _ = (chartDeriv x (r.map (leftFold (1 / 4) p))).comp (r.frame (leftFold (1 / 4) p)) *
      G (leftFold (1 / 4) p)
    rw [e]
    rfl
  · have hg := hG.isGauge_cornerFold hr
    refine (hg.endLimit_frameInChart_mul hφc hφc.2.2.2.2.2.1 (hl _ _) hg.left).congr (T₀ := 2)
      fun p _ hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have e : cornerFold p = p := by
      simp [cornerFold, foldTime_of_le one_pos (show p.2 ≤ -(2 * 1) by linarith)]
    show r.frameInChart y (cornerPoint p) * G (cornerPoint p) =
      (reparam (cornerRep r K) cornerFold).frameInChart y p * G (cornerPoint (cornerFold p))
    show _ = (chartDeriv y (r.map (cornerPoint (cornerFold p)))).comp
      (r.frame (cornerPoint (cornerFold p))) * G (cornerPoint (cornerFold p))
    rw [e]
    rfl
  · have hg := hG.isGauge_rightFold hr (δ := 1 / 4) (by norm_num) (by norm_num)
    have h := hg.endLimit_frameInChart_mul hφr hφr.2.2.2.2.2.2 (hl _ _) hg.right
    simp only [shiftEnd_zero] at h
    refine h.congr (T₀ := 1) fun p _ hT => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hT
    have e : rightFold (1 / 4) p = p :=
      (rightFold_eq (by norm_num) (by norm_num) p).1 (Or.inl (by linarith))
    show r.frameInChart v p * G p =
      (reparam r (rightFold (1 / 4))).frameInChart v p * G (rightFold (1 / 4) p)
    show _ = (chartDeriv v (r.map (rightFold (1 / 4) p))).comp (r.frame (rightFold (1 / 4) p)) *
      G (rightFold (1 / 4) p)
    rw [e]
    rfl

/-- A gauge turned by a smooth function that is whole on the edges keeps the conditions on the
triangle and its edges. -/
theorem mul_phase_fields (hG : IsTriangleGauge F r x y v k G) {φ : ℝ × ℝ → ℝ} {l m n : ℤ × ℤ}
    (hφ : IsTurnPhase φ l m n) (k' : ℤ) :
    ContDiffOn ℝ ∞ (fun p => G p * phaseField (d := d) φ k' p) triangleStrip ∧
      (∀ p ∈ triangleStrip, Function.Bijective (G p * phaseField (d := d) φ k' p)) ∧
      (∀ p ∈ triangleStrip, ∀ w, r.frame p ((G p * phaseField (d := d) φ k' p) (Complex.I • w)) =
        Complex.I • r.frame p ((G p * phaseField (d := d) φ k' p) w)) ∧
      ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → G p * phaseField (d := d) φ k' p = G p :=
  ⟨hG.contDiffOn.clm_comp (hφ.contDiffOn_phaseField k'),
    fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1
      ((hG.isUnit hp).mul (phaseField_isUnit φ k' p).1),
    fun p hp w => by
      show r.frame p (G p (phaseField (d := d) φ k' p (Complex.I • w))) = _
      rw [show phaseField φ k' p (Complex.I • w) = Complex.I • phaseField (d := d) φ k' p w from
        FloerAnalysis.TR.endRotation_smul_I _ _ w]
      exact hG.map_smul_I p hp _,
    fun p hp h => by rw [phaseField_eq_one (hφ.edge p hp h), mul_one]⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **A gauge turned at the two ends.** -/
theorem turn_sides (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) (k' : ℤ) :
    IsTriangleGauge (F.turnFirst k') r x y v (k + k')
      (fun p => G p * phaseField (d := d) sidePhase k' p) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    hG.mul_phase_fields isTurnPhase_sidePhase k'
  obtain ⟨hl, hc, hrr⟩ := hG.endLimit_frameInChart hr hK
  obtain ⟨R, hR1, hR⟩ := phases_cornerPoint
  set P := FloerAnalysis.TR.endRotation (shiftEnd k' (0 : Fin d → ℝ))
  have hP : ∀ σ : ℤˣ, EndLimit (fun p : ℝ × ℝ => P p.1) (fun s => P s) σ :=
    EndLimit.of_fst (FloerAnalysis.TR.contDiff_endRotation _).contDiffOn
  refine ⟨h1, h2, h3, fun t w => ?_, fun t ht w => ?_, fun t ht w => ?_, ?_, ?_, ?_⟩
  · show r.frame (1, t) ((G (1, t) * phaseField (d := d) sidePhase k' (1, t)) w) = _
    rw [h4 _ ⟨⟨by simp, mem_univ _⟩, fun h => by
      simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩ (Or.inr rfl)]
    exact hG.edge_one t w
  · show r.frame (0, t) ((G (0, t) * phaseField (d := d) sidePhase k' (0, t)) w) = _
    rw [h4 _ (edge_mem_triangleStrip ht.ne).1 (Or.inl rfl)]
    exact hG.edge_lower t ht w
  · show r.frame (0, t) ((G (0, t) * phaseField (d := d) sidePhase k' (0, t)) w) = _
    rw [h4 _ (edge_mem_triangleStrip ht.ne').1 (Or.inl rfl)]
    exact hG.edge_upper t ht w
  · refine (((hl.mul (hP (-1))).congr_limit fun s _ => ?_).congr (T₀ := 1)
      fun p _ hT => ?_).convergesAtEnd
    · show _ = _ * _ * P s
      have h := mul_endRotation_shift ((F.ab.frameβ x).restrictScalars ℝ) (F.ab.angle x) 0 k' s
      rw [shiftEnd_zero, zero_add] at h
      exact h.symm
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      show r.frameInChart x p * (G p * phaseField (d := d) sidePhase k' p) = _ * _ * P p.1
      rw [phaseField, show sidePhase p = p.1 from sidePhase_tail p.1 (by
        rw [abs_of_nonpos (by linarith)]; linarith), mul_assoc]
  · refine (hc.congr (T₀ := R) fun q hq hT => ?_).convergesAtEnd
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    show r.frameInChart y (cornerPoint q) *
      (G (cornerPoint q) * phaseField (d := d) sidePhase k' (cornerPoint q)) = _
    rw [phaseField_eq_one ⟨0, by rw [(hR q hq.1 (by linarith)).1, Int.cast_zero]⟩, mul_one]
  · refine (((hrr.mul (hP 1)).congr_limit fun s _ => ?_).congr (T₀ := 1)
      fun p _ hT => ?_).convergesAtEnd
    · exact (mul_endRotation_shift ((F.ac.frameβ v).restrictScalars ℝ) (F.ac.angle v) k k' s).symm
    · simp only [Units.val_one, Int.cast_one, one_mul] at hT
      show r.frameInChart v p * (G p * phaseField (d := d) sidePhase k' p) = _ * _ * P p.1
      rw [phaseField, show sidePhase p = p.1 from sidePhase_tail p.1 (by
        rw [abs_of_nonneg (by linarith)]; linarith), mul_assoc]

/-- **A gauge turned at the middle corner and the right end.** -/
theorem turn_middle (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) (k' : ℤ) :
    IsTriangleGauge (F.turnMiddle k') r x y v (k + k')
      (fun p => G p * phaseField (d := d) middlePhase k' p) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    hG.mul_phase_fields isTurnPhase_middlePhase k'
  obtain ⟨hl, hc, hrr⟩ := hG.endLimit_frameInChart hr hK
  obtain ⟨R, hR1, hR⟩ := phases_cornerPoint
  set P := FloerAnalysis.TR.endRotation (shiftEnd k' (0 : Fin d → ℝ))
  have hP : ∀ σ : ℤˣ, EndLimit (fun p : ℝ × ℝ => P p.1) (fun s => P s) σ :=
    EndLimit.of_fst (FloerAnalysis.TR.contDiff_endRotation _).contDiffOn
  refine ⟨h1, h2, h3, fun t w => ?_, fun t ht w => ?_, fun t ht w => ?_, ?_, ?_, ?_⟩
  · show r.frame (1, t) ((G (1, t) * phaseField (d := d) middlePhase k' (1, t)) w) = _
    rw [h4 _ ⟨⟨by simp, mem_univ _⟩, fun h => by
      simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩ (Or.inr rfl)]
    exact hG.edge_one t w
  · show r.frame (0, t) ((G (0, t) * phaseField (d := d) middlePhase k' (0, t)) w) = _
    rw [h4 _ (edge_mem_triangleStrip ht.ne).1 (Or.inl rfl)]
    exact hG.edge_lower t ht w
  · show r.frame (0, t) ((G (0, t) * phaseField (d := d) middlePhase k' (0, t)) w) = _
    rw [h4 _ (edge_mem_triangleStrip ht.ne').1 (Or.inl rfl)]
    exact hG.edge_upper t ht w
  · refine (hl.congr (T₀ := 1) fun p _ hT => ?_).convergesAtEnd
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    show r.frameInChart x p * (G p * phaseField (d := d) middlePhase k' p) = _
    rw [phaseField_eq_one ⟨0, by
      rw [show middlePhase p = 0 from (middlePhase_tail p.1).1 (by linarith), Int.cast_zero]⟩,
      mul_one]
  · refine (((hc.mul (hP (-1))).congr_limit fun s _ => ?_).congr (T₀ := R)
      fun q hq hT => ?_).convergesAtEnd
    · show _ = _ * _ * P s
      have h := mul_endRotation_shift ((F.bc.frameβ y).restrictScalars ℝ) (F.bc.angle y) 0 k' s
      rw [shiftEnd_zero, zero_add] at h
      exact h.symm
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      show r.frameInChart y (cornerPoint q) *
        (G (cornerPoint q) * phaseField (d := d) middlePhase k' (cornerPoint q)) = _ * _ * P q.1
      rw [phaseField, (hR q hq.1 (by linarith)).2, endRotation_shiftEnd_sub_one, mul_assoc]
  · refine (((hrr.mul (hP 1)).congr_limit fun s _ => ?_).congr (T₀ := 1)
      fun p _ hT => ?_).convergesAtEnd
    · exact (mul_endRotation_shift ((F.ac.frameβ v).restrictScalars ℝ) (F.ac.angle v) k k' s).symm
    · simp only [Units.val_one, Int.cast_one, one_mul] at hT
      show r.frameInChart v p * (G p * phaseField (d := d) middlePhase k' p) = _ * _ * P p.1
      rw [phaseField, show middlePhase p = p.1 - 1 from (middlePhase_tail p.1).2 (by linarith),
        endRotation_shiftEnd_sub_one, mul_assoc]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The potential of a turned gauge** is the turned potential. -/
theorem gaugePotential_mul_phase (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ triangleStrip) (k' : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    gaugePotential r (fun q => G q * phaseField φ k' q) p =
      phasePotential φ k' (gaugePotential r G) p := by
  have hd : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ f triangleStrip →
      DifferentiableWithinAt ℝ f strip p := fun hf =>
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((hf p hp).differentiableWithinAt (by simp))
  have hd' : ∀ w, fderivWithin ℝ (fun q => G q * phaseField φ k' q) strip p w =
      G p * fderivWithin ℝ (phaseField φ k') strip p w +
        fderivWithin ℝ G strip p w * phaseField φ k' p := by
    intro w
    show fderivWithin ℝ (fun q => (G q).comp (phaseField φ k' q)) strip p w = _
    rw [fderivWithin_clm_comp (uniqueDiffOn_strip p hp.1) (hd hG.contDiffOn)
      (hd (f := phaseField φ k') ((FloerAnalysis.TR.contDiff_endRotation _).comp_contDiffOn hφ))]
    rfl
  set g := G p
  set P := (phaseField φ k' p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  set Q := (phaseField φ (-k') p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  have hg : IsUnit g := hG.isUnit hp
  have hinv : Ring.inverse (g * P) = Q * Ring.inverse g := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _
      (hg.mul (phaseField_isUnit φ k' p).1)) ?_
    rw [mul_assoc, ← mul_assoc P, (phaseField_cancel φ k' p).2, one_mul,
      Ring.mul_inverse_cancel _ hg]
  rw [gaugePotential_eq, hd', hd', hinv]
  show _ = Q * (gaugePotential r G p * P + fderivWithin ℝ (phaseField φ k') strip p (1, 0) +
    FloerAnalysis.Gauge.mulI d * fderivWithin ℝ (phaseField φ k') strip p (0, 1))
  rw [gaugePotential_eq, mul_assoc Q (Ring.inverse g)]
  refine congrArg (Q * ·) ?_
  show Ring.inverse g * _ = _
  simp only [mul_add, add_mul]
  rw [Ring.inverse_mul_cancel_left _ _ hg,
    show Ring.inverse g * (FloerAnalysis.Orientation.frameStructure r p *
        (g * fderivWithin ℝ (phaseField φ k') strip p (0, 1))) =
      FloerAnalysis.Gauge.mulI d * fderivWithin ℝ (phaseField φ k') strip p (0, 1) by
      rw [← mul_assoc, ← mul_assoc, hG.inverse_mul_frameStructure hr hp,
        mul_assoc _ (Ring.inverse g), Ring.inverse_mul_cancel _ hg, mul_one]]
  simp only [mul_assoc]
  abel

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A border read in a turned gauge is the turned border. -/
theorem changeBorder_mul_phase (hG : IsTriangleGauge F r x y v k G) (φ : ℝ × ℝ → ℝ) (k' : ℤ)
    {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ ContactIndependence.triangleTargets d) :
    changeBorder (fun p => G p * phaseField φ k' p)
        (fun p => Ring.inverse (G p * phaseField φ k' p)) f =
      (changeBorder G (fun p => Ring.inverse (G p)) f).transport
        (fieldMul (phaseField φ (-k'))) (fieldMul (phaseField φ k')) := by
  obtain ⟨m, n, ψ', Q, M⟩ := f
  simp only [changeBorder, SingularInstanton.Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, _⟩ : StripBorder d)) ?_ rfl
  funext j p
  show Ring.inverse (G p * phaseField (d := d) φ k' p) (ψ' j p) =
    phaseField φ (-k') p (Ring.inverse (G p) (ψ' j p))
  by_cases hp : p ∈ triangleStrip
  · rw [← mul_apply_eq_comp]
    refine DFunLike.congr_fun (left_inv_eq_right_inv (Ring.inverse_mul_cancel _
      ((hG.isUnit hp).mul (phaseField_isUnit φ k' p).1)) ?_) _
    rw [mul_assoc, ← mul_assoc (phaseField φ k' p), (phaseField_cancel φ k' p).2, one_mul,
      Ring.mul_inverse_cancel _ (hG.isUnit hp)]
  · have h0 : ψ' j p = 0 := (hψ j).1 p hp
    rw [h0, map_zero, map_zero, map_zero]

end IsTriangleGauge

end FarFloer.Signs
