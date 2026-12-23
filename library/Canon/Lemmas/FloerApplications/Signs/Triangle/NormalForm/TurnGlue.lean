/-
Turns that are exact near the corners commute with gluing.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Borders
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceField
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceTarget
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnHomotopy

/-!
# Turns and gluing

A turn whose function is exactly affine near each corner carries static potentials to static ones
and glued normal forms to the gluings of the turned pieces, each read in its own turn.

## Main definitions

* `FarFloer.Signs.IsExactTurn`: turns that are affine near the corners.

## Main results

* `FarFloer.Signs.exists_isExactTurn_sidePhase`, `FarFloer.Signs.exists_isExactTurn_middlePhase`:
  the two turns.
* `FarFloer.Signs.IsExactTurn.static`: turned static potentials.
* `FarFloer.Signs.IsExactTurn.incomingField_eq`, `FarFloer.Signs.IsExactTurn.outgoingField_eq`,
  `FarFloer.Signs.IsExactTurn.cornerGlueField_eq`: turned glued potentials.
* `FarFloer.Signs.IsExactTurn.changeBorder_incoming`,
  `FarFloer.Signs.IsExactTurn.changeBorder_outgoing`,
  `FarFloer.Signs.IsExactTurn.exists_changeBorder_corner`: turned glued borders.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation Complex
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner incomingBorder
  outgoingBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {φ : ℝ × ℝ → ℝ} {l m r : ℤ × ℤ} {R T ρ : ℝ} {k : ℤ}

/-- The turn is the affine function of the corner from the time `R` on. -/
structure IsExactTurn (φ : ℝ × ℝ → ℝ) (l m r : ℤ × ℤ) (R : ℝ) : Prop
    extends IsTurnPhase φ l m r where
  nonneg : 0 ≤ R
  exact_left : ∀ p ∈ strip, p.2 ≤ -R → φ p = (l.1 : ℝ) * p.1 + l.2
  exact_corner : ∀ q ∈ strip, q.2 ≤ -R → φ (cornerPoint q) = (m.1 : ℝ) * q.1 + m.2
  exact_right : ∀ p ∈ strip, R ≤ p.2 → φ p = (r.1 : ℝ) * p.1 + r.2

/-- The turn at the two ends is exact. -/
theorem exists_isExactTurn_sidePhase : ∃ R, IsExactTurn sidePhase (1, 0) (0, 0) (1, 0) R := by
  obtain ⟨R, hR1, hR⟩ := phases_cornerPoint
  refine ⟨R, isTurnPhase_sidePhase, by linarith, fun p _ hp => ?_, fun q hq hq' => ?_,
    fun p _ hp => ?_⟩
  · rw [show sidePhase p = p.1 from sidePhase_tail p.1 (by linarith [neg_le_abs p.2])]
    simp
  · simp [(hR q hq.1 hq').1]
  · rw [show sidePhase p = p.1 from sidePhase_tail p.1 (by linarith [le_abs_self p.2])]
    simp

/-- The turn at the middle corner and the right end is exact. -/
theorem exists_isExactTurn_middlePhase :
    ∃ R, IsExactTurn middlePhase (0, 0) (1, -1) (1, -1) R := by
  obtain ⟨R, hR1, hR⟩ := phases_cornerPoint
  refine ⟨R, isTurnPhase_middlePhase, by linarith, fun p _ hp => ?_, fun q hq hq' => ?_,
    fun p _ hp => ?_⟩
  · rw [show middlePhase p = 0 from (middlePhase_tail p.1).1 (by linarith)]
    simp
  · simp [(hR q hq.1 hq').2, sub_eq_add_neg]
  · rw [show middlePhase p = p.1 - 1 from (middlePhase_tail p.1).2 (by linarith)]
    simp [sub_eq_add_neg]

/-- The degree of a shifted end. -/
theorem endParity_shiftEnd (k : ℤ) (a : Fin d → ℝ) : endParity (shiftEnd k a) = endParity a := by
  rw [endParity, endParity, Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [shiftEnd]
  split_ifs
  · rw [show (a i + 2 * Real.pi * k) / Real.pi = a i / Real.pi + ((2 * k : ℤ) : ℝ) by
      push_cast; field_simp [Real.pi_ne_zero], Int.floor_add_intCast, Int.cast_add]
    simp [show (2 : ZMod 2) = 0 from rfl]
  · rfl

/-- The inverse of a turn. -/
theorem inverse_phaseField (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) :
    Ring.inverse (phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = phaseField φ (-k) p :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (phaseField_isUnit φ k p).1)
    (phaseField_cancel φ k p).2

/-- A constant rate on the first coordinate is a shift. -/
theorem scaleBy_comp_diagI (n : ℤ) (k : ℤ) :
    (scaleBy ((n : ℝ) : ℂ) (FloerAnalysis.Gauge.mulI d)).comp
        (diagI (shiftEnd k (0 : Fin d → ℝ))) = diagI (shiftEnd (k * n) (0 : Fin d → ℝ)) := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp [scaleBy_mulI_apply, diagI, shiftEnd]
  split <;> push_cast <;> ring

/-- Near a point where the turn is affine it is a turn of the strip. -/
theorem phasePotential_of_affine (hφ : ContDiffOn ℝ ∞ φ triangleStrip) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) {n : ℤ × ℤ}
    (he : φ =ᶠ[𝓝[strip] p] fun q => (n.1 : ℝ) * q.1 + n.2) (k : ℤ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    phasePotential φ k S p = turnPotential (k * n.1) (fun _ => S p) p := by
  have e0 : φ p = (n.1 : ℝ) * p.1 + n.2 := he.self_of_nhdsWithin hp.1
  have hrate : phaseRate φ p = ((n.1 : ℝ) : ℂ) := by
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (n.1 : ℝ)).add_const
      (n.2 : ℝ)
    rw [phaseRate, he.fderivWithin_eq e0, hd.hasFDerivWithinAt.fderivWithin
      (FloerAnalysis.TR.uniqueDiffOn_strip p hp.1)]
    simp [Complex.ext_iff]
  rw [phasePotential_eq hφ k hp, hrate, scaleBy_comp_diagI, phaseField, phaseField, e0,
    endRotation_affine, endRotation_affine, turnPotential, neg_mul]

/-- The turned potential in the coordinates of the middle corner. -/
theorem cornerPotential_phase_of_affine (hφ : ContDiffOn ℝ ∞ φ triangleStrip) {q : ℝ × ℝ}
    (hq : q ∈ strip) (hτ : q.2 < 0) {n : ℤ × ℤ}
    (he : (fun x => φ (cornerPoint x)) =ᶠ[𝓝[strip] q] fun x => (n.1 : ℝ) * x.1 + n.2) (k : ℤ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    cornerPotential (phasePotential φ k S) q =
      turnPotential (k * n.1) (fun _ => cornerPotential S q) q := by
  have hp := (cornerPoint_mem hq hτ).1
  have e0 : φ (cornerPoint q) = (n.1 : ℝ) * q.1 + n.2 := he.self_of_nhdsWithin hq
  have hd : DifferentiableWithinAt ℝ φ strip (cornerPoint q) :=
    differentiableWithinAt_of_contDiffOn hφ hp
  have hrate : conj (cornerDerivative q) * phaseRate φ (cornerPoint q) = ((n.1 : ℝ) : ℂ) := by
    have ha := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (n.1 : ℝ)).add_const
      (n.2 : ℝ)
    have h := he.fderivWithin_eq (𝕜 := ℝ) e0
    rw [ha.hasFDerivWithinAt.fderivWithin (FloerAnalysis.TR.uniqueDiffOn_strip q hq),
      show (fun x => φ (cornerPoint x)) = φ ∘ cornerPoint from rfl] at h
    have h₁ := DFunLike.congr_fun h (1, 0)
    have h₂ := DFunLike.congr_fun h (0, 1)
    simp [fderivWithin_comp_cornerPoint hq hτ hd] at h₁ h₂
    simp [phaseRate, Complex.ext_iff]
    constructor <;> linarith
  rw [cornerPotential, phasePotential_eq hφ k hp, phaseField, phaseField, e0, endRotation_affine,
    endRotation_affine, turnPotential, neg_mul, cornerPotential, ← scaleBy_comp_diagI, ← hrate]
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp [scaleBy_mulI_apply, smul_eq_mul]
  ring

/-- A potential on the triangle read back from the coordinates of the middle corner. -/
theorem eq_scaleBy_cornerPotential {q : ℝ × ℝ} (hτ : q.2 < 0)
    (F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    F (cornerPoint q) = (scaleBy (conj (cornerDerivative q))⁻¹ (FloerAnalysis.Gauge.mulI d)).comp
      (cornerPotential F q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, cornerPotential,
    ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, smul_smul,
    inv_mul_cancel₀ (by simpa using cornerDerivative_ne_zero hτ), one_smul]

/-- Borders with admitted parts of an appended framing. -/
theorem admitted_of_isFraming_append {b b' : StripBorder d}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTriangleFraming (b.append b') S) :
    ((∀ j, b.ψ j ∈ ContactIndependence.triangleTargets d) ∧
        ∀ i, (fun u => b.Q u i) ∈ ContactIndependence.triangleForms d) ∧
      (∀ j, b'.ψ j ∈ ContactIndependence.triangleTargets d) ∧
        ∀ i, (fun u => b'.Q u i) ∈ ContactIndependence.triangleForms d := by
  obtain ⟨m₁, n₁, ψ, Q, M⟩ := b
  obtain ⟨m₂, n₂, ψ', Q', M'⟩ := b'
  refine ⟨⟨fun j => ?_, fun i => ?_⟩, fun j => ?_, fun i => ?_⟩
  · show ψ j ∈ _
    rw [← Fin.append_left ψ ψ' j]
    exact h.1 _
  · show (fun u => Q u i) ∈ _
    rw [show (fun u => Q u i) = fun u => Fin.append (Q u) (Q' u) (Fin.castAdd n₂ i) from
      funext fun u => (Fin.append_left _ _ i).symm]
    exact h.2.1 _
  · show ψ' j ∈ _
    rw [← Fin.append_right ψ ψ' j]
    exact h.1 _
  · show (fun u => Q' u i) ∈ _
    rw [show (fun u => Q' u i) = fun u => Fin.append (Q u) (Q' u) (Fin.natAdd n₁ i) from
      funext fun u => (Fin.append_right _ _ i).symm]
    exact h.2.1 _

namespace IsExactTurn

variable (h : IsExactTurn φ l m r R) {a' a b c : Fin d → ℝ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
include h

/-- Before the time `-R` the turn is that of the left end. -/
theorem eventually_left {p : ℝ × ℝ} (hp : p.2 < -R) :
    φ =ᶠ[𝓝[strip] p] fun q => (l.1 : ℝ) * q.1 + l.2 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds hp)] with q hq hq'
  exact h.exact_left q hq (le_of_lt hq')

/-- After the time `R` the turn is that of the right end. -/
theorem eventually_right {p : ℝ × ℝ} (hp : R < p.2) :
    φ =ᶠ[𝓝[strip] p] fun q => (r.1 : ℝ) * q.1 + r.2 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds hp)] with q hq hq'
  exact h.exact_right q hq (le_of_lt hq')

/-- Before the time `-R` of the middle corner the turn is that of this corner. -/
theorem eventually_corner {q : ℝ × ℝ} (hq : q.2 < -R) :
    (fun x => φ (cornerPoint x)) =ᶠ[𝓝[strip] q] fun x => (m.1 : ℝ) * x.1 + m.2 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds hq)] with x hx hx'
  exact h.exact_corner x hx (le_of_lt hx')

/-- **A turned static potential is static on the strip at the three corners.** -/
theorem static {R' : ℝ}
    (hR : IsTriangleStaticPotential a b c R' S) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, max R' (R + 1) ≤ |t| →
      (t ≤ 0 → phasePotential φ k S (s, t) = diagI (shiftEnd (k * l.1) a) ∧
        cornerPotential (phasePotential φ k S) (s, t) = diagI (shiftEnd (k * m.1) b)) ∧
      (0 ≤ t → phasePotential φ k S (s, t) = diagI (shiftEnd (k * r.1) c)) := by
  intro s hs t ht
  have hst : ((s, t) : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
  have h1 : R < |t| := by linarith [le_max_right R' (R + 1)]
  have h2 : R' ≤ |t| := (le_max_left _ _).trans ht
  have hmem : ((s, t) : ℝ × ℝ) ∈ triangleStrip := mem_triangleStrip_of_time_ne hs fun e => by
    simp [e] at h1
    linarith [h.nonneg]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [abs_of_nonpos h0] at h1 h2
    have ht0 : t < 0 := by linarith [h.nonneg]
    rw [phasePotential_of_affine h.contDiffOn hmem (h.eventually_left (by linarith)),
      cornerPotential_phase_of_affine h.contDiffOn hst ht0 (h.eventually_corner (by linarith)),
      (hR.2 s t).1 (by linarith), (hR.2 s t).2.2 hs (by linarith)]
    exact ⟨diagI_shiftEnd _ _ _, diagI_shiftEnd _ _ _⟩
  · rw [abs_of_nonneg h0] at h1 h2
    rw [phasePotential_of_affine h.contDiffOn hmem (h.eventually_right (by linarith)),
      (hR.2 s t).2.1 (by linarith)]
    exact diagI_shiftEnd _ _ _

/-- A turned potential glued at the first corner. -/
theorem incomingField_eq (hT : R < T) (S' S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (phasePotential φ k (incomingField S' S T))
      (incomingField (turnPotential (k * l.1) S') (phasePotential φ k S) T) triangleStrip := by
  intro p hp
  by_cases ht : p.2 ≤ -T
  · rw [phasePotential_of_affine h.contDiffOn hp (h.eventually_left (by linarith)), incomingField,
      incomingField, if_pos ht, if_pos ht]
    rfl
  · rw [phasePotential_eq h.contDiffOn k hp, incomingField, incomingField, if_neg ht, if_neg ht,
      phasePotential_eq h.contDiffOn k hp]

/-- A turned potential glued at the last corner. -/
theorem outgoingField_eq (hT : R < T) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (phasePotential φ k (outgoingField S S' T))
      (outgoingField (phasePotential φ k S) (turnPotential (k * r.1) S') T) triangleStrip := by
  intro p hp
  by_cases ht : T ≤ p.2
  · rw [phasePotential_of_affine h.contDiffOn hp (h.eventually_right (by linarith)), outgoingField,
      outgoingField, if_pos ht, if_pos ht]
    rfl
  · rw [phasePotential_eq h.contDiffOn k hp, outgoingField, outgoingField, if_neg ht, if_neg ht,
      phasePotential_eq h.contDiffOn k hp]

/-- A turned potential glued at the middle corner. -/
theorem cornerGlueField_eq {Rs : ℝ}
    (hRs : ∀ p ∈ triangleStrip, (cornerCoordinate p).2 ≤ -Rs →
      cornerCoordinate p ∈ strip ∧ cornerPoint (cornerCoordinate p) = p)
    (hT : R < T) (hTs : Rs ≤ T) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (phasePotential φ k (cornerGlueField S S' T))
      (cornerGlueField (phasePotential φ k S) (turnPotential (k * m.1) S') T) triangleStrip := by
  intro p hp
  by_cases ht : (cornerCoordinate p).2 ≤ -T
  · obtain ⟨hq, hqp⟩ := hRs p hp (ht.trans (neg_le_neg hTs))
    set q := cornerCoordinate p with hqdef
    have hτ : q.2 < 0 := by linarith [h.nonneg]
    have hF : cornerPotential (cornerGlueField S S' T) q = S' (stripPointAtCorner T p) := by
      rw [cornerPotential, hqp, cornerGlueField, if_pos ht]
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, ContinuousLinearMap.comp_apply,
        scaleBy_mulI_apply, smul_smul,
        mul_inv_cancel₀ (by simpa using cornerDerivative_ne_zero hτ), one_smul]
    rw [← hqp, eq_scaleBy_cornerPotential hτ (phasePotential φ k _),
      cornerPotential_phase_of_affine h.contDiffOn hq hτ (h.eventually_corner (by linarith)), hF,
      hqp, cornerGlueField, if_pos ht]
    rfl
  · rw [phasePotential_eq h.contDiffOn k hp, cornerGlueField, cornerGlueField, if_neg ht, if_neg ht,
      phasePotential_eq h.contDiffOn k hp]

/-- A turned border glued at the first corner. -/
theorem changeBorder_incoming {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hf : IsWindowed f ρ) (hρ : ρ ≤ T) (hT : R < T)
    (hQ : ∀ i, (fun u => (incomingBorder f T).Q u i) ∈ ContactIndependence.triangleForms d) :
    changeBorder (phaseField φ k) (phaseField φ (-k)) (incomingBorder f T) =
      incomingBorder (f.transport (turnSection (k * l.1)) (turnSection (-(k * l.1)))) T := by
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    FloerAnalysis.TR.endRotation (shiftEnd (k * l.1) (0 : Fin d → ℝ)) q.1
  have e : EqOn (phaseField φ k) (incomingField G (phaseField φ k) T) triangleStrip :=
      fun p hp => by
    rw [incomingField]
    split_ifs with ht
    · rw [phaseField, h.exact_left p hp.1 (by linarith), endRotation_affine]
    · rfl
  have e' : EqOn (phaseField φ (-k))
      (fun p => Ring.inverse (incomingField G (phaseField φ k) T p)) triangleStrip := fun p hp => by
    rw [← inverse_phaseField, e hp]
  have hm : ∀ j, (incomingBorder f T).ψ j ∈ ContactIndependence.triangleTargets d := by
    rw [← sideBorder_neg_one]
    exact fun j => movedTarget_mem (hψ j) _ _
  rw [changeBorder_congr_triangle hm hQ e e', changeBorder_incomingBorder hf hρ]
  refine congrArg (incomingBorder · T) ?_
  obtain ⟨n, n', ψ, Q, M⟩ := f
  refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) ?_ ?_
  · funext j p
    show Ring.inverse (FloerAnalysis.TR.endRotation _ p.1) (ψ j p) = _
    rw [inverse_endRotation]
    simp [turnSection, shiftEnd, FloerAnalysis.TR.endRotation_apply]
    funext i
    congr 2
    split <;> push_cast <;> ring
  · funext u
    refine congrArg Q ?_
    funext p
    simp [G, turnSection]

/-- A turned border glued at the last corner. -/
theorem changeBorder_outgoing {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hf : IsWindowed f ρ) (hρ : ρ ≤ T) (hT : R < T)
    (hQ : ∀ i, (fun u => (outgoingBorder f T).Q u i) ∈ ContactIndependence.triangleForms d) :
    changeBorder (phaseField φ k) (phaseField φ (-k)) (outgoingBorder f T) =
      outgoingBorder (f.transport (turnSection (k * r.1)) (turnSection (-(k * r.1)))) T := by
  set K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    1 * FloerAnalysis.TR.endRotation (shiftEnd (k * r.1) (0 : Fin d → ℝ)) q.1
  have e : EqOn (phaseField φ k) (outgoingField (phaseField φ k) K T) triangleStrip :=
      fun p hp => by
    rw [outgoingField]
    split_ifs with ht
    · simp only [K, one_mul]
      rw [phaseField, h.exact_right p hp.1 (by linarith), endRotation_affine]
    · rfl
  have e' : EqOn (phaseField φ (-k))
      (fun p => Ring.inverse (outgoingField (phaseField φ k) K T p)) triangleStrip := fun p hp => by
    rw [← inverse_phaseField, e hp]
  have hm : ∀ j, (outgoingBorder f T).ψ j ∈ ContactIndependence.triangleTargets d := by
    rw [← sideBorder_one]
    exact fun j => movedTarget_mem (hψ j) _ _
  rw [changeBorder_congr_triangle hm hQ e e',
    changeBorder_outgoingBorder (G' := fun _ => 1) (fun _ _ => isUnit_one) _ hψ hf hρ]
  refine congrArg (fun g : StripBorder d => outgoingBorder
    (g.transport (turnSection (k * r.1)) (turnSection (-(k * r.1)))) T) ?_
  obtain ⟨n, n', ψ, Q, M⟩ := f
  simp [changeBorder, Border.transport, fieldMul]
  rfl

/-- A turned border glued at the middle corner. -/
theorem exists_changeBorder_corner {f : StripBorder d} (hf : IsWindowed f ρ) :
    ∃ T₀, ∀ T ≥ T₀,
      changeBorder (phaseField φ k) (phaseField φ (-k)) (cornerModelBorder f T) =
        cornerModelBorder
          (f.transport (turnSection (k * m.1)) (turnSection (-(k * m.1)))) T := by
  obtain ⟨Rs, -, hRs⟩ := exists_forall_cornerCoordinate_small
  refine ⟨max (max Rs ρ) (R + 1), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨hTs, hTρ⟩, hTR⟩ := hT
  obtain ⟨n, n', ψ, Q, M⟩ := f
  obtain ⟨hv, he⟩ := hf
  simp only [changeBorder, cornerModelBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · simp only [fieldMul_apply]
    by_cases hp : p ∈ triangleStrip
    · simp only [indicator_of_mem hp, map_smul]
      refine congrArg _ ?_
      by_cases hc : (cornerCoordinate p).2 ≤ -T
      · obtain ⟨hq, hqp, -⟩ := hRs p hp (hc.trans (neg_le_neg hTs))
        have e := h.exact_corner _ hq (by linarith)
        rw [hqp] at e
        rw [scaleBy_mulI_apply, scaleBy_mulI_apply, phaseField_smul_complex, phaseField, e,
          endRotation_affine, neg_mul]
        rfl
      · have h0 : ψ j (stripPointAtCorner T p) = 0 :=
          hv j _ (hTρ.trans ((le_abs_self _).trans' (show T ≤ (cornerCoordinate p).2 + 2 * T by
            linarith)))
        simp [turnSection, h0, scaleBy]
        exact funext fun i => by simp
    · simp only [indicator_of_notMem hp, map_zero]
  · obtain ⟨x, ℓ, hxs, hx, hl⟩ := he i
    replace hl : ∀ w, Q w i = ℓ (w x) := congrFun hl
    simp only [hl, fieldMul_apply]
    refine congrArg ℓ ?_
    have hy : ((x.1, x.2 - 2 * T) : ℝ × ℝ) ∈ strip := ⟨hxs.1, mem_univ _⟩
    have e := h.exact_corner _ hy (show x.2 - 2 * T ≤ -R by linarith [le_abs_self x.2])
    rw [phaseField, e, endRotation_affine]
    simp [turnSection]

end IsExactTurn

end FarFloer.Signs
