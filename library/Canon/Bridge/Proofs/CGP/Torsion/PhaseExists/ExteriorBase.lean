/-
The field of the exterior turned to the normal near the tubes, with a transverse field.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFrame
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Gluing
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Fields turned to the normal near the tubes

A field which runs along the meridians of tubes of radius two, with a transverse field radial
there, is turned to the inward normal between the radii `3 / 2` and `7 / 4`; the transverse field
becomes the longitudinal one inside the radius `7 / 4` and stays independent of it.

## Main results

* `CGP.ExteriorCharge.exists_base`
-/

open Set Filter Topology Metric
open Manifold3.UnknotCharge (unitClamp continuous_unitClamp unitClamp_mem unitClamp_of_nonpos
  unitClamp_of_one_le)
open scoped Manifold ContDiff

noncomputable section

namespace CGP.ExteriorCharge

open Knot.Tube (turnCut)

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L) {v w : S3 → E3} {a : ℝ}

/-- The coordinates of the turned field. -/
private def turnedVec (a : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (0, ((turnCut ‖p.2‖ : ℂ) * ((a : ℂ) * Complex.I) +
    (1 - (turnCut ‖p.2‖ : ℂ)) * ((-1 / max ‖p.2‖ 1 : ℝ) : ℂ)) * p.2)

private theorem turnedVec_ne_zero (ha : a ≠ 0) {p : ℝ × ℂ} (hp : 1 ≤ ‖p.2‖) :
    turnedVec a p ≠ 0 := by
  have hr : (0 : ℝ) < ‖p.2‖ := lt_of_lt_of_le one_pos hp
  intro e
  have h := congrArg Prod.snd e
  simp only [turnedVec, Prod.snd_zero, mul_eq_zero] at h
  rcases h with h | h
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [max_eq_left hp] at hre him
    rcases him with h0 | h0
    · rw [h0] at hre
      rcases hre with h1 | h1
      · norm_num at h1
      · exact hr.ne' (by simpa using h1)
    · exact ha h0
  · exact norm_pos_iff.1 hr h

private theorem continuous_turnedVec : Continuous (turnedVec a) := by
  have hc : Continuous fun p : ℝ × ℂ => (turnCut ‖p.2‖ : ℂ) :=
    Complex.continuous_ofReal.comp (Knot.Tube.continuous_turnCut.comp continuous_snd.norm)
  exact continuous_const.prodMk (((hc.mul continuous_const).add ((continuous_const.sub hc).mul
    (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_snd.norm.max continuous_const) fun p =>
        (lt_of_lt_of_le one_pos (le_max_right _ _)).ne')))).mul continuous_snd)

/-- **The turned field and a transverse field.** -/
theorem exists_base (ha : a ≠ 0) (hv : ContinuousOn v T.exterior) (hw : ContinuousOn w T.exterior)
    (hv0 : ∀ x ∈ T.exterior, v x ≠ 0) {Z : Set S3}
    (hvT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
      v (T i p) = tubeVec T i p (0, (a : ℂ) * Complex.I * p.2))
    (hwT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 → ∃ c : ℝ, 0 < c ∧
      w (T i p) = tubeVec T i p (0, (c : ℂ) * p.2))
    (hind : ∀ x ∈ T.exterior, x ∉ Z → LinearIndependent ℝ ![v x, w x]) :
    ∃ U W : S3 → E3, ContinuousOn U T.exterior ∧ ContinuousOn W T.exterior ∧
      (∀ x ∈ T.exterior, U x ≠ 0) ∧
      (∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 → U (T i p) =
        turnCut ‖p.2‖ • v (T i p) + (1 - turnCut ‖p.2‖) •
          tubeVec T i p (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2)) ∧
      (∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 7 / 4 → W (T i p) = tubeVec T i p (1, 0)) ∧
      (∀ x ∈ T.exterior, (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 31 / 16 → T i p ≠ x) →
        U x = v x ∧ W x = w x) ∧
      ∀ x ∈ T.exterior, x ∉ Z → LinearIndependent ℝ ![U x, W x] := by
  have hmem : ∀ {i} {p : ℝ × ℂ}, 1 ≤ ‖p.2‖ → T i p ∈ T.exterior := fun {i p} hp =>
    T.apply_mem_exterior_iff.2 hp
  obtain ⟨U, hUc, hUin, hUout⟩ := T.exists_replace (31 / 16) hv
    (fun i p => tubeVec T i p (turnedVec a p))
    (fun i => (continuous_tubeVec T i continuous_id continuous_turnedVec).continuousOn)
    (fun i t z => tubeVec_periodic T i t z _)
    (fun i p hp hA => by
      rw [hvT i p (by rw [hp]; norm_num) (by rw [hp]; norm_num)]
      simp [turnedVec, Knot.Tube.turnCut_of_ge (show (7 : ℝ) / 4 ≤ ‖p.2‖ by rw [hp]; norm_num)])
  let lam : ℝ × ℂ → ℝ := fun p => unitClamp (8 * ‖p.2‖ - 14)
  have hlam : Continuous lam := continuous_unitClamp.comp (by fun_prop)
  have hlam1 : ∀ p : ℝ × ℂ, 15 / 8 ≤ ‖p.2‖ → lam p = 1 := fun p h =>
    unitClamp_of_one_le (by linarith)
  obtain ⟨W, hWc, hWin, hWout⟩ := T.exists_replace (31 / 16) hw
    (fun i p => tubeVec T i p (1 - lam p, 0) + lam p • w (T i p))
    (fun i => (continuous_tubeVec T i continuous_id
      ((continuous_const.sub hlam).prodMk continuous_const)).continuousOn.add
      (hlam.continuousOn.smul (hw.comp (T.continuous i).continuousOn fun p hp => hp.1)))
    (fun i t z => by rw [tubeVec_periodic, T.periodic])
    (fun i p hp hA => by
      rw [hlam1 p (by rw [hp]; norm_num), sub_self, tubeVec_eq,
        show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, map_zero, zero_add, one_smul])
  have hcase : ∀ x ∈ T.exterior, (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 31 / 16 → T i p ≠ x) ∨
      ∃ i, ∃ p : ℝ × ℂ, 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 31 / 16 ∧ T i p = x := by
    intro x hx
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 31 / 16 ∧ T i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      exact .inr ⟨i, p, T.apply_mem_exterior_iff.1 hx, hp, rfl⟩
    · simp only [not_exists, not_and] at h
      exact .inl h
  refine ⟨U, W, hUc, hWc, fun x hx => ?_, fun i p h1 h2 => ?_, fun i p h1 h2 => ?_,
    fun x _ h => ⟨hUout x h, hWout x h⟩, fun x hx hxZ => ?_⟩
  · rcases hcase x hx with h | ⟨i, p, h1, h2, rfl⟩
    · exact hUout x h ▸ hv0 x hx
    · exact hUin i p h2 ▸ tubeVec_ne_zero T i p (turnedVec_ne_zero ha h1)
  · have e : tubeVec T i p (turnedVec a p) = turnCut ‖p.2‖ • v (T i p) + (1 - turnCut ‖p.2‖) •
        tubeVec T i p (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2) := by
      rw [hvT i p h1 h2, tubeVec_eq, tubeVec_eq, tubeVec_eq, ← map_smul, ← map_smul, ← map_add]
      refine congrArg _ (Prod.ext (by simp [turnedVec]) ?_)
      simp [turnedVec, max_eq_left h1, Complex.real_smul]
      ring
    rw [← e]
    by_cases h : ‖p.2‖ ≤ 31 / 16
    · exact hUin i p h
    · rw [hUout _ fun j q hq he => h (by
        have e2 := (Knot.Tube.injective T (s := q.1) (w := q.2) (t := p.1) (w' := p.2) he).2.1
        rwa [← e2]), e, Knot.Tube.turnCut_of_ge
        (by linarith), one_smul, sub_self, zero_smul, add_zero]
  · rw [hWin i p (by linarith), show lam p = 0 from unitClamp_of_nonpos (by linarith), sub_zero,
      zero_smul, add_zero]
  · rcases hcase x hx with h | ⟨i, p, h1, h2, rfl⟩
    · rw [hUout x h, hWout x h]
      exact hind x hx hxZ
    rw [hUin i p h2, hWin i p h2]
    obtain ⟨c, hc, hwc⟩ := hwT i p h1 (by linarith)
    rw [hwc, tubeVec_eq T i p (1 - lam p, 0), tubeVec_eq T i p (0, _), ← map_smul, ← map_add]
    refine linearIndependent_tubeVec T i p (LinearIndependent.pair_iff.2 fun α β h => ?_)
    have hne : p.2 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos h1)
    have e1 := congrArg Prod.fst h
    simp [turnedVec] at e1
    by_cases hl : lam p = 1
    · have hr : 7 / 4 ≤ ‖p.2‖ := by
        by_contra hlt
        rw [show lam p = 0 from unitClamp_of_nonpos (by linarith)] at hl
        exact zero_ne_one hl
      have e2 := congrArg Prod.snd h
      simp [turnedVec, Knot.Tube.turnCut_of_ge hr, hl, Complex.real_smul] at e2
      have e3 : ((α : ℂ) * ((a : ℂ) * Complex.I) + (β : ℂ) * c) * p.2 = 0 := by
        linear_combination e2
      have e4 := (mul_eq_zero.1 e3).resolve_right hne
      have hre := congrArg Complex.re e4
      have him := congrArg Complex.im e4
      simp [ha, hc.ne'] at hre him
      exact ⟨him, hre⟩
    · have hβ : β = 0 := e1.resolve_right (sub_ne_zero.2 (Ne.symm hl))
      subst hβ
      refine ⟨?_, rfl⟩
      rw [zero_smul, add_zero] at h
      exact (smul_eq_zero.1 h).resolve_right (turnedVec_ne_zero ha h1)

end CGP.ExteriorCharge
