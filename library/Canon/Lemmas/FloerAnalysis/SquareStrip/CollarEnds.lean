/-
Changes of frame near the edges of the strip, and turns between them.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.CollarFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MiddleTurn
import Canon.Lemmas.FloerAnalysis.SquareStrip.StillFrames

/-!
# Changes of frame near the edges, and turns between them

A gauge along the strip turns the first component through a number `k` of whole turns, evenly. The
turns are moved to the middle of the strip; then the frames near the edges are changed. So the
changes at an end with `k` turns and those at the same end without turns differ by a turn that does
not depend on the end.

## Main definitions

* `FloerAnalysis.Orientation.IsCollarEnd`: changes of frame near the edges.
* `FloerAnalysis.Orientation.turnedCollar`: the changes for an end with turns.

## Main results

* `FloerAnalysis.Orientation.IsCollarEnd.endRotation_mul_turnedCollar`: **turns of an end.**
* `FloerAnalysis.Orientation.IsGauge.exists_turnedPath`: **from a gauge to the frames of collars.**
-/

open scoped ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {m C C' : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Changes of frame at an end which are made near the edges. -/
structure IsCollarEnd (C : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  isFramePath : IsFramePath (fun σ p => C σ p.1) C C
  zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : C 0 s = 1
  eq_one (σ : ℝ) {s : ℝ} (hs : s ∈ Icc (2 / 5 : ℝ) (3 / 5)) : C σ s = 1

/-- The changes of frame for an end with `k` turns: the turns are moved to the middle, then the
frames near the edges are changed. -/
def turnedCollar (C : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℤ) (σ s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation (shiftEnd k 0) (min (2 * σ) 1 * (middleStep s - s)) * C (max (2 * σ - 1) 0) s

private theorem endRotation_zero_apply (s : ℝ) :
    (TR.endRotation (0 : Fin d → ℝ) s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1 :=
  ContinuousLinearMap.ext (endRotation_zero_speed s)

theorem turnedCollar_zero_turns (C : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (σ s : ℝ) :
    turnedCollar C 0 σ s = C (max (2 * σ - 1) 0) s := by
  rw [turnedCollar, shiftEnd_zero, endRotation_zero_apply, one_mul]

/-- First the turns are moved to the middle, by the path `Z`. -/
private theorem isFramePath_turned {Z : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {k : ℤ}
    (hZ : IsFramePath Z (fun _ _ => 1) fun σ s =>
      TR.endRotation (shiftEnd k 0) (σ * (middleStep s - s))) (h : IsFramePath W C C') :
    IsFramePath (fun σ p => Z (min (2 * σ) 1) p * W (max (2 * σ - 1) 0) p) (turnedCollar C 0)
      (turnedCollar C' k) := by
  have h1 : turnedCollar C 0 = fun σ s => 1 * C (max (2 * σ - 1) 0) s :=
    funext fun σ => funext fun s => (turnedCollar_zero_turns C σ s).trans (one_mul _).symm
  rw [h1]
  exact hZ.mul_after h

namespace IsCollarEnd

variable (h : IsCollarEnd C)
include h

/-- The changes for an end with turns. -/
theorem isFramePath_turnedCollar (k : ℤ) :
    IsFramePath (fun σ p => turnedCollar C k σ p.1) (turnedCollar C k) (turnedCollar C k) := by
  obtain ⟨Z, hZ, -⟩ := exists_turnPath (d := d) k
  exact (isFramePath_turned hZ h.isFramePath).limit_right

theorem turnedCollar_zero (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : turnedCollar C k 0 s = 1 := by
  rw [turnedCollar, mul_zero, min_eq_left zero_le_one, zero_mul, TR.endRotation_zero, zero_sub,
    max_eq_right (by norm_num), h.zero hs, one_mul]

/-- **Turns of an end.** They are moved to the middle of the strip. -/
theorem endRotation_mul_turnedCollar (θ : Fin d → ℝ) (k : ℤ) (σ : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TR.endRotation (shiftEnd k θ) s * turnedCollar C k σ s =
      TR.endRotation θ s * turnedCollar C 0 σ s * movedTurn k σ s := by
  have h1 : Commute (movedTurn k σ s) (C (max (2 * σ - 1) 0) s) := by
    rcases le_total (2 * σ) 1 with hσ | hσ
    · rw [max_eq_right (sub_nonpos.2 hσ), h.zero hs]
      exact .one_right _
    · rw [movedTurn_of_ge k hσ]
      by_cases h2 : s ∈ Icc (2 / 5 : ℝ) (3 / 5)
      · rw [h.eq_one _ h2]
        exact .one_right _
      · rw [middleTurn_of_notMem k (by
          rw [mem_Icc, not_and_or, not_le, not_le] at h2
          exact h2.imp (fun h => by linarith) fun h => by linarith)]
        exact .one_left _
  rw [turnedCollar_zero_turns, turnedCollar, ← mul_assoc, endRotation_mul_turn, mul_assoc, h1.eq,
    mul_assoc]

end IsCollarEnd

/-! ### Gauges -/

section Rep

open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The limit, at the end `x`, of the changes of frame from a gauge without turns at `x` to the
frames `Kβ` and `Kα` of the collars. -/
def gaugeCollar (F : FramedTori (d := d) Tα Tβ) (Kα Kβ : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (ℓ : ℝ) (vβ vα : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : X) :
    ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  collarEnd ℓ (fun s => (F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) s)
    ((Kβ x).restrictScalars ℝ) ((Kα x).restrictScalars ℝ) vβ vα

/-- **From a gauge to the frames of the collars.** Let `Kβ` and `Kα` be complex linear frames near
the two subsets, and let the frames of a gauge on the edges be joined to them by real maps. Then the
gauge is joined to a complex linear frame that is `Kβ` and `Kα` near the edges. The turns of the
gauge are moved to the middle before. -/
theorem IsGauge.exists_turnedPath (hG : IsGauge F r x y k G) (hr : r.IsOver φ) {Nα Nβ : Set X}
    (hNα : IsOpen Nα) (hNβ : IsOpen Nβ) {Kα Kβ : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hKα : ExtendsLocallyAlong Nα Kα) (hKβ : ExtendsLocallyAlong Nβ Kβ)
    (hbα : ∀ q ∈ Nα, Function.Bijective (Kα q)) (hbβ : ∀ q ∈ Nβ, Function.Bijective (Kβ q))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : 10 * ℓ ≤ 1)
    (h0 : ∀ p ∈ strip, p.1 ≤ 4 * ℓ → r.map p ∈ Nβ)
    (h1 : ∀ p ∈ strip, 1 - 4 * ℓ ≤ p.1 → r.map p ∈ Nα) (hx : x ∈ Nα ∩ Nβ) (hy : y ∈ Nα ∩ Nβ)
    {Vα Vβ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {αm αp βm βp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hVβ : IsRealHomotopy Vβ βm βp fun t => Ring.inverse (frameAlong r Kβ (0, t)) * G (0, t))
    (hVα : IsRealHomotopy Vα αm αp fun t => Ring.inverse (frameAlong r Kα (1, t)) * G (1, t)) :
    ∃ W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsFramePath W (turnedCollar (gaugeCollar F Kα Kβ ℓ βm αm x) 0)
        (turnedCollar (gaugeCollar F Kα Kβ ℓ βp αp y) k) ∧ (∀ p ∈ strip, W 0 p = 1) ∧
      (∀ p ∈ strip, p.1 ≤ ℓ → G p * W 1 p = frameAlong r Kβ p) ∧
      ∀ p ∈ strip, 1 - ℓ ≤ p.1 → G p * W 1 p = frameAlong r Kα p := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨Z, hZ, hZ0, hZ1⟩ := exists_turnPath (d := d) k
  have hxI := mem_inter_of_isOver hr
  have hB {z : X} (hz : z ∈ Tα ∩ Tβ) : IsUnit ((F.frameβ z).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz.2)
  have hlim {z : X} {σ : ℤˣ} {θ : Fin d → ℝ} (he : r.HasEnd z σ)
      (h : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
        (fun s => ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s)) σ) :=
    endLimit_frameInChart_mul hr hG he (H := fun s => (F.frameβ z).restrictScalars ℝ *
      TR.endRotation θ s) (contDiffOn_const.mul (contDiffOn_rotation θ)) h
  -- the frames whose turns are in the middle
  have hGu (p : ℝ × ℝ) (hp : p ∈ strip) : IsUnit (G p * Z 1 p) ∧
      frameStructure r p * (G p * Z 1 p) = G p * Z 1 p * Gauge.mulI d :=
    ⟨(hG.isUnit hp).mul (hZ.isUnit 1 h01 p hp), by
      rw [← mul_assoc, hG.frameStructure_mul hr hp, mul_assoc, mul_assoc]
      exact congrArg (G p * ·) (hZ.commute 1 h01 p hp).eq.symm⟩
  have hgx : EndLimit (fun p => r.frameInChart x p * (G p * Z 1 p))
      (fun s => (F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) s) (-1) := by
    have h := (hlim hr.2.2.2.2.2.1 hG.left).mul (hZ.left 1 h01)
    simpa only [mul_assoc, mul_one] using h
  have hgy : EndLimit (fun p => r.frameInChart y p * (G p * Z 1 p)) (fun s =>
      (F.frameβ y).restrictScalars ℝ * (TR.endRotation (F.angle y) s * middleTurn k s)) 1 := by
    have h := (hlim hr.2.2.2.2.2.2 hG.right).mul (hZ.right 1 h01)
    have h2 (s : ℝ) := endRotation_mul_turn k (F.angle y) 1 s
    simp only [show min (2 * 1) (1 : ℝ) = 1 by norm_num, movedTurn_of_ge k (σ := 1)
      (by norm_num)] at h2
    simpa only [mul_assoc, h2] using h
  have hgu (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      IsUnit ((F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) s) ∧
      IsUnit ((F.frameβ y).restrictScalars ℝ * (TR.endRotation (F.angle y) s * middleTurn k s)) :=
    ⟨(hB hxI.1).mul (isUnit_endRotation _ _),
      (hB hxI.2).mul ((isUnit_endRotation _ _).mul (isUnit_endRotation _ _))⟩
  have hVβ' : IsRealHomotopy Vβ βm βp fun t =>
      Ring.inverse (frameAlong r Kβ (0, t)) * (G (0, t) * Z 1 (0, t)) := by
    simpa only [(hZ1 _ _).1, mul_one] using hVβ
  have hVα' : IsRealHomotopy Vα αm αp fun t =>
      Ring.inverse (frameAlong r Kα (1, t)) * (G (1, t) * Z 1 (1, t)) := by
    simpa only [(hZ1 _ _).2, mul_one] using hVα
  obtain ⟨W, hW, hW0, hW1, hW2⟩ := exists_collarPath (G := fun p => G p * Z 1 p) hr
    (hG.contDiffOn.mul (hZ.contDiffOn 1 h01)) hGu hgx hgy hgu hNα hNβ hKα hKβ hbα hbβ hℓ
    (by linarith) h0 h1 hx hy hVβ' hVα'
  -- near the edges there are no turns
  have hend : collarEnd ℓ (fun s => (F.frameβ y).restrictScalars ℝ *
      (TR.endRotation (F.angle y) s * middleTurn k s)) ((Kβ y).restrictScalars ℝ)
        ((Kα y).restrictScalars ℝ) βp αp = gaugeCollar F Kα Kβ ℓ βp αp y := by
    have h2 (s : ℝ) : 5 * edgeStep (2 * ℓ) s ≤ 2 := by
      linarith [edgeStep_le (ℓ := 2 * ℓ) (by positivity) s]
    funext σ s
    simp only [gaugeCollar, collarEnd]
    congr 3 <;> funext s
    · rw [middleTurn_of_notMem k (.inl (h2 s)), mul_one]
    · rw [middleTurn_of_notMem k (.inr (by linarith [h2 s])), mul_one]
  rw [hend] at hW
  have h2 : min (2 * 1) (1 : ℝ) = 1 := by norm_num
  have h3 : max (2 * 1 - 1) (0 : ℝ) = 1 := by norm_num
  refine ⟨_, isFramePath_turned hZ hW, fun p hp => ?_, fun p hp h => ?_, fun p hp h => ?_⟩
  · rw [mul_zero, min_eq_left zero_le_one, zero_sub, max_eq_right (by norm_num), hZ0, hW0 p hp,
      one_mul]
  · rw [h2, h3, ← mul_assoc]
    exact hW1 p hp h
  · rw [h2, h3, ← mul_assoc]
    exact hW2 p hp h

/-- The changes of a gauge without turns are made near the edges. -/
theorem IsFramePath.isCollarEnd {Kα Kβ : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {ℓ : ℝ}
    {vα vβ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsFramePath W (turnedCollar (gaugeCollar F Kα Kβ ℓ vβ vα x) 0) m) (hℓ : 0 < ℓ)
    (hℓ' : 10 * ℓ ≤ 1) (hx : x ∈ Tβ)
    (hK : Function.Bijective (Kβ x) ∧ Function.Bijective (Kα x))
    (hv : IsUnit (vβ 1) ∧ IsUnit (vα 1)) : IsCollarEnd (gaugeCollar F Kα Kβ ℓ vβ vα x) := by
  have hone {σ s : ℝ} (h1 : edgeFactor ℓ (σ, s) = 1) (h2 : edgeFactor ℓ (σ, 1 - s) = 1) :
      gaugeCollar F Kα Kβ ℓ vβ vα x σ s = 1 := by
    have hu {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hA : Function.Bijective A) :
        IsUnit (A.restrictScalars ℝ) :=
      (ContinuousLinearMap.isUnit_iff_bijective (f := A.restrictScalars ℝ)).2 hA
    exact collarEnd_eq_one h1 h2 ⟨hu hK.1, hu hK.2⟩
      (fun s => (hu (F.bijective_β x hx)).mul (isUnit_endRotation _ _)) hv
  have h1 := h.comp_parameter (f := fun σ => (σ + 1) / 2) (by fun_prop) fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have h2 {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : turnedCollar (gaugeCollar F Kα Kβ ℓ vβ vα x) 0
      ((σ + 1) / 2) = gaugeCollar F Kα Kβ ℓ vβ vα x σ := by
    funext s
    rw [turnedCollar_zero_turns, show 2 * ((σ + 1) / 2) - 1 = σ by ring, max_eq_left hσ.1]
  exact {
    isFramePath := h1.limit (fun σ hσ => h2 hσ ▸ h1.left σ hσ) fun σ hσ s hs =>
      h2 hσ ▸ (h1.isUnit_end σ hσ s hs).1
    zero := fun _ => hone (by simp [edgeFactor]) (by simp [edgeFactor])
    eq_one := fun σ s hs => hone (edgeFactor_of_ge hℓ (by linarith [hs.1]) σ)
      (edgeFactor_of_ge hℓ (by linarith [hs.2]) σ) }

end Rep

end FloerAnalysis.Orientation
