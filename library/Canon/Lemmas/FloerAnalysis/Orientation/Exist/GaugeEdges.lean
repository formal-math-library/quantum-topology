/-
Complex frames along the edges of a representative extend over the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeTrivialisation

/-!
# Frames with given edges

Complex linear frames along the two edges of a representative extend over the strip, if their limits
at the ends differ by rotations.

## Main results

* `FloerAnalysis.Orientation.exists_frame_of_edges`
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}

/-- **Complex frames along the edges extend over the strip**, if their limits at the ends differ by
rotations.  In the charts at the ends the extension is constant in time if the frames are. -/
theorem exists_frame_of_edges (hr : r.IsOver φ) {e : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ η : Fin d → ℝ} (hB : IsUnit B) (hC : IsUnit C)
    (he : ∀ c ∈ ({0, 1} : Set ℝ), ContDiff ℝ ∞ (e c) ∧
      (∀ t, IsUnit (e c t) ∧ frameStructure r (c, t) * e c t = e c t * Gauge.mulI d) ∧
      EndLimit (fun p => r.frameInChart x (c, p.2) * e c p.2)
        (fun _ => B * TR.endRotation θ c) (-1) ∧
      EndLimit (fun p => r.frameInChart y (c, p.2) * e c p.2)
        (fun _ => C * TR.endRotation η c) 1) :
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ G HeegaardFloer.strip ∧
      (∀ p ∈ HeegaardFloer.strip, IsUnit (G p) ∧ frameStructure r p * G p = G p * Gauge.mulI d) ∧
      (∀ c ∈ ({0, 1} : Set ℝ), ∀ t, G (c, t) = e c t) ∧
      EndLimit (fun p => r.frameInChart x p * G p) (fun s => B * TR.endRotation θ s) (-1) ∧
      EndLimit (fun p => r.frameInChart y p * G p)
        (fun s => C * TR.endRotation (shiftEnd k η) s) 1 ∧
      ∀ R, (∀ c ∈ ({0, 1} : Set ℝ), ∀ t,
          (t ≤ -R → r.frameInChart x (c, t) * e c t = B * TR.endRotation θ c) ∧
          (R ≤ t → r.frameInChart y (c, t) * e c t = C * TR.endRotation η c)) →
        ∃ R', ∀ p ∈ HeegaardFloer.strip,
          (p.2 ≤ -R' → r.frameInChart x p * G p = B * TR.endRotation θ p.1) ∧
          (R' ≤ p.2 → r.frameInChart y p * G p = C * TR.endRotation (shiftEnd k η) p.1) := by
  obtain ⟨Θ, c₀, T₀, hΘs, hΘ, hcu, hcI, hΘx, hΘy⟩ := exists_trivialisation hr
  have hI {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) : c ∈ Icc (0 : ℝ) 1 := by
    rcases hc with rfl | rfl <;> simp
  have hst {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) (t : ℝ) : (c, t) ∈ HeegaardFloer.strip :=
    ⟨hI hc, mem_univ _⟩
  -- the frame at the right end in the trivialisation
  have hright {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (ht : T₀ ≤ p.2)
      (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
      r.frameInChart y p * (Θ p * K) = c₀ * K := by
    obtain ⟨hs, hΘp⟩ := hΘy p hp ht
    rw [hΘp, ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hp) hs), one_mul]
  have hleft {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (ht : p.2 ≤ -T₀)
      (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : r.frameInChart x p * (Θ p * K) = K := by
    obtain ⟨hs, hΘp⟩ := hΘx p hp ht
    rw [hΘp, ← mul_assoc, Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hp) hs),
      one_mul]
  -- the frames of the edges in the trivialisation
  set w : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun c p =>
    Ring.inverse (Θ (c, p.2)) * e c p.2 with hw
  have hΘw {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) (p : ℝ × ℝ) : Θ (c, p.2) * w c p = e c p.2 := by
    rw [hw, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ _ (hst hc _)).1, one_mul]
  have hws {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) : ContDiff ℝ ∞ (w c) :=
    (contDiffOn_univ.1 (contDiffOn_inverse (hΘs.comp
      (contDiff_const.prodMk contDiff_snd).contDiffOn fun q _ => hst hc q.2)
        fun q _ => (hΘ _ (hst hc q.2)).1)).clm_comp ((he c hc).1.comp contDiff_snd)
  have hwu {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) (p : ℝ × ℝ) :
      IsUnit (w c p) ∧ Commute (w c p) (Gauge.mulI d) := by
    obtain ⟨hu, hi⟩ := hΘ _ (hst hc p.2)
    obtain ⟨hu', hi'⟩ := (he c hc).2.1 p.2
    refine ⟨hu.ringInverse.mul hu', hu.mul_left_cancel ?_⟩
    rw [← mul_assoc, hΘw hc, ← hi', ← mul_assoc, ← hi, mul_assoc, hΘw hc]
  have hwx {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) {t : ℝ} (ht : t ≤ -T₀) (s : ℝ) :
      w c (s, t) = r.frameInChart x (c, t) * e c t := by
    rw [← hΘw hc (s, t), hleft (hst hc t) ht]
  have hwy {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) {t : ℝ} (ht : T₀ ≤ t) (s : ℝ) :
      w c (s, t) = Ring.inverse c₀ * (r.frameInChart y (c, t) * e c t) := by
    rw [← hΘw hc (s, t), hright (hst hc t) ht, ← mul_assoc, Ring.inverse_mul_cancel _ hcu, one_mul]
  have hwm {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) :
      EndLimit (w c) (fun _ => B * TR.endRotation θ c) (-1) :=
    (he c hc).2.2.1.congr (T₀ := T₀) fun p _ hp => hwx hc (by simp at hp; linarith) _
  have hwp {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) :
      EndLimit (w c) (fun _ => Ring.inverse c₀ * (C * TR.endRotation η c)) 1 :=
    ((EndLimit.const (Ring.inverse c₀) 1).mul (he c hc).2.2.2).congr (T₀ := T₀)
      fun p _ hp => hwy hc (by simpa using hp) _
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hwc {c : ℝ} (p : ℝ × ℝ) : w c p = w c (0, p.2) := rfl
  have hz (θ : Fin d → ℝ) (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : K * TR.endRotation θ 0 = K := by
    rw [TR.endRotation_zero, mul_one]
  obtain ⟨k, W, hWs, hWu, hWe, hWl, hWr, hWst⟩ := exists_fill (hws h0) (hws h1) hwc hwc (hwu h0)
    (hwu h1) (hwm h0) (hwm h1) (hwp h0) (hwp h1) ((hz θ B).symm ▸ hB)
    (hcu.ringInverse.mul ((hz η C).symm ▸ hC)) (by rw [hz θ B])
    (by rw [hz η C, mul_assoc])
  rw [hz] at hWl hWst
  rw [hz] at hWr hWst
  refine ⟨k, fun p => Θ p * W p, hΘs.clm_comp hWs, fun p hp => ⟨(hΘ p hp).1.mul (hWu p hp).1, ?_⟩,
    ?_, hWl.congr (T₀ := T₀) fun p hp ht => hleft hp (by simp at ht; linarith) _, ?_,
    fun R hR => ?_⟩
  · rw [← mul_assoc, (hΘ p hp).2, mul_assoc, ← (hWu p hp).2.eq, mul_assoc]
  · rintro c (rfl | rfl) t
    · exact (congrArg _ (hWe t).1).trans (hΘw h0 (0, t))
    · exact (congrArg _ (hWe t).2).trans (hΘw h1 (0, t))
  · refine (((EndLimit.const c₀ 1).mul hWr).congr_limit fun s _ => ?_).congr (T₀ := T₀)
      fun p hp ht => hright hp (by simpa using ht) _
    rw [mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
  · have hlim (t : ℝ) : (t ≤ -max R T₀ →
          w 0 (0, t) = B ∧ w 1 (0, t) = B * TR.endRotation θ 1) ∧
        (max R T₀ ≤ t → w 0 (0, t) = Ring.inverse c₀ * C ∧
          w 1 (0, t) = Ring.inverse c₀ * (C * TR.endRotation η 1)) := by
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · have h2 : t ≤ -T₀ := by linarith [le_max_right R T₀]
        have h3 : t ≤ -R := by linarith [le_max_left R T₀]
        rw [hwx h0 h2, hwx h1 h2, (hR 0 h0 t).1 h3, (hR 1 h1 t).1 h3]
        exact ⟨hz _ _, rfl⟩
      · have h2 := (le_max_right R T₀).trans ht
        have h3 := (le_max_left R T₀).trans ht
        rw [hwy h0 h2, hwy h1 h2, (hR 0 h0 t).2 h3, (hR 1 h1 t).2 h3]
        exact ⟨congrArg _ (hz _ _), rfl⟩
    obtain ⟨R', hR'⟩ := hWst _ hlim
    refine ⟨max R' T₀, fun p hp => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [hleft hp (by linarith [le_max_right R' T₀]),
        (hR' p.1 p.2).1 (by linarith [le_max_left R' T₀])]
    · rw [hright hp ((le_max_right R' T₀).trans ht),
        (hR' p.1 p.2).2 ((le_max_left R' T₀).trans ht), mul_assoc, ← mul_assoc,
        Ring.mul_inverse_cancel _ hcu, one_mul]

end FloerAnalysis.Orientation
