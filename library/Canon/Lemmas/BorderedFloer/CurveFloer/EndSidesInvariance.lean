/-
Linked ends are kept by conjugation, reversal and a change in the double coset.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.EndSides

/-!
# Invariance of linked ends

A conjugate of `W` has the chart moved by the conjugating element, the inverse of `W` the chart
turned by half a turn, and likewise for curves of `W'`; in each case the sides of the two ends
stay opposite or equal.

## Main results

* `BorderedFloer.CurveFloer.linkedEnds_congr`: conjugate or inverse periods, translated alike.
* `BorderedFloer.CurveFloer.linkedEnds_of_coset`: translations in one double coset.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open CurvePosition

variable {W W' g : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ}

/-- The chart of a conjugate, moved by the conjugating element. -/
def DiscChart.conjBy (Φ : DiscChart W) (h : FreeGroup (Fin 2)) : DiscChart (h * W * h⁻¹) where
  toFun z := Φ.toFun (act h⁻¹ z)
  invFun p := act h (Φ.invFun p)
  contDiffAt_toFun z hz := (Φ.contDiffAt_toFun _ (act_mem_disc _ hz)).comp z
    (exists_hasFDerivAt_act h⁻¹ hz).1
  contDiff_invFun := contDiff_iff_contDiffAt.2 fun p =>
    (exists_hasFDerivAt_act h (Φ.invFun_mem p)).1.comp p Φ.contDiff_invFun.contDiffAt
  invFun_mem p := act_mem_disc _ (Φ.invFun_mem p)
  left_inv z hz := by
    rw [Φ.left_inv _ (act_mem_disc _ hz), ← act_mul _ _ hz, mul_inv_cancel, act_one]
  right_inv p := by
    rw [← act_mul _ _ (Φ.invFun_mem p), inv_mul_cancel, act_one, Φ.right_inv]
  cross_pos p := by
    obtain ⟨-, A, hA, hApos⟩ := exists_hasFDerivAt_act h (Φ.invFun_mem p)
    rw [show (fun p => act h (Φ.invFun p)) = act h ∘ Φ.invFun from rfl,
      cross_fderiv_comp hA.differentiableAt (Φ.contDiff_invFun.differentiable (by simp) p),
      hA.fderiv]
    exact mul_pos hApos (Φ.cross_pos p)
  shift z hz := by
    rw [← act_mul _ _ hz, show h⁻¹ * (h * W * h⁻¹) = W * h⁻¹ by group, act_mul _ _ hz,
      Φ.shift _ (act_mem_disc _ hz)]

/-- The chart of the inverse, turned by half a turn. -/
def DiscChart.reverse (Φ : DiscChart W) : DiscChart W⁻¹ where
  toFun z := -Φ.toFun z
  invFun p := Φ.invFun (-p)
  contDiffAt_toFun z hz := (Φ.contDiffAt_toFun z hz).neg
  contDiff_invFun := Φ.contDiff_invFun.comp contDiff_neg
  invFun_mem p := Φ.invFun_mem _
  left_inv z hz := by rw [neg_neg, Φ.left_inv z hz]
  right_inv p := by rw [Φ.right_inv, neg_neg]
  cross_pos p := by
    rw [show (fun p => Φ.invFun (-p)) = Φ.invFun ∘ Neg.neg from rfl,
      cross_fderiv_comp (Φ.contDiff_invFun.differentiable (by simp) _) ((contDiff_neg (𝕜 := ℝ) (F := ℝ × ℝ) (n := ∞)).differentiable (by simp) p)]
    have e : fderiv ℝ (Neg.neg : ℝ × ℝ → ℝ × ℝ) p = -ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ((hasFDerivAt_id p).neg).fderiv
    rw [e]
    exact mul_pos (Φ.cross_pos _) (by simp [cross])
  shift z hz := by
    have e := Φ.shift_zpow (-1) hz
    rw [zpow_neg_one] at e
    rw [e]
    ext <;> simp [add_comm]

/-- Conjugates of the periods have a common period only if the periods have. -/
theorem HasNoCommonPeriod.conj (hg : HasNoCommonPeriod W W' g) (h k : FreeGroup (Fin 2)) :
    HasNoCommonPeriod (h * W * h⁻¹) (k * W' * k⁻¹) (h * g * k⁻¹) := fun m n e => by
  refine hg m n ?_
  rw [conj_zpow, conj_zpow] at e
  simpa [mul_assoc] using congrArg (fun x => h⁻¹ * x * k) e

/-- Inverses of the periods have a common period only if the periods have. -/
theorem HasNoCommonPeriod.inv_left (hg : HasNoCommonPeriod W W' g) :
    HasNoCommonPeriod W⁻¹ W' g :=
  fun m n e => hg (-m) n (by rwa [zpow_neg, ← inv_zpow])

/-- Inverses of the periods have a common period only if the periods have. -/
theorem HasNoCommonPeriod.inv_right (hg : HasNoCommonPeriod W W' g) :
    HasNoCommonPeriod W W'⁻¹ g :=
  fun m n e => neg_eq_zero.1 (hg m (-n) (by rwa [zpow_neg, ← inv_zpow]))

/-- The ends stay linked when the first period is conjugated. -/
theorem LinkedEnds.conj_left (hl : LinkedEnds W W' g) (h : FreeGroup (Fin 2)) :
    LinkedEnds (h * W * h⁻¹) W' (h * g) := by
  obtain ⟨Φ, L, hL, T, hT⟩ := hl
  refine ⟨Φ.conjBy h, L, hL, T, fun s hs t ht => ?_⟩
  have e : ∀ t, (Φ.conjBy h).toFun (act (h * g) (L t)) = Φ.toFun (act g (L t)) := fun t => by
    simp only [DiscChart.conjBy]
    rw [← act_mul _ _ (hL.2.1 t), inv_mul_cancel_left]
  rw [e, e]
  exact hT s hs t ht

/-- The ends stay linked when the second period is conjugated. -/
theorem LinkedEnds.conj_right (hl : LinkedEnds W W' g) (k : FreeGroup (Fin 2)) :
    LinkedEnds W (k * W' * k⁻¹) (g * k⁻¹) := by
  obtain ⟨Φ, L, hL, T, hT⟩ := hl
  refine ⟨Φ, fun t => act k (L t), ⟨?_, fun t => act_mem_disc _ (hL.2.1 t), fun t => ?_⟩, T,
    fun s hs t ht => ?_⟩
  · exact continuous_iff_continuousAt.2 fun t =>
      (exists_hasFDerivAt_act k (hL.2.1 t)).1.continuousAt.comp hL.1.continuousAt
  · show act k (L (t + 1)) = act (k * W' * k⁻¹) (act k (L t))
    rw [hL.2.2, ← act_mul _ _ (hL.2.1 t), ← act_mul _ _ (hL.2.1 t)]
    congr 1
    group
  · have e : ∀ t, act (g * k⁻¹) (act k (L t)) = act g (L t) := fun t => by
      rw [← act_mul _ _ (hL.2.1 t), inv_mul_cancel_right]
    rw [e, e]
    exact hT s hs t ht

/-- The ends stay linked when the first period is reversed. -/
theorem LinkedEnds.inv_left (hl : LinkedEnds W W' g) : LinkedEnds W⁻¹ W' g := by
  obtain ⟨Φ, L, hL, T, hT⟩ := hl
  exact ⟨Φ.reverse, L, hL, T, fun s hs t ht => by simpa [DiscChart.reverse] using hT s hs t ht⟩

/-- The ends stay linked when the second period is reversed. -/
theorem LinkedEnds.inv_right (hl : LinkedEnds W W' g) : LinkedEnds W W'⁻¹ g := by
  obtain ⟨Φ, L, hL, T, hT⟩ := hl
  refine ⟨Φ, fun t => L (-t), ⟨hL.1.comp continuous_neg, fun t => hL.2.1 _, fun t => ?_⟩, T,
    fun s hs t ht => ?_⟩
  · have e := act_zpow_apply hL (-t) (-1)
    rw [zpow_neg_one] at e
    rw [← e]
    push_cast
    rw [neg_add]
  · rw [mul_comm]
    exact hT (-t) (by linarith) (-s) (by linarith)

/-- The ends stay linked when the translation moves in its double coset. -/
theorem linkedEnds_of_coset (hl : LinkedEnds W W' g) (m n : ℤ) :
    LinkedEnds W W' (W ^ m * g * W' ^ n) := by
  obtain ⟨Φ, L, hL, T, hT⟩ := hl
  refine ⟨Φ, L, hL, T + |(n : ℝ)|, fun s hs t ht => ?_⟩
  have e : ∀ t, (Φ.toFun (act (W ^ m * g * W' ^ n) (L t))).2 =
      (Φ.toFun (act g (L (t + n)))).2 := fun t => by
    rw [mul_assoc, act_mul _ _ (hL.2.1 t), Φ.height_act_zpow m (act_mem_disc _ (hL.2.1 t)),
      act_mul _ _ (hL.2.1 t), ← act_zpow_apply hL]
  rw [e, e]
  exact hT _ (by linarith [neg_abs_le (n : ℝ)]) _ (by linarith [le_abs_self (n : ℝ)])

/-- Periods that are conjugates of two others or of their inverses, with translations carried
along, have linked ends together. -/
theorem linkedEnds_congr {h k W₂ W₂' : FreeGroup (Fin 2)}
    (h₁ : W₂ = h * W * h⁻¹ ∨ W₂ = h * W⁻¹ * h⁻¹)
    (h₂ : W₂' = k * W' * k⁻¹ ∨ W₂' = k * W'⁻¹ * k⁻¹) :
    LinkedEnds W W' g ↔ LinkedEnds W₂ W₂' (h * g * k⁻¹) := by
  constructor
  · intro hl
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hl.conj_left h).conj_right k
    · exact (hl.inv_right.conj_left h).conj_right k
    · exact (hl.inv_left.conj_left h).conj_right k
    · exact (hl.inv_left.inv_right.conj_left h).conj_right k
  · intro hl
    have hl' := (hl.conj_left h⁻¹).conj_right k⁻¹
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, inv_inv, mul_one] at hl'
    · exact hl'
    · simpa using hl'.inv_right
    · simpa using hl'.inv_left
    · simpa using hl'.inv_left.inv_right

end BorderedFloer.CurveFloer
