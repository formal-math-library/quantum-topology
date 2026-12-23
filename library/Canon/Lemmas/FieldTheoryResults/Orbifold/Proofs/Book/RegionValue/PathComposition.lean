/-
Paths of embeddings of the plane one after another.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PlanePath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths of the plane one after another

Two paths of embeddings of the plane of which the second is defined where the first ends are
followed one after the other by a path that rests in between.

## Main definitions

* `FieldTheoryResults.Orbifold.thenPath`: the path that follows the first and then the second.

## Main results

* `FieldTheoryResults.Orbifold.IsPlanePath.then`: it is a path.
* `FieldTheoryResults.Orbifold.IsPlanePath.then_cases`: at every time it is the first or the second.
-/

open Set Filter Topology Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {U V : Set (ℝ × ℝ)} {P Q : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- A path is smooth at every time. -/
theorem IsPlanePath.contDiffAt (hP : IsPlanePath U P) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ U) :
    ContDiffAt ℝ ∞ (P t) q :=
  (hP.smooth.contDiffAt ((isOpen_univ.prod hP.isOpen).mem_nhds ⟨mem_univ t, hq⟩)).comp q
    (contDiff_const.prodMk contDiff_id).contDiffAt

/-- A path is differentiable at every time. -/
theorem IsPlanePath.differentiableAt (hP : IsPlanePath U P) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ U) :
    DifferentiableAt ℝ (P t) q :=
  (hP.contDiffAt t hq).differentiableAt (by simp)

/-- The path that follows `P` up to the time `1 / 3` and `Q` from the time `2 / 3` on. -/
def thenPath (P Q : ℝ → ℝ × ℝ → ℝ × ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then P (smoothTransition (3 * t)) q
  else Q (smoothTransition (3 * t - 2)) (P 1 q)

theorem thenPath_of_le {t : ℝ} (h : t ≤ 1 / 2) :
    thenPath P Q t = P (smoothTransition (3 * t)) :=
  funext fun _ => if_pos h

theorem thenPath_of_gt {t : ℝ} (h : 1 / 2 < t) :
    thenPath P Q t = Q (smoothTransition (3 * t - 2)) ∘ P 1 :=
  funext fun _ => if_neg h.not_ge

theorem thenPath_one : thenPath P Q 1 = Q 1 ∘ P 1 := by
  rw [thenPath_of_gt (by norm_num), smoothTransition.one_of_one_le (by norm_num)]

theorem smoothTransition_mem (t : ℝ) : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩

/-- **One path after another is a path.** -/
theorem IsPlanePath.then (hP : IsPlanePath U P) (hQ : IsPlanePath V Q)
    (h : MapsTo (P 1) U V) : IsPlanePath U (thenPath P Q) where
  isOpen := hP.isOpen
  smooth := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨t, q⟩ := z
    have hσ : ∀ a b : ℝ, ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) =>
        (smoothTransition (a * z.1 - b), z.2) := fun a b =>
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
        contDiff_const)).prodMk contDiff_snd
    have hfirst : ContDiffAt ℝ ∞
        (fun z : ℝ × (ℝ × ℝ) => P (smoothTransition (3 * z.1)) z.2) (t, q) := by
      have := (hP.smooth.contDiffAt ((isOpen_univ.prod hP.isOpen).mem_nhds
        (⟨mem_univ (smoothTransition (3 * t - 0)), hz.2⟩ : (_, q) ∈ univ ×ˢ U))).comp (t, q)
        (hσ 3 0).contDiffAt
      simpa [Function.comp_def] using this
    rcases lt_or_ge t (2 / 3) with ht | ht
    · refine hfirst.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).inter
        ((isOpen_univ.prod hP.isOpen)) |>.mem_nhds ⟨ht, hz⟩] with w hw
      obtain ⟨hw₁, -, hw₂⟩ := hw
      simp only [mem_preimage, mem_Iio] at hw₁
      show thenPath P Q w.1 w.2 = _
      rcases le_or_gt w.1 (1 / 2) with h' | h'
      · rw [thenPath_of_le h']
      · rw [thenPath_of_gt h', smoothTransition.zero_of_nonpos (by linarith),
          smoothTransition.one_of_one_le (by linarith), Function.comp_apply,
          hQ.zero _ (h hw₂)]
    · have hP1 : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
          (smoothTransition (3 * z.1 - 2), P 1 z.2)) (t, q) :=
        ((hσ 3 2).fst.contDiffAt).prodMk
          (ContDiffAt.comp (f := Prod.snd) (t, q) (hP.contDiffAt 1 hz.2) contDiff_snd.contDiffAt)
      refine ((hQ.smooth.contDiffAt ((isOpen_univ.prod hQ.isOpen).mem_nhds
        (⟨mem_univ _, h hz.2⟩ : (smoothTransition (3 * t - 2), P 1 q) ∈ univ ×ˢ V))).comp (t, q)
          hP1).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show (1 / 2 : ℝ) < ((t, q) : ℝ × (ℝ × ℝ)).1 by dsimp only; linarith)] with w hw
      show thenPath P Q w.1 w.2 = _
      rw [thenPath_of_gt hw]
      rfl
  zero q hq := by
    rw [thenPath_of_le (by norm_num), mul_zero, smoothTransition.zero_of_nonpos le_rfl,
      hP.zero q hq]
  mem t _ q hq := by
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [thenPath_of_le ht]
      exact hP.mem _ (smoothTransition_mem _) q hq
    · rw [thenPath_of_gt ht]
      exact hQ.mem _ (smoothTransition_mem _) _ (h hq)
  injOn t _ := by
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [thenPath_of_le ht]
      exact hP.injOn _ (smoothTransition_mem _)
    · rw [thenPath_of_gt ht]
      exact (hQ.injOn _ (smoothTransition_mem _)).comp (hP.injOn 1 ⟨zero_le_one, le_rfl⟩) h
  det_pos t _ q hq := by
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [thenPath_of_le ht]
      exact hP.det_pos _ (smoothTransition_mem _) q hq
    · rw [thenPath_of_gt ht, fderiv_comp q (hQ.differentiableAt _ (h hq))
        (hP.differentiableAt _ hq)]
      show 0 < LinearMap.det ((fderiv ℝ (Q _) (P 1 q)).toLinearMap ∘ₗ
        (fderiv ℝ (P 1) q).toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos (hQ.det_pos _ (smoothTransition_mem _) _ (h hq))
        (hP.det_pos 1 ⟨zero_le_one, le_rfl⟩ q hq)

/-- **At every time one path after another is at the first or at the second**, with the
differential of this. -/
theorem IsPlanePath.then_cases (hP : IsPlanePath U P) (hQ : IsPlanePath V Q)
    (h : MapsTo (P 1) U V) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ U) :
    (∃ s ∈ Icc (0 : ℝ) 1, thenPath P Q t q = P s q ∧
        fderiv ℝ (thenPath P Q t) q = fderiv ℝ (P s) q) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, thenPath P Q t q = Q s (P 1 q) ∧
        ∀ v, fderiv ℝ (thenPath P Q t) q v = fderiv ℝ (Q s) (P 1 q) (fderiv ℝ (P 1) q v) := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · exact Or.inl ⟨_, smoothTransition_mem _, by rw [thenPath_of_le ht], by rw [thenPath_of_le ht]⟩
  · refine Or.inr ⟨_, smoothTransition_mem _, by rw [thenPath_of_gt ht]; rfl, fun v => ?_⟩
    rw [thenPath_of_gt ht, fderiv_comp q (hQ.differentiableAt _ (h hq))
      (hP.differentiableAt _ hq)]
    rfl

/-- At the end one path after another is the composite of the ends, with its differential. -/
theorem IsPlanePath.fderiv_then_one (hP : IsPlanePath U P) (hQ : IsPlanePath V Q)
    (h : MapsTo (P 1) U V) {q : ℝ × ℝ} (hq : q ∈ U) (v : ℝ × ℝ) :
    fderiv ℝ (thenPath P Q 1) q v = fderiv ℝ (Q 1) (P 1 q) (fderiv ℝ (P 1) q v) := by
  rw [thenPath_one, fderiv_comp q (hQ.differentiableAt _ (h hq))
    (hP.differentiableAt _ hq)]
  rfl

end FieldTheoryResults.Orbifold

end
