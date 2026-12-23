/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.ArcPieces

/-!
# Threads glued and turnings parametrised again

Two threads that meet in a ribbon with two ends are one thread over both spans, a thread may be
changed off the neighbourhoods of its heights, and a turn in height stays one when the time is
changed affinely.

## Main results

* `FurtherProofs.Orbifold.exists_glued`: two threads that meet are one.
* `FurtherProofs.Orbifold.ShowsThread.of_local`: a thread from local ones.
* `FurtherProofs.Orbifold.iteratedDeriv_two_affine`: the second derivative after an affine change.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB
open RibbonGraphB.Diagram FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- The second derivative after an affine change of the time. -/
theorem iteratedDeriv_two_affine (f : ℝ → ℝ) (a b t : ℝ) :
    iteratedDeriv 2 (fun u => f (a + b * u)) t = b ^ 2 * iteratedDeriv 2 f (a + b * t) := by
  have h : ∀ k : ℝ → ℝ, deriv (fun u => k (a + b * u)) = fun u => b * deriv k (a + b * u) :=
    fun k => funext fun u => by
      rw [deriv_comp_mul_left (f := fun v => k (a + v)), deriv_comp_const_add, smul_eq_mul]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h f, deriv_const_mul_field, h (deriv f)]
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {c : C × Bool} {γ : ℝ → ℝ × ℝ × ℝ}

/-- A thread rises with the height. -/
theorem ShowsThread.height_deriv {I : Set ℝ} (h : ShowsThread D.figure c γ I) {a b z : ℝ}
    (hab : a < b) (hI : Icc a b ⊆ I) (hz : z ∈ Icc a b) : (deriv γ z).2.2 = 1 := by
  have hd := ((h.1 z (hI hz)).1.differentiableAt (by simp)).hasDerivAt
  have h₁ : HasDerivWithinAt (fun s => (γ s).2.2) (deriv γ z).2.2 (Icc a b) z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt z hd)).hasDerivWithinAt
  exact (uniqueDiffOn_Icc hab z hz).eq_deriv _ h₁
    (((hasDerivAt_id z).hasDerivWithinAt).congr (fun s hs => h.2 s (hI hs)) (h.2 z (hI hz)))

/-- **A thread from local ones.** -/
theorem ShowsThread.of_local {I : Set ℝ}
    (h : ∀ z ∈ I, ∃ δ J, z ∈ J ∧ ShowsThread D.figure c δ J ∧ γ =ᶠ[𝓝 z] δ) :
    ShowsThread D.figure c γ I := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨δ, J, hzJ, hδ, e⟩ := h z hz
  · obtain ⟨hs, hne, ν, hν, hmem⟩ := hδ.1 z hzJ
    rw [e.deriv_eq, e.self_of_nhds]
    exact ⟨hs.congr_of_eventuallyEq e, hne, ν, hν, hmem⟩
  · rw [e.self_of_nhds]
    exact hδ.2 z hzJ

/-- **Two threads that meet in a ribbon with two ends are one.** -/
theorem exists_glued {δ₁ δ₂ : ℝ → ℝ × ℝ × ℝ} {a b e : ℝ} (hab : a < b) (hbe : b < e)
    (h₁ : ShowsThread D.figure c δ₁ (Icc a b)) (h₂ : ShowsThread D.figure c δ₂ (Icc b e))
    (hm : δ₁ b = δ₂ b) (hf : IsFree D (δ₁ b)) :
    ∃ δ, ShowsThread D.figure c δ (Icc a e) ∧ EqOn δ δ₁ (Icc a b) ∧ EqOn δ δ₂ (Icc b e) := by
  obtain ⟨hp₁, hv₁⟩ := ShowsPath.restrict h₁.1 hab le_rfl
  obtain ⟨hp₂, hv₂⟩ := ShowsPath.restrict h₂.1 hbe le_rfl
  obtain ⟨γ, σ, φ₁, φ₂, hγ, hJ⟩ := exists_joined hp₁ hp₂ (by simpa using hm) (by simpa using hf)
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward true * (deriv γ u).2.2 := fun u hu => by
    rcases hJ.cases hu with ⟨t, ht, hfo⟩ | ⟨t, ht, hfo⟩ <;> refine hfo.height_pos ?_
    · obtain ⟨ht', hd⟩ := hv₁ t ht
      rw [hd, Prod.smul_snd, Prod.smul_snd, h₁.height_deriv hab le_rfl ht']
      simp only [outward, if_true, smul_eq_mul, mul_one, one_mul]
      linarith
    · obtain ⟨ht', hd⟩ := hv₂ t ht
      rw [hd, Prod.smul_snd, Prod.smul_snd, h₂.height_deriv hbe le_rfl ht']
      simp only [outward, if_true, smul_eq_mul, mul_one, one_mul]
      linarith
  have hfree : IsFree D (γ 0) := by
    rw [hJ.start.2]
    refine ShowsPath.isFree zero_le_one hp₁ (right_mem_Icc.2 zero_le_one) ?_
      (left_mem_Icc.2 zero_le_one)
    simpa using hf
  obtain ⟨δ, hδ, heq, -⟩ := exists_thread_of_path hγ hfree hrise
  have hends : (γ 0).2.2 = a ∧ (γ 1).2.2 = e := by
    rw [hJ.start.2, hJ.stop.2]
    simp [h₁.2 a (left_mem_Icc.2 hab.le), h₂.2 e (right_mem_Icc.2 hbe.le)]
  rw [hends.1, hends.2, uIcc_of_le (hab.trans hbe).le,
    show ((true : Bool) == c.2) = c.2 by simp] at hδ
  refine ⟨δ, hδ, fun z hz => ?_, fun z hz => ?_⟩
  · have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    obtain ⟨u, hu, eu⟩ := hJ.surj₁.superset (show (z - a) / (b - a) ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg (by linarith [hz.1]) (sub_pos.2 hab).le,
        (div_le_one (sub_pos.2 hab)).2 (by linarith [hz.2])⟩)
    have hfo := (hJ.follows₁ u hu).eq
    rw [eu, show a + (b - a) * ((z - a) / (b - a)) = z by field_simp; ring] at hfo
    rw [← hfo, ← heq u ⟨hu.1, hu.2.trans hJ.mem.2.le⟩, hfo, h₁.2 z hz]
  · have heb : e - b ≠ 0 := (sub_pos.2 hbe).ne'
    obtain ⟨u, hu, eu⟩ := hJ.surj₂.superset (show (z - b) / (e - b) ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg (by linarith [hz.1]) (sub_pos.2 hbe).le,
        (div_le_one (sub_pos.2 hbe)).2 (by linarith [hz.2])⟩)
    have hfo := (hJ.follows₂ u hu).eq
    rw [eu, show b + (e - b) * ((z - b) / (e - b)) = z by field_simp; ring] at hfo
    rw [← hfo, ← heq u ⟨hJ.mem.1.le.trans hu.1, hu.2⟩, hfo, h₂.2 z hz]

end FurtherProofs.Orbifold

end
