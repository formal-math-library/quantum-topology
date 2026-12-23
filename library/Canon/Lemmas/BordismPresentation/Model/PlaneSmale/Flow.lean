/-
The flows of a family of plane fields which are horizontal off a compact set.
-/
import Canon.Lemmas.Analysis.BoundedFlow

/-!
# Flows of families of plane fields

A smooth family of fields on the plane which are equal to `1` off a square, and everywhere for
parameters off a compact set, is one field on `ℝ × ℂ` that is constant off a compact set, hence
bounded and Lipschitz.  Its flow keeps the parameter and so is a smooth family of flows.

## Main results

* `BordismPresentation.PlaneSmale.exists_familyFlow`: the flows, with uniqueness on intervals.
-/

open Set Function
open scoped ContDiff NNReal

noncomputable section

namespace BordismPresentation.PlaneSmale

/-- **The flows of a family of fields horizontal off a compact set.** -/
theorem exists_familyFlow {W : ℝ → ℂ → ℂ} (hW : ContDiff ℝ ∞ fun p : ℝ × ℂ => W p.1 p.2)
    {P : Set ℝ} (hP : IsCompact P) {R : ℝ}
    (hout : ∀ s z, s ∉ P ∨ R ≤ |z.re| ∨ R ≤ |z.im| → W s z = 1) :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => Φ p.1 p.2.1 p.2.2) ∧
      (∀ s z, Φ s 0 z = z) ∧ (∀ s t u z, Φ s (t + u) z = Φ s t (Φ s u z)) ∧
      (∀ s t z, HasDerivAt (fun u => Φ s u z) (W s (Φ s t z)) t) ∧
      ∀ s (γ : ℝ → ℂ) (a b : ℝ), (∀ t ∈ uIcc a b, HasDerivAt γ (W s (γ t)) t) →
        γ b = Φ s (b - a) (γ a) := by
  set U : ℝ × ℂ → ℝ × ℂ := fun p => (0, W p.1 p.2) with hUdef
  set D : ℝ × ℂ → ℝ × ℂ := fun p => (0, W p.1 p.2 - 1) with hDdef
  have hD : ContDiff ℝ ∞ D := contDiff_const.prodMk (hW.sub contDiff_const)
  have hU : ContDiff ℝ ∞ U := contDiff_const.prodMk hW
  have hsupp : HasCompactSupport D :=
    HasCompactSupport.intro (hP.prod ((isCompact_Icc (a := -R) (b := R)).reProdIm
      (isCompact_Icc (a := -R) (b := R)))) fun p hp => by
      simp only [mem_prod, Complex.mem_reProdIm, mem_Icc, ← abs_le, not_and_or, not_le] at hp
      simp [D, hout p.1 p.2 (hp.imp_right (Or.imp le_of_lt le_of_lt))]
  obtain ⟨K, C, hK, hC⟩ :=
    SmoothFlow.exists_lipschitzWith_bound (hD.of_le (by simp)) hsupp
  have hUD : ∀ p, U p = D p + (0, 1) := fun p => by simp [U, D]
  have hKU : LipschitzWith K U := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hUD, hUD, dist_add_right]
    exact hK.dist_le_mul x y
  have hCU : ∀ p, ‖U p‖ ≤ ((C + 1 : ℝ≥0) : ℝ) := fun p => by
    rw [hUD, NNReal.coe_add, NNReal.coe_one]
    refine (norm_add_le _ _).trans (add_le_add (hC p) ?_)
    simp
  obtain ⟨Θ, hΘ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hU hKU hCU
  have hfst : ∀ p t, (Θ t p).1 = p.1 := fun p t => by
    have hder : ∀ u, HasDerivAt (fun u => (Θ u p).1) 0 u := fun u => (hd u p).fst
    have := is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt)
      (fun u => (hder u).deriv) t 0
    rw [this, h0]
  have hpair : ∀ p t, Θ t p = (p.1, (Θ t p).2) := fun p t => Prod.ext (hfst p t) rfl
  set Φ : ℝ → ℝ → ℂ → ℂ := fun s t z => (Θ t (s, z)).2 with hΦdef
  have hgroup : ∀ s t u z, Φ s (t + u) z = Φ s t (Φ s u z) := fun s t u z => by
    change (Θ (t + u) (s, z)).2 = (Θ t (s, (Θ u (s, z)).2)).2
    rw [hadd, hpair (s, z) u]
  refine ⟨Φ, ?_, fun s z => by simp [Φ, h0], hgroup, fun s t z => ?_, fun s γ a b hγ => ?_⟩
  · exact (hΘ.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).snd
  · have := (hd t (s, z)).snd
    rwa [hpair (s, z) t] at this
  · have hle : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, HasDerivAt γ (W s (γ t)) t) →
        γ b = Φ s (b - a) (γ a) := fun a b hab hγ => by
      have hsol : ∀ t, HasDerivAt (fun t => Θ (t - a) (s, γ a)) (U (Θ (t - a) (s, γ a))) t :=
        fun t => (hd (t - a) _).comp_sub_const t a
      have key := ODE_solution_unique (v := fun _ => U) (f := fun t => ((s, γ t) : ℝ × ℂ))
        (g := fun t => Θ (t - a) (s, γ a)) (a := a) (b := b) (fun _ => hKU)
        (fun t ht => (continuousWithinAt_const.prodMk (hγ t ht).continuousAt.continuousWithinAt))
        (fun t ht =>
          ((hasDerivAt_const t s).prodMk (hγ t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (fun t _ => (hsol t).continuousAt.continuousWithinAt)
        (fun t _ => (hsol t).hasDerivWithinAt) (by simp [h0]) (right_mem_Icc.2 hab)
      exact congrArg Prod.snd key
    rcases le_total a b with hab | hab
    · exact hle a b hab fun t ht => hγ t (Icc_subset_uIcc ht)
    · rw [hle b a hab fun t ht => hγ t (Icc_subset_uIcc' ht), ← hgroup,
        sub_add_sub_cancel, sub_self]
      simp [Φ, h0]

end BordismPresentation.PlaneSmale

end
