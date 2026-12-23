/-
Diffeomorphisms of the circle with given values at finitely many points.
-/
import Canon.Lemmas.Analysis.PeriodizeWindow
import Canon.Lemmas.Bordism.AttachingExtension
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Diffeomorphisms of the circle through given points

Two finite sets of points of the circle with the same number of elements, each listed in the
cyclic order of the circle, are carried to each other by an orientation-preserving diffeomorphism
of the circle.

## Main results

* `Checks.ChordPicture.exists_diffeomorph_through`: the diffeomorphism.
-/

open scoped ContDiff Manifold

namespace Checks.ChordPicture

/-- A smooth function of the line with positive derivative takes given increasing values at
finitely many points. -/
theorem exists_increasing_through : ∀ {n : ℕ} {a b : Fin n → ℝ}, StrictMono a → StrictMono b →
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t, 0 < deriv v t) ∧ ∀ i, v (a i) = b i
  | 0, _, _, _, _ => ⟨id, contDiff_id, fun t => by simp, fun i => i.elim0⟩
  | 1, a, b, _, _ => ⟨fun t => t + (b 0 - a 0), by fun_prop, fun t => by simp, fun i => by
      rw [Subsingleton.elim i 0]
      ring⟩
  | n + 2, a, b, ha, hb => by
    obtain ⟨v, hv, hv', hval⟩ := exists_increasing_through
      (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc)
      (ha.comp (Fin.strictMono_castSucc)) (hb.comp (Fin.strictMono_castSucc))
    have hlt : (Fin.last n).castSucc < Fin.last (n + 1) := Fin.castSucc_lt_last _
    obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue hv
      (g := fun t => t + (b (Fin.last (n + 1)) - a (Fin.last (n + 1)))) (by fun_prop) hv'
      (fun t => by simp) (ha hlt) (by
        have h1 := hval (Fin.last n)
        simp only [Function.comp_apply] at h1
        have h2 := hb hlt
        linarith)
    refine ⟨h, hh, hh', fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [hr _ le_rfl]
      ring
    | cast i =>
      exact (hl _ (ha.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)))).trans (hval i)

/-- **Diffeomorphisms of the circle through given points.** Two lists of `n` points of the circle,
each met in this order on one trip round the circle, are carried to each other by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_through {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) (ha' : ∀ i j, a i < a j + 2 * Real.pi)
    (hb' : ∀ i j, b i < b j + 2 * Real.pi) :
    ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧
      ∀ i, φ (Circle.exp (a i)) = Circle.exp (b i) := by
  obtain _ | n := n
  · exact ⟨Diffeomorph.refl (𝓡 1) Circle ∞,
      Surface.circleOrientation.preserves_diffeomorph_refl, fun i => i.elim0⟩
  have hpi := Real.pi_pos
  -- a turn that starts between the last and the first point, for both lists
  obtain ⟨v, hv, hv', hval⟩ := exists_increasing_through ha hb
  set l := Fin.last n
  obtain ⟨δ, hδ, hδa, hδb, hδπ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < a 0 + 2 * Real.pi - a l ∧
      2 * δ < b 0 + 2 * Real.pi - b l ∧ δ < Real.pi := by
    have h1 := ha' l 0
    have h2 := hb' l 0
    have h3 : 0 < min (min (a 0 + 2 * Real.pi - a l) (b 0 + 2 * Real.pi - b l)) Real.pi :=
      lt_min (lt_min (by linarith) (by linarith)) hpi
    refine ⟨_, half_pos (half_pos h3), ?_, ?_, ?_⟩
    · linarith [(min_le_left _ Real.pi).trans
        (min_le_left (a 0 + 2 * Real.pi - a l) (b 0 + 2 * Real.pi - b l))]
    · linarith [(min_le_left _ Real.pi).trans
        (min_le_right (a 0 + 2 * Real.pi - a l) (b 0 + 2 * Real.pi - b l))]
    · linarith [min_le_right (min (a 0 + 2 * Real.pi - a l) (b 0 + 2 * Real.pi - b l)) Real.pi]
  set p := (a l - 2 * Real.pi + a 0) / 2 with hp
  set q := (b l - 2 * Real.pi + b 0) / 2 with hq
  obtain ⟨h₁, hh₁, hh₁', hl₁, hr₁⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun t => t + (q - p)) (a := p + δ) (b := a 0) (by fun_prop) hv (fun t => by simp) hv'
    (by rw [hp]; linarith) (by rw [hval, hq]; linarith)
  obtain ⟨h₂, hh₂, hh₂', hl₂, hr₂⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (g := fun t => t + (q - p)) (a := a l) (b := p + 2 * Real.pi - δ) hh₁ (by fun_prop) hh₁'
    (fun t => by simp) (by rw [hp]; linarith) (by
      rw [hr₁ _ (ha.monotone (Fin.zero_le l)), hval, hq]
      linarith)
  have hpal : p + δ ≤ a l := (show p + δ ≤ a 0 by rw [hp]; linarith).trans
    (ha.monotone (Fin.zero_le l))
  obtain ⟨B, hB, hper, hBeq⟩ := Analysis.exists_periodic_eq_window
    (B₀ := fun _ t => h₂ t - (t + (q - p))) (s₀ := p + Real.pi) (r := Real.pi - δ)
    (by fun_prop) (by linarith) fun _ t ht => by
      rcases le_abs.1 ht with h | h
      · rw [hr₂ t (by linarith)]
        ring
      · rw [hl₂ t (by linarith), hl₁ t (by linarith)]
        ring
  have hBs : ContDiff ℝ ∞ (B 0) := hB.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  set G : ℝ → ℝ := fun t => t + (q - p) + B 0 t with hG
  have hGs : ContDiff ℝ ∞ G := by fun_prop
  have hGw : ∀ t ∈ Set.Icc p (p + 2 * Real.pi), G t = h₂ t := fun t ht => by
    rw [hG]
    simp only
    rw [hBeq 0 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    ring
  have hGper : ∀ t, G (t + 2 * Real.pi) = G t + 2 * Real.pi := fun t => by
    have := hper 0 t
    simp only [hG]
    linarith
  have hGpos : ∀ t, 0 < deriv G t := by
    intro t
    set z : ℤ := round ((t - (p + Real.pi)) / (2 * Real.pi))
    have hz := Analysis.abs_sub_two_pi_mul_round_sub_le t (p + Real.pi)
    set s := t - 2 * Real.pi * z with hs
    have hsI : s ∈ Set.Icc p (p + 2 * Real.pi) := by
      have := abs_le.1 hz
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have e1 : G = fun x => G (x - 2 * Real.pi * z) + 2 * Real.pi * z := by
      funext x
      have h1 := Circle.add_int_mul_of_add_two_pi hGper (x - 2 * Real.pi * z) z
      rw [show x - 2 * Real.pi * z + z * (2 * Real.pi) = x by ring] at h1
      rw [h1]
      ring
    have e2 : deriv G t = deriv G s := by
      conv_lhs => rw [e1]
      rw [deriv_add_const, deriv_comp_sub_const]
    have hu : UniqueDiffWithinAt ℝ (Set.Icc p (p + 2 * Real.pi)) s :=
      uniqueDiffOn_Icc (by linarith) s hsI
    have h3 : HasDerivWithinAt G (deriv h₂ s) (Set.Icc p (p + 2 * Real.pi)) s :=
      ((hh₂.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt).congr
        (fun x hx => hGw x hx) (hGw s hsI)
    rw [e2, hu.eq_deriv _ (hGs.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt h3]
    exact hh₂' s
  obtain ⟨φ, hφ, hφe⟩ := Circle.exists_diffeomorph_of_lift hGs hGpos hGper
  refine ⟨φ, hφ, fun i => ?_⟩
  have h0 : a 0 ≤ a i := ha.monotone (Fin.zero_le i)
  have hi : a i ≤ a l := ha.monotone (Fin.le_last i)
  rw [hφe, hGw _ ⟨by linarith, by linarith⟩, hl₂ _ hi, hr₁ _ h0, hval]

end Checks.ChordPicture
