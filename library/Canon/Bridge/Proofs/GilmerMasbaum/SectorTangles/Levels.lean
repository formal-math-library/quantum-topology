/-
Levels of the strip which extend given levels of a window to the collars of the cylinder.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Pictures
import Canon.Lemmas.Analysis.IncreasingExtend

/-!
# The levels of the strip

A decreasing function with values inside `(0, 1)` on the levels from `-22` to `22` extends to
levels of the strip which are the profiles of the collars of the cylinder near the edges.

## Main results

* `GilmerMasbaum.exists_isPictureLevels`
-/

noncomputable section

open Set
open scoped ContDiff

namespace GilmerMasbaum

/-- **Levels of the strip through a window.** -/
theorem exists_isPictureLevels {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτd : ∀ v, deriv τ v < 0)
    (hτI : ∀ v, τ v ∈ Ioo (0 : ℝ) 1) :
    ∃ θ, IsPictureLevels θ 1 ∧ ∀ v ∈ Icc (-22 : ℝ) 22, θ v = τ v := by
  -- upside down the levels increase
  obtain ⟨δ, hδ, hδ4, hδl, hδu⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ < τ 22 ∧ δ < 1 - τ (-22) :=
    ⟨min (1 / 4) (min (τ 22) (1 - τ (-22))) / 2, by
      have := (hτI 22).1; have := (hτI (-22)).2
      have h : 0 < min (1 / 4 : ℝ) (min (τ 22) (1 - τ (-22))) :=
        lt_min (by norm_num) (lt_min (by linarith) (by linarith))
      linarith, by
      have := min_le_left (1 / 4 : ℝ) (min (τ 22) (1 - τ (-22)))
      linarith, by
      have := (hτI 22).1
      have := (min_le_right (1 / 4 : ℝ) (min (τ 22) (1 - τ (-22)))).trans (min_le_left _ _)
      linarith, by
      have := (hτI (-22)).2
      have := (min_le_right (1 / 4 : ℝ) (min (τ 22) (1 - τ (-22)))).trans (min_le_right _ _)
      linarith⟩
  have hp : ∀ t : ℝ, -(1 / 2) < t → HasDerivAt BordismB.collarProfile (1 / (1 + 2 * t) ^ 2) t :=
    fun t ht => by
      have hne : 1 + 2 * t ≠ 0 := by linarith
      refine ((hasDerivAt_id t).div (((hasDerivAt_id t).const_mul 2).const_add 1)
        hne).congr_deriv ?_
      simp only [id_eq]
      ring
  have hple : BordismB.collarProfile δ ≤ δ := by
    rw [BordismB.collarProfile, div_le_iff₀ (by linarith)]
    nlinarith
  have hps : ContDiffOn ℝ ∞ BordismB.collarProfile (Ioi (-(1 / 2) : ℝ)) := fun t ht =>
    (ContDiffAt.div contDiffAt_id (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
      (by simp only [mem_Ioi] at ht; linarith)).contDiffWithinAt
  have hτn : ∀ x, deriv (fun x => τ (-x)) x = -deriv τ (-x) := fun x => deriv_comp_neg τ x
  obtain ⟨h₁, hh₁, hh₁', hbot, hmid⟩ := Real.exists_increasing_join
    (f := fun x => BordismB.collarProfile (x + 24)) (g := fun x => τ (-x)) (p := -24 - 1 / 4)
    (q := -23) (p' := -23) (q' := 23) (a₀ := -24) (a := -24 + δ) (b := -22) (b₀ := 22)
    (hps.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx => by
      simp only [mem_Ioi]; linarith [hx.1])
    (fun x hx => by
      rw [deriv_comp_add_const, (hp _ (by linarith [hx.1])).deriv]
      have : 0 < 1 + 2 * (x + 24) := by linarith [hx.1]
      positivity)
    (hτ.comp contDiff_neg).contDiffOn (fun x _ => by rw [hτn]; linarith [hτd (-x)])
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by
      show BordismB.collarProfile (-24 + δ + 24) < τ (- -22)
      rw [show (-24 : ℝ) + δ + 24 = δ by ring, neg_neg]
      linarith)
  obtain ⟨h, hh, hh', hlow, htop⟩ := Real.exists_increasing_join (f := h₁)
    (g := fun x => 1 - BordismB.collarProfile (24 - x)) (p := -25) (q := 23) (p' := 23)
    (q' := 24 + 1 / 4) (a₀ := -24) (a := 22) (b := 24 - δ) (b₀ := 24) hh₁.contDiffOn
    (fun x _ => hh₁' x)
    (contDiffOn_const.sub (hps.comp (contDiff_const.sub contDiff_id).contDiffOn fun x hx => by
      simp only [mem_Ioi]; linarith [hx.2]))
    (fun x hx => by
      have h0 : 0 < 1 + 2 * (24 - x) := by linarith [hx.2]
      have hd : HasDerivAt (fun y : ℝ => 1 - BordismB.collarProfile (24 - y))
          (-(1 / (1 + 2 * (24 - x)) ^ 2 * -1)) x :=
        (((hp (24 - x) (by linarith [hx.2])).comp x ((hasDerivAt_id x).const_sub 24)).const_sub 1 :)
      rw [hd.deriv]
      simp only [mul_neg, mul_one, neg_neg]
      positivity)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by
      show h₁ 22 < 1 - BordismB.collarProfile (24 - (24 - δ))
      rw [hmid 22 ⟨by norm_num, le_rfl⟩, sub_sub_cancel]
      linarith)
  refine ⟨fun v => h (-v), ⟨hh.comp contDiff_neg, fun v _ => ?_, one_pos, δ, hδ, fun s hs => ?_⟩,
    fun v hv => ?_⟩
  · rw [deriv_comp_neg h v]
    linarith [hh' (-v)]
  · refine ⟨?_, ?_⟩
    · show h (-(-24 + s)) = _
      rw [htop _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, one_mul]
      congr 2
      ring
    · show h (-(24 - s)) = _
      rw [hlow _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hbot _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, one_mul]
      congr 1
      ring
  · show h (-v) = τ v
    rw [hlow _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      hmid _ ⟨by linarith [hv.2], by linarith [hv.1]⟩, neg_neg]

end GilmerMasbaum

end
