/-
Extensions, inverses and squeezes of smooth functions of the line.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.Manifold.GermExtension

/-!
# Squeezing the column towards the square

A smooth increasing function of the line that is affine on the segment of the upright square and
takes the segment of the column next to the unit interval gives the squeeze of an embedded
column.  Smooth maps given near a compact set are extended to the whole space, and a function
increasing on a segment has a smooth increasing inverse there that is defined everywhere.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_extension`: a smooth map extended.
* `FieldTheoryResults.Orbifold.Germs.exists_inverse_on`: the inverse of a function increasing on a segment.
* `FieldTheoryResults.Orbifold.Germs.exists_squeeze`: the squeeze.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

/-- A map smooth on an open set agrees near a compact subset with a smooth map. -/
theorem exists_extension {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U A : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ᶠ x in 𝓝ˢ A, g x = f x := by
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hA hU hAU
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hm => hx (hKU hm)] with y hy
      simp [hχ0 y hy]
  · filter_upwards [hχ1] with x hx
    simp [hx]

/-- A smooth function increasing on a segment has there an inverse that is smooth and increasing
on the whole line. -/
theorem exists_inverse_on {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f) (hab : a ≤ b)
    (hf' : ∀ x ∈ Icc a b, 0 < deriv f x) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y, 0 < deriv φ y) ∧ ∀ x ∈ Icc a b, φ (f x) = x := by
  obtain ⟨O, hO, hsub, hpos⟩ : ∃ O, IsOpen O ∧ Icc a b ⊆ O ∧ ∀ x ∈ O, 0 < deriv f x :=
    ⟨_, isOpen_lt continuous_const (hf.continuous_deriv (by simp)), hf', fun _ h => h⟩
  obtain ⟨η, hη, hηO⟩ := isCompact_Icc.exists_thickening_subset_open hO hsub
  have hI : Ioo (a - η) (b + η) ⊆ O := fun x hx => hηO (Metric.mem_thickening_iff.2 <| by
    rcases lt_or_ge x a with h | h
    · exact ⟨a, left_mem_Icc.2 hab, by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hx.1]⟩
    rcases le_or_gt x b with h' | h'
    · exact ⟨x, ⟨h, h'⟩, by simpa using hη⟩
    · exact ⟨b, right_mem_Icc.2 hab, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]⟩)
  obtain ⟨F, hF, hF', hFf⟩ := Real.exists_increasing_extend hf.contDiffOn
    (fun x hx => hpos x (hI hx)) (show a - η < a by linarith) hab (show b < b + η by linarith)
  have hlow : ∀ t, 0 < deriv (fun x => x + (F (a - 1) - 1 - (a - 2))) t := fun t => by simp
  obtain ⟨F₁, hF₁, hF₁', hF₁l, hF₁r⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun x => x + (F (a - 1) - 1 - (a - 2))) (contDiff_id.add contDiff_const) hF hlow hF'
    (show a - 2 < a - 1 by linarith) (by show a - 2 + _ < _; linarith)
  have hhigh : ∀ t, 0 < deriv (fun x => x + (F₁ (b + 1) + 1 - (b + 2))) t := fun t => by simp
  obtain ⟨F₂, hF₂, hF₂', hF₂l, hF₂r⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (g := fun x => x + (F₁ (b + 1) + 1 - (b + 2))) hF₁ (contDiff_id.add contDiff_const) hF₁' hhigh
    (show b + 1 < b + 2 by linarith) (by show _ < b + 2 + _; linarith)
  have htop : Tendsto F₂ atTop atTop :=
    (tendsto_atTop_add_const_right atTop (F₁ (b + 1) + 1 - (b + 2)) tendsto_id).congr'
      ((eventually_ge_atTop (b + 2)).mono fun x hx => (hF₂r x hx).symm)
  have hbot : Tendsto F₂ atBot atBot :=
    (tendsto_atBot_add_const_right atBot (F (a - 1) - 1 - (a - 2)) tendsto_id).congr'
      ((eventually_le_atBot (a - 2)).mono fun x hx =>
        ((hF₂l x (by linarith)).trans (hF₁l x hx)).symm)
  obtain ⟨φ, hφ, hφ', hl, -⟩ := RescalingAdjust.exists_inverse hF₂ hF₂' hbot htop
  refine ⟨φ, hφ, hφ', fun x hx => ?_⟩
  rw [← hFf x hx, ← hF₁r x (by linarith [hx.1]), ← hF₂l x (by linarith [hx.2]), hl]

/-- **The squeeze**: increasing, affine on the segment of the upright square, and taking the
segment of the column to the unit interval enlarged by `ε / 2`. -/
theorem exists_squeeze {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      (∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), g x = 2 * x - 1 / 2) ∧ g (-1) = -(ε / 2) ∧
      g 2 = 1 + ε / 2 := by
  have hd : ∀ m c t : ℝ, deriv (fun x : ℝ => m * x + c) t = m := fun m c t => by simp
  obtain ⟨h₁, hh₁, hh₁', h₁l, h₁r⟩ := Real.exists_increasing_join
    (f := fun x => ε / 16 * x + (ε / 16 - ε / 2)) (g := fun x => 2 * x + -(1 / 2))
    (p := -2) (q := 1) (p' := 0) (q' := 3) (a₀ := -1) (a := 1 / 4 - ε / 8) (b := 1 / 4 - ε / 16)
    (b₀ := 2) (by fun_prop) (fun t _ => by rw [hd]; positivity) (by fun_prop)
    (fun t _ => by rw [hd]; norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num)
    (by nlinarith [mul_pos hε hε])
  obtain ⟨h₂, hh₂, hh₂', h₂l, h₂r⟩ := Real.exists_increasing_join
    (f := h₁) (g := fun x => ε / 16 * x + (1 + ε / 2 - ε / 8))
    (p := -2) (q := 1) (p' := 0) (q' := 3) (a₀ := -1) (a := 3 / 4) (b := 7 / 8)
    (b₀ := 2) hh₁.contDiffOn (fun t _ => hh₁' t) (by fun_prop)
    (fun t _ => by rw [hd]; positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [h₁r _ ⟨by linarith, by norm_num⟩]; linarith)
  refine ⟨h₂, hh₂, hh₂', fun x hx => ?_, ?_, ?_⟩
  · rw [h₂l x ⟨by linarith [hx.1], hx.2⟩, h₁r x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  · rw [h₂l _ ⟨le_rfl, by norm_num⟩, h₁l _ ⟨le_rfl, by linarith⟩]
    ring
  · rw [h₂r _ ⟨by norm_num, le_rfl⟩]
    ring

end FieldTheoryResults.Orbifold.Germs

end
