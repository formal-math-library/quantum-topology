/-
One of the two orders in which a slide splits into triangle moves is always free.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.TriangleSubdivision
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The order of the two triangle moves of a slide

A slide moves a vertex from `x` to `p`, and its two edges sweep the triangles on `x`, `p` and one
of the two neighbours `q₀`, `q₁`. The triangles may lie in one plane and overlap. Still one can
either insert `p` after `x` and then remove `x`, or insert it before `x` and then remove `x`,
each time across a triangle that the remaining edge does not meet, or along an edge.

## Main definitions

* `LowDimensionalTopology.Tower.CanInsert`, `LowDimensionalTopology.Tower.IsSweep`.

## Main results

* `LowDimensionalTopology.Tower.IsSweep.exists_order`.
-/

open Set LowDimensionalTopology.Moves

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertex `z` can be put between `x` and `y` although the segment from `w` to `x` is
present: it is on the edge, or the triangle is met by that segment at `x` only. -/
def CanInsert (x y z w : E) : Prop :=
  AffineIndependent ℝ ![x, y, z] ∧
      (∀ q ∈ segment ℝ w x, q ∈ convexHull ℝ ({x, y, z} : Set E) → q = x) ∨
    z ∈ openSegment ℝ x y

/-- While the point runs from `x` to `p`, the segments to `q₀` and `q₁` meet only at this point. -/
structure IsSweep (q₀ q₁ x p : E) : Prop where
  /-- The point moves. -/
  ne : x ≠ p
  /-- It does not pass through `q₀`. -/
  ne_left : ∀ τ ∈ Icc (0 : ℝ) 1, q₀ ≠ (1 - τ) • x + τ • p
  /-- It does not pass through `q₁`. -/
  ne_right : ∀ τ ∈ Icc (0 : ℝ) 1, q₁ ≠ (1 - τ) • x + τ • p
  /-- The two segments meet only at the point. -/
  meet : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ segment ℝ q₀ ((1 - τ) • x + τ • p),
    q ∈ segment ℝ q₁ ((1 - τ) • x + τ • p) → q = (1 - τ) • x + τ • p

theorem IsSweep.mirror {q₀ q₁ x p : E} (h : IsSweep q₀ q₁ x p) : IsSweep q₁ q₀ x p :=
  ⟨h.ne, h.ne_right, h.ne_left, fun τ hτ q h₁ h₂ => h.meet τ hτ q h₂ h₁⟩

theorem IsSweep.reverse {q₀ q₁ x p : E} (h : IsSweep q₀ q₁ x p) : IsSweep q₀ q₁ p x := by
  have e : ∀ τ : ℝ, (1 - τ) • p + τ • x = (1 - (1 - τ)) • x + (1 - τ) • p := fun τ => by module
  have hI : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → 1 - τ ∈ Icc (0 : ℝ) 1 := fun hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  exact ⟨h.ne.symm, fun τ hτ => e τ ▸ h.ne_left _ (hI hτ), fun τ hτ => e τ ▸ h.ne_right _ (hI hτ),
    fun τ hτ => e τ ▸ h.meet _ (hI hτ)⟩

private theorem affineIndependent_triple {x y z : E}
    (h : ∀ a b : ℝ, a • (y - x) + b • (z - x) = 0 → a = 0 ∧ b = 0) :
    AffineIndependent ℝ ![x, y, z] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp [Fin.sum_univ_two, finSuccAboveEquiv_apply] at hg
  obtain ⟨h1, h2⟩ := h (g 0) (g 1) hg
  intro i
  fin_cases i <;> assumption

private theorem coeff_eq_zero {x y z : E} (h : AffineIndependent ℝ ![x, y, z]) (a b : ℝ)
    (hab : a • (y - x) + b • (z - x) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨-, h1, h2⟩ := eq_of_weights h (a := -a - b) (b := a) (c := b) (a' := 0) (b' := 0)
    (c' := 0) (by ring) (by linear_combination (norm := module) hab)
  exact ⟨h1, h2⟩

private theorem exists_eq_smul {x y z : E} (h : ¬ AffineIndependent ℝ ![x, y, z]) (hxy : y ≠ x) :
    ∃ c : ℝ, z - x = c • (y - x) := by
  by_contra hne
  push Not at hne
  refine h (affineIndependent_triple fun a b hab => ?_)
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_smul, add_zero, smul_eq_zero, sub_eq_zero, hxy, or_false] at hab
    exact ⟨hab, rfl⟩
  · refine absurd ?_ (hne (-a / b))
    rw [div_eq_inv_mul, mul_smul, neg_smul, eq_neg_of_add_eq_zero_left hab, neg_neg,
      inv_smul_smul₀ hb]

private theorem smul_add_mem_segment {x q : E} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    x + t • (q - x) ∈ segment ℝ q x :=
  ⟨t, 1 - t, h₀, by linarith, by ring, by module⟩

namespace IsSweep

variable {q₀ q₁ x p : E}

private theorem ne_zero_left (h : IsSweep q₀ q₁ x p) : q₀ ≠ x := by
  simpa using h.ne_left 0 ⟨le_rfl, zero_le_one⟩

private theorem ne_zero_right (h : IsSweep q₀ q₁ x p) : q₁ ≠ x := by
  simpa using h.ne_right 0 ⟨le_rfl, zero_le_one⟩

private theorem no_overlap (h : IsSweep q₀ q₁ x p) {c : ℝ} (hc : 0 < c) :
    q₀ - x ≠ c • (q₁ - x) := by
  intro he
  set t := 1 / (1 + c) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
  have htc : t * c ≤ 1 := by rw [ht, div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
  have h1 : x + t • (q₀ - x) ∈ segment ℝ q₀ x := smul_add_mem_segment ht0.le ht1
  have h2 : x + t • (q₀ - x) ∈ segment ℝ q₁ x := by
    rw [he, smul_smul]; exact smul_add_mem_segment (by positivity) htc
  have := h.meet 0 ⟨le_rfl, zero_le_one⟩ (x + t • (q₀ - x)) (by simpa using h1) (by simpa using h2)
  simp [ht0.ne', sub_eq_zero, h.ne_zero_left] at this

private theorem not_between (h : IsSweep q₀ q₁ x p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β ≤ 1) : q₀ - x ≠ α • (q₁ - x) + β • (p - x) := by
  intro he
  rcases eq_or_lt_of_le hα with rfl | hα0
  · exact h.ne_left β ⟨hβ, by linarith⟩ (by linear_combination (norm := module) he)
  rcases eq_or_lt_of_le hβ with rfl | hβ0
  · exact h.no_overlap hα0 (by simpa using he)
  have hα1 : 0 < 1 - α := by linarith
  set τ := β / (1 - α) with hτ
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [hτ, div_le_one hα1]; linarith⟩
  have hmul : (1 - α) * τ = β := by rw [hτ]; field_simp
  refine h.ne_left τ hτI (h.meet τ hτI q₀ (left_mem_segment ℝ _ _) ?_)
  refine ⟨α, 1 - α, hα, hα1.le, by ring, ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, hmul]
  linear_combination (norm := module) -he

/-- If `p` cannot be inserted after `x`, it can be inserted before, and `x` can be removed
afterwards. -/
private theorem of_not_canInsert (h : IsSweep q₀ q₁ x p) (hn : ¬ CanInsert x q₁ p q₀) :
    CanInsert x q₀ p q₁ ∧ CanInsert p q₁ x q₀ := by
  simp only [CanInsert, not_or, not_and_or] at hn
  obtain ⟨hn, hseg⟩ := hn
  have hx0 := h.ne_zero_left
  have hx1 := h.ne_zero_right
  have hpx : p - x ≠ 0 := sub_ne_zero.2 h.ne.symm
  by_cases hi : AffineIndependent ℝ ![x, q₁, p]
  · obtain ⟨q, hq⟩ := not_forall.1 (hn.resolve_left (not_not_intro hi))
    simp only [Classical.not_imp] at hq
    obtain ⟨hq₀, hqT, hqne⟩ := hq
    obtain ⟨σ, σ', hσ, hσ', hσσ, rfl⟩ := hq₀
    obtain ⟨a, b, c, ha, hb, hc, habc, he⟩ := exists_weights_of_mem hqT
    have hσ0 : 0 < σ := by
      rcases hσ.eq_or_lt with hz | hpos
      · exact absurd (by rw [← hz, show σ' = 1 by linarith]; simp) hqne
      · exact hpos
    set α := b / σ with hα
    set β := c / σ with hβ
    have hα0 : 0 ≤ α := div_nonneg hb hσ
    have hβ0 : 0 ≤ β := div_nonneg hc hσ
    have hu : q₀ - x = α • (q₁ - x) + β • (p - x) := by
      have e : σ • (q₀ - x) = b • (q₁ - x) + c • (p - x) := by
        rw [show σ' = 1 - σ by linarith, show a = 1 - b - c by linarith] at he
        linear_combination (norm := module) he
      have e' := congrArg (fun v => σ⁻¹ • v) e
      simp only [inv_smul_smul₀ hσ0.ne', smul_add, smul_smul] at e'
      rw [hα, hβ, div_eq_inv_mul, div_eq_inv_mul]
      exact e'
    have hsum : 1 < α + β := lt_of_not_ge fun hle => h.not_between hα0 hβ0 hle hu
    constructor
    · rcases hα0.eq_or_lt with hα1 | hα1
      · have hβ1 : 1 < β := by rw [← hα1] at hsum; linarith
        rw [← hα1, zero_smul, zero_add] at hu
        refine .inr ⟨1 - 1 / β, 1 / β, ?_, by positivity, by ring, ?_⟩
        · rw [sub_pos, div_lt_one (by linarith)]; exact hβ1
        · have : (1 / β) • (q₀ - x) = p - x := by
            rw [hu, smul_smul, div_mul_cancel₀ _ (by linarith : β ≠ 0), one_smul]
          linear_combination (norm := module) this
      have hβne : β ≠ 0 := fun hz => h.no_overlap hα1 (by simpa [hz] using hu)
      refine .inl ⟨affineIndependent_triple fun A B hAB => ?_, fun q hq hqT' => ?_⟩
      · rw [hu] at hAB
        obtain ⟨e1, e2⟩ := coeff_eq_zero hi (A * α) (A * β + B)
          (by linear_combination (norm := module) hAB)
        have hA : A = 0 := (mul_eq_zero.1 e1).resolve_right hα1.ne'
        exact ⟨hA, by simpa [hA] using e2⟩
      obtain ⟨t, t', ht, -, htt, rfl⟩ := hq
      obtain ⟨a', b', c', -, hb', hc', habc', he'⟩ := exists_weights_of_mem hqT'
      rw [show t' = 1 - t by linarith, show a' = 1 - b' - c' by linarith] at he'
      have he'' : t • (q₁ - x) = b' • (q₀ - x) + c' • (p - x) := by
        linear_combination (norm := module) he'
      rw [hu] at he''
      obtain ⟨e1, e2⟩ := coeff_eq_zero hi (b' * α - t) (b' * β + c')
        (by linear_combination (norm := module) -he'')
      have hbz : b' = 0 := by
        have : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβne)
        nlinarith
      have ht0 : t = 0 := by rw [hbz] at e1; linarith
      simp [ht0, show t' = 1 by linarith]
    · refine .inl ⟨affineIndependent_triple fun A B hAB => ?_, fun q hq hqT' => ?_⟩
      · obtain ⟨e1, e2⟩ := coeff_eq_zero hi A (-A - B)
          (by linear_combination (norm := module) hAB)
        exact ⟨e1, by rw [e1] at e2; linarith⟩
      obtain ⟨t, t', ht, -, htt, rfl⟩ := hq
      obtain ⟨a', b', c', ha', hb', hc', habc', he'⟩ := exists_weights_of_mem hqT'
      rw [show t' = 1 - t by linarith, show c' = 1 - a' - b' by linarith] at he'
      have he'' : t • (q₀ - x) + (1 - t) • (p - x) = b' • (q₁ - x) + a' • (p - x) := by
        linear_combination (norm := module) he'
      rw [hu] at he''
      obtain ⟨e1, e2⟩ := coeff_eq_zero hi (t * α - b') (t * β + (1 - t) - a')
        (by linear_combination (norm := module) he'')
      have ht0 : t = 0 := by nlinarith
      simp [ht0, show t' = 1 by linarith]
  -- the triangle on `x`, `q₁` and `p` is degenerate
  obtain ⟨c, hc⟩ := exists_eq_smul hi hx1
  have hc0 : c ≠ 0 := fun hz => hpx (by simpa [hz] using hc)
  have hcneg : c < 0 := by
    by_contra hge
    have hpos : 0 < c := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hc0)
    rcases lt_or_ge c 1 with hlt | hge1
    · refine hseg ⟨1 - c, c, by linarith, hpos, by ring, ?_⟩
      linear_combination (norm := module) -hc
    · refine h.ne_right (1 / c) ⟨by positivity, by rw [div_le_one hpos]; exact hge1⟩ ?_
      have : (1 / c) • (p - x) = q₁ - x := by
        rw [hc, smul_smul, div_mul_cancel₀ _ hc0, one_smul]
      linear_combination (norm := module) -this
  refine ⟨?_, .inr ⟨1 / (1 - c), -c / (1 - c), div_pos one_pos (by linarith),
    div_pos (by linarith) (by linarith), by rw [← add_div, div_eq_one_iff_eq] <;> linarith,
    ?_⟩⟩
  swap
  · have hne : 1 - c ≠ 0 := by linarith
    rw [show p = x + c • (q₁ - x) by rw [← hc]; abel]
    match_scalars <;> field_simp <;> ring
  by_cases hi0 : AffineIndependent ℝ ![x, q₀, p]
  · refine .inl ⟨hi0, fun q hq hqT' => ?_⟩
    obtain ⟨t, t', ht, -, htt, rfl⟩ := hq
    obtain ⟨a', b', c', -, hb', hc', habc', he'⟩ := exists_weights_of_mem hqT'
    rw [show t' = 1 - t by linarith, show a' = 1 - b' - c' by linarith] at he'
    have he'' : (t / c) • (p - x) = b' • (q₀ - x) + c' • (p - x) := by
      rw [hc, smul_smul, div_mul_cancel₀ _ hc0, ← hc]
      linear_combination (norm := module) he'
    obtain ⟨-, e2⟩ := coeff_eq_zero hi0 b' (c' - t / c)
      (by linear_combination (norm := module) -he'')
    have : t / c ≤ 0 := div_nonpos_of_nonneg_of_nonpos ht hcneg.le
    have ht0 : t = 0 := by
      by_contra hne
      have := div_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm hne)) hcneg
      linarith
    simp [ht0, show t' = 1 by linarith]
  obtain ⟨d, hd⟩ := exists_eq_smul hi0 hx0
  have hd0 : d ≠ 0 := fun hz => hpx (by simpa [hz] using hd)
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · refine absurd ?_ (h.no_overlap (c := c / d) (div_pos_of_neg_of_neg hcneg hneg))
    rw [div_eq_inv_mul, mul_smul, ← hc, hd, inv_smul_smul₀ hd0]
  rcases lt_or_ge d 1 with hlt | hge
  · exact .inr ⟨1 - d, d, by linarith, hpos, by ring,
      by linear_combination (norm := module) -hd⟩
  · refine absurd ?_ (h.ne_left (1 / d) ⟨by positivity, by rw [div_le_one hpos]; exact hge⟩)
    have : (1 / d) • (p - x) = q₀ - x := by rw [hd, smul_smul, div_mul_cancel₀ _ hd0, one_smul]
    linear_combination (norm := module) -this

/-- **One of the two orders is free.** -/
theorem exists_order (h : IsSweep q₀ q₁ x p) :
    CanInsert x q₁ p q₀ ∧ CanInsert p q₀ x q₁ ∨ CanInsert x q₀ p q₁ ∧ CanInsert p q₁ x q₀ := by
  by_cases h1 : CanInsert x q₁ p q₀
  · by_cases h2 : CanInsert p q₀ x q₁
    · exact .inl ⟨h1, h2⟩
    · exact .inr (h.reverse.mirror.of_not_canInsert h2).symm
  · exact .inr (h.of_not_canInsert h1)

end IsSweep

end LowDimensionalTopology.Tower
