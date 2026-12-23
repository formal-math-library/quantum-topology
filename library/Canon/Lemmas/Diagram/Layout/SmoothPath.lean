/-
Smooth paths in a set, and splicing two curves by one.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth paths in a set

A path that rests before the time `0` and after the time `1` may be smooth and still turn a
corner.  Two curves are spliced through such a path into one smooth curve.

## Main definitions and results

* `Diagram.Layout.SmoothlyJoinedIn`: joined by a resting smooth path in the set.
* `Diagram.Layout.exists_splice`: the spliced curve.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth path in `S`, at rest before `0` and after `1`, leads from `x` to `y`. -/
def SmoothlyJoinedIn (S : Set E) (x y : E) : Prop :=
  ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ t, t ≤ 0 → γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧ ∀ t, γ t ∈ S

variable {S : Set E} {x y w : E}

/-- A point of a set is smoothly joined to itself in it. -/
theorem SmoothlyJoinedIn.refl (h : x ∈ S) : SmoothlyJoinedIn S x x :=
  ⟨fun _ => x, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => h⟩

/-- Smooth joining in a set is symmetric. -/
theorem SmoothlyJoinedIn.symm (h : SmoothlyJoinedIn S x y) : SmoothlyJoinedIn S y x := by
  obtain ⟨γ, hγ, h0, h1, hS⟩ := h
  exact ⟨fun t => γ (1 - t), hγ.comp (contDiff_const.sub contDiff_id),
    fun t ht => h1 _ (by linarith), fun t ht => h0 _ (sub_nonpos.2 ht), fun t => hS _⟩

/-- Smooth joining in a set is transitive. -/
theorem SmoothlyJoinedIn.trans (h : SmoothlyJoinedIn S x y) (h' : SmoothlyJoinedIn S y w) :
    SmoothlyJoinedIn S x w := by
  classical
  obtain ⟨γ, hγ, h0, h1, hS⟩ := h
  obtain ⟨δ, hδ, k0, k1, kS⟩ := h'
  refine ⟨fun t => if t < 1 / 2 then γ (3 * t) else δ (3 * t - 2), ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · refine (hγ.comp ((contDiff_const (c := (3 : ℝ))).mul contDiff_id)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with s hs using if_pos hs
    · refine (contDiffAt_const (c := y)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (1 / 3 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 2 / 3 by norm_num)] with s hs
      split_ifs
      · exact h1 _ (by linarith [hs.1])
      · exact k0 _ (by linarith [hs.2])
    · refine (hδ.comp (((contDiff_const (c := (3 : ℝ))).mul contDiff_id).sub
        (contDiff_const (c := (2 : ℝ))))).contDiffAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs using if_neg (not_lt.2 hs.le)
  · simp only []
    rw [if_pos (ht.trans_lt (by norm_num)), h0 _ (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht)]
  · simp only []
    rw [if_neg ((le_trans (by norm_num) ht).not_gt), k1 _ (by linarith)]
  · simp only []
    split_ifs
    · exact hS _
    · exact kS _

/-- A piece of a smooth curve in the set joins its ends. -/
theorem smoothlyJoinedIn_of_curve {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (u v : ℝ)
    (h : ∀ t ∈ uIcc u v, f t ∈ S) : SmoothlyJoinedIn S (f u) (f v) := by
  refine ⟨fun t => f (u + Real.smoothTransition t * (v - u)),
    hf.comp (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)),
    fun t ht => ?_, fun t ht => ?_, fun t => h _ ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos ht]
  · simp [Real.smoothTransition.one_of_one_le ht]
  · have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    rw [mem_uIcc]
    rcases le_total u v with huv | huv
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- A segment in the set joins its ends. -/
theorem smoothlyJoinedIn_of_segment (h : segment ℝ x y ⊆ S) : SmoothlyJoinedIn S x y := by
  have := smoothlyJoinedIn_of_curve (S := S) (f := fun t : ℝ => (1 - t) • x + t • y)
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const))
    0 1 (fun t ht => h ⟨1 - t, t, ?_, ?_, sub_add_cancel _ _, rfl⟩)
  · simpa using this
  all_goals
    rw [uIcc_of_le zero_le_one] at ht
    linarith [ht.1, ht.2]

/-- **Splicing.**  Two curves joined between `u` and `v` by a path in `S` give one smooth curve
that follows the first up to `u` and the second from `v` on, and in between stays in `S`. -/
theorem exists_splice {f g : ℝ → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {u v : ℝ}
    (huv : u < v) (hfS : ∀ t ∈ Icc u v, f t ∈ S) (hgS : ∀ t ∈ Icc u v, g t ∈ S)
    (h : SmoothlyJoinedIn S (f v) (g u)) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ (∀ t, t ≤ u → c t = f t) ∧ (∀ t, v ≤ t → c t = g t) ∧
      ∀ t ∈ Icc u v, c t ∈ S := by
  classical
  obtain ⟨γ, hγ, h0, h1, hS⟩ := h
  set δ : ℝ := (v - u) / 5 with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 huv) (by norm_num)
  set σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - u - δ / 4) / (δ / 2)) with hσ
  set τ : ℝ → ℝ := fun t => Real.smoothTransition ((t - v + 3 * δ / 4) / (δ / 2)) with hτ
  have hσs : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)
  set φ : ℝ → ℝ := fun t => (1 - σ t) * t + σ t * v with hφ
  set ψ : ℝ → ℝ := fun t => (1 - τ t) * u + τ t * t with hψ
  have hφs : ContDiff ℝ ∞ φ :=
    ((contDiff_const (c := (1 : ℝ))).sub hσs).mul contDiff_id |>.add
      (hσs.mul (contDiff_const (c := v)))
  have hψs : ContDiff ℝ ∞ ψ :=
    (((contDiff_const (c := (1 : ℝ))).sub hτs).mul (contDiff_const (c := u))).add
      (hτs.mul contDiff_id)
  have hks : ContDiff ℝ ∞ fun t : ℝ => (t - u - 2 * δ) / δ :=
    ((contDiff_id.sub (contDiff_const (c := u))).sub (contDiff_const (c := 2 * δ))).div_const δ
  refine ⟨fun t => if t < u + δ then f (φ t) else if t < v - δ then
    γ ((t - u - 2 * δ) / δ) else g (ψ t), ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hv : v = u + 5 * δ := by rw [hδ]; ring
    have hφ1 : ∀ t, u + 3 * δ / 4 ≤ t → φ t = v := fun t ht => by
      simp [hφ, hσ, Real.smoothTransition.one_of_one_le
        ((one_le_div (half_pos hδ0)).2 (by linarith : δ / 2 ≤ t - u - δ / 4))]
    have hψ0 : ∀ t, t ≤ v - 3 * δ / 4 → ψ t = u := fun t ht => by
      simp [hψ, hτ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : t - v + 3 * δ / 4 ≤ 0) (half_pos hδ0).le)]
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_trichotomy t (u + δ) with ht | rfl | ht
    · refine (hf.comp hφs).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with s hs using if_pos hs
    · refine (contDiffAt_const (c := f v)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show u + 3 * δ / 4 < u + δ by linarith)
        (show u + δ < u + 2 * δ by linarith)] with s hs
      split_ifs with h1' h2'
      · rw [hφ1 s hs.1.le]
      · exact h0 _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (sub_le_iff_le_add'.2 hs.2.le))
          hδ0.le)
      · exact absurd (show s < v - δ by linarith [hs.2]) h2'
    · rcases lt_trichotomy t (v - δ) with ht' | rfl | ht'
      · refine (hγ.comp hks).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht ht'] with s hs
        rw [if_neg (not_lt.2 hs.1.le), if_pos hs.2]
        rfl
      · refine (contDiffAt_const (c := g u)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (show v - 2 * δ < v - δ from sub_lt_sub_left
            (lt_mul_of_one_lt_left hδ0 one_lt_two) _)
          (show v - δ < v - 3 * δ / 4 by linarith)] with s hs
        split_ifs with h1' h2'
        · linarith [hs.1]
        · exact h1 _ ((one_le_div hδ0).2 (by linarith [hs.1]))
        · rw [hψ0 s hs.2.le]
      · refine (hg.comp hψs).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht'] with s hs
        rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 hs.le)]
        rfl
  · simp only []
    rw [if_pos (lt_add_of_le_of_pos ht hδ0)]
    simp [hφ, hσ, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : t - u - δ / 4 ≤ 0) (half_pos hδ0).le)]
  · simp only []
    rw [if_neg (by linarith [show v = u + 5 * δ by rw [hδ]; ring]), if_neg
        ((sub_le_iff_le_add.2 (le_add_of_le_of_nonneg ht hδ0.le)).not_gt)]
    simp [hψ, hτ, Real.smoothTransition.one_of_one_le
      ((one_le_div (half_pos hδ0)).2 (by linarith : δ / 2 ≤ t - v + 3 * δ / 4))]
  · have hv : v = u + 5 * δ := by rw [hδ]; ring
    simp only []
    split_ifs
    · have a0 := Real.smoothTransition.nonneg ((t - u - δ / 4) / (δ / 2))
      have a1 := Real.smoothTransition.le_one ((t - u - δ / 4) / (δ / 2))
      exact hfS _ ⟨by simp only [hφ, hσ]; nlinarith [ht.1, ht.2],
        by simp only [hφ, hσ]; nlinarith [ht.1, ht.2]⟩
    · exact hS _
    · have a0 := Real.smoothTransition.nonneg ((t - v + 3 * δ / 4) / (δ / 2))
      have a1 := Real.smoothTransition.le_one ((t - v + 3 * δ / 4) / (δ / 2))
      exact hgS _ ⟨by simp only [hψ, hτ]; nlinarith [ht.1, ht.2],
        by simp only [hψ, hτ]; nlinarith [ht.1, ht.2]⟩

end Diagram.Layout
