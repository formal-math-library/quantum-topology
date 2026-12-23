/-
Extension of a curve on a compact interval beyond its two ends by curves which agree with it
near the ends.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Extension of a curve beyond the ends of an interval

A curve which is smooth on a compact interval `[a, b]` and agrees near `a` and near `b` with
two curves that are smooth on the whole line extends to a curve that is smooth on the whole
line: before `a` it follows the first of the two curves and after `b` the second one.  This is
how the arcs of a diagram, which are read from a tangle on `[0, 1]` only, become curves of the
line.

## Main definitions

* `CurveExtend.extend P Q₀ Q₁ a b`: the curve which is `Q₀` before the time `a`, `P` on
  `[a, b]` and `Q₁` after the time `b`.

## Main results

* `CurveExtend.extend_eq_left`, `CurveExtend.extend_eq_right`: if `P` agrees with `Q₀` on
  `[a, a + δ)` and with `Q₁` on `(b - δ, b]`, the extension is `Q₀` before `a + δ` and `Q₁`
  after `b - δ`.
* `CurveExtend.apply_extend`: a map applied to an extension.
* `CurveExtend.contDiff_extend`: the extension is then as smooth as the three curves.
* `CurveExtend.deriv_extend_left`, `CurveExtend.deriv_extend_right`,
  `CurveExtend.deriv_extend_of_mem_Ioo`: its velocities.
* `CurveExtend.deriv_eq_of_eqOn_Icc`: the velocity at a time of a compact interval, an end
  included, is determined by the curve on the interval.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace CurveExtend

variable {V : Type*} {P Q₀ Q₁ : ℝ → V} {a b δ s : ℝ}

/-- The curve which follows the curve `Q₀` before the time `a`, the curve `P` from the time `a`
to the time `b`, and the curve `Q₁` after the time `b`. -/
def extend (P Q₀ Q₁ : ℝ → V) (a b : ℝ) (s : ℝ) : V :=
  if s < a then Q₀ s else if b < s then Q₁ s else P s

/-- On the interval the extension is the given curve. -/
theorem extend_of_mem_Icc (P Q₀ Q₁ : ℝ → V) (hs : s ∈ Icc a b) : extend P Q₀ Q₁ a b s = P s := by
  rw [extend, if_neg (not_lt.2 hs.1), if_neg (not_lt.2 hs.2)]

/-- A map applied to an extension is the extension of the images of the three curves. -/
theorem apply_extend {W : Type*} (f : V → W) (P Q₀ Q₁ : ℝ → V) (a b s : ℝ) :
    f (extend P Q₀ Q₁ a b s) =
      extend (fun τ => f (P τ)) (fun τ => f (Q₀ τ)) (fun τ => f (Q₁ τ)) a b s := by
  unfold extend
  split_ifs <;> rfl

/-- If the curve agrees with `Q₀` near the left end of the interval, its extension is `Q₀` up
to a little beyond that end. -/
theorem extend_eq_left (h₀ : ∀ s ∈ Icc a b, s < a + δ → P s = Q₀ s) (hs : s < a + δ)
    (hsb : s ≤ b) : extend P Q₀ Q₁ a b s = Q₀ s := by
  rcases lt_or_ge s a with hsa | hsa
  · rw [extend, if_pos hsa]
  · rw [extend_of_mem_Icc P Q₀ Q₁ ⟨hsa, hsb⟩, h₀ s ⟨hsa, hsb⟩ hs]

/-- If the curve agrees with `Q₁` near the right end of the interval, its extension is `Q₁`
from a little before that end on. -/
theorem extend_eq_right (h₁ : ∀ s ∈ Icc a b, b - δ < s → P s = Q₁ s) (hs : b - δ < s)
    (hsa : a ≤ s) : extend P Q₀ Q₁ a b s = Q₁ s := by
  rcases lt_or_ge b s with hsb | hsb
  · rw [extend, if_neg (not_lt.2 hsa), if_pos hsb]
  · rw [extend_of_mem_Icc P Q₀ Q₁ ⟨hsa, hsb⟩, h₁ s ⟨hsa, hsb⟩ hs]

/-- Near a time before `a + δ` and before `b` the extension is the curve `Q₀`. -/
theorem extend_eventuallyEq_left (h₀ : ∀ s ∈ Icc a b, s < a + δ → P s = Q₀ s)
    (hs : s < a + δ) (hsb : s < b) : extend P Q₀ Q₁ a b =ᶠ[𝓝 s] Q₀ := by
  filter_upwards [eventually_lt_nhds hs, eventually_lt_nhds hsb] with s' h1 h2
  exact extend_eq_left h₀ h1 h2.le

/-- Near a time after `b - δ` and after `a` the extension is the curve `Q₁`. -/
theorem extend_eventuallyEq_right (h₁ : ∀ s ∈ Icc a b, b - δ < s → P s = Q₁ s)
    (hs : b - δ < s) (hsa : a < s) : extend P Q₀ Q₁ a b =ᶠ[𝓝 s] Q₁ := by
  filter_upwards [eventually_gt_nhds hs, eventually_gt_nhds hsa] with s' h1 h2
  exact extend_eq_right h₁ h1 h2.le

/-- Near a time of the open interval the extension is the given curve. -/
theorem extend_eventuallyEq_of_mem_Ioo (P Q₀ Q₁ : ℝ → V) (hs : s ∈ Ioo a b) :
    extend P Q₀ Q₁ a b =ᶠ[𝓝 s] P := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
  exact extend_of_mem_Icc P Q₀ Q₁ (Ioo_subset_Icc_self hs')

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞}

/-- **The extension of a curve is smooth**: a curve which is smooth on `[a, b]` and agrees near
the two ends with curves that are smooth on the line extends, by these two curves, to a curve
that is smooth on the line. -/
theorem contDiff_extend (hP : ContDiffOn ℝ n P (Icc a b)) (hQ₀ : ContDiff ℝ n Q₀)
    (hQ₁ : ContDiff ℝ n Q₁) (hab : a < b) (hδ : 0 < δ)
    (h₀ : ∀ s ∈ Icc a b, s < a + δ → P s = Q₀ s)
    (h₁ : ∀ s ∈ Icc a b, b - δ < s → P s = Q₁ s) : ContDiff ℝ n (extend P Q₀ Q₁ a b) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s (min (a + δ) b) with h | h
  · exact hQ₀.contDiffAt.congr_of_eventuallyEq
      (extend_eventuallyEq_left h₀ (h.trans_le (min_le_left _ _)) (h.trans_le (min_le_right _ _)))
  · have hsa : a < s := lt_of_lt_of_le (lt_min (by linarith) hab) h
    rcases lt_or_ge s b with hsb | hsb
    · exact ((hP s ⟨hsa.le, hsb.le⟩).contDiffAt (Icc_mem_nhds hsa hsb)).congr_of_eventuallyEq
        (extend_eventuallyEq_of_mem_Ioo P Q₀ Q₁ ⟨hsa, hsb⟩)
    · exact hQ₁.contDiffAt.congr_of_eventuallyEq
        (extend_eventuallyEq_right h₁ (by linarith) hsa)

/-- The velocity of the extension before `a + δ` and before `b` is that of the curve `Q₀`. -/
theorem deriv_extend_left (h₀ : ∀ s ∈ Icc a b, s < a + δ → P s = Q₀ s) (hs : s < a + δ)
    (hsb : s < b) : deriv (extend P Q₀ Q₁ a b) s = deriv Q₀ s :=
  (extend_eventuallyEq_left h₀ hs hsb).deriv_eq

/-- The velocity of the extension after `b - δ` and after `a` is that of the curve `Q₁`. -/
theorem deriv_extend_right (h₁ : ∀ s ∈ Icc a b, b - δ < s → P s = Q₁ s) (hs : b - δ < s)
    (hsa : a < s) : deriv (extend P Q₀ Q₁ a b) s = deriv Q₁ s :=
  (extend_eventuallyEq_right h₁ hs hsa).deriv_eq

/-- The velocity of the extension at a time of the open interval is that of the given
curve. -/
theorem deriv_extend_of_mem_Ioo (P Q₀ Q₁ : ℝ → V) (hs : s ∈ Ioo a b) :
    deriv (extend P Q₀ Q₁ a b) s = deriv P s :=
  (extend_eventuallyEq_of_mem_Ioo P Q₀ Q₁ hs).deriv_eq

/-- Two curves which agree on a nondegenerate compact interval have the same velocity at every
time of the interval at which both are differentiable, the ends included. -/
theorem deriv_eq_of_eqOn_Icc {φ ψ : ℝ → V} {e : ℝ} (hφ : DifferentiableAt ℝ φ e)
    (hψ : DifferentiableAt ℝ ψ e) (hab : a < b) (he : e ∈ Icc a b) (h : EqOn φ ψ (Icc a b)) :
    deriv φ e = deriv ψ e := by
  have hu : UniqueDiffWithinAt ℝ (Icc a b) e := uniqueDiffOn_Icc hab e he
  rw [← hφ.derivWithin hu, ← hψ.derivWithin hu]
  exact derivWithin_congr h (h he)

end CurveExtend
