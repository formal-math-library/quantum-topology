import Canon.Lemmas.CobordismGeneral.Sites.SaddleFunction
import Mathlib.Analysis.Convex.Function

/-!
# The slices of a saddle function

A strict saddle function is convex along the second factor and concave along the first.

## Main results

* `CobordismGeneral.IsSaddleFun.convexOn_snd`, `concaveOn_fst`: the slices.
-/

open Set

noncomputable section

namespace CobordismGeneral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace IsSaddleFun

variable {f : E × F → ℝ} {U : Set E} {V : Set F} (h : IsSaddleFun f U V)
include h

/-- The slices along the second factor are convex. -/
theorem convexOn_snd {p : E} (hp : p ∈ U) : ConvexOn ℝ V fun q ↦ f (p, q) := by
  refine ⟨h.convex_snd, fun q hq q' hq' a b ha hb hab ↦ ?_⟩
  have hz := h.convex_snd hq hq' ha hb hab
  set z := a • q + b • q'
  have key : ∀ u ∈ V, f (p, z) + fderiv ℝ f (p, z) (0, u - z) ≤ f (p, u) := fun u hu ↦ by
    rcases eq_or_ne u z with rfl | hne
    · simp [Prod.mk_zero_zero]
    · exact (h.lt_snd hp hz hu hne).le
  have e : a * fderiv ℝ f (p, z) (0, q - z) + b * fderiv ℝ f (p, z) (0, q' - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    have : (a • (0, q - z) + b • (0, q' - z) : E × F) = 0 := by
      refine Prod.ext (by simp) ?_
      simp only [z, Prod.snd_add, Prod.smul_snd, smul_sub, Prod.snd_zero]
      rw [sub_add_sub_comm, ← add_smul a b, hab, one_smul]
      exact sub_self _
    rw [this, map_zero]
  have h₁ := mul_le_mul_of_nonneg_left (key q hq) ha
  have h₂ := mul_le_mul_of_nonneg_left (key q' hq') hb
  have h₃ : (a + b) * f (p, z) = f (p, z) := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith [add_mul a b (f (p, z))]

/-- The slices along the first factor are concave. -/
theorem concaveOn_fst {q : F} (hq : q ∈ V) : ConcaveOn ℝ U fun p ↦ f (p, q) := by
  have := (h.swap.convexOn_snd hq).neg
  simpa [Pi.neg_def] using this

end IsSaddleFun

end CobordismGeneral
