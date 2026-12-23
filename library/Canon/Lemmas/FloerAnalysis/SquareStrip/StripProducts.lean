/-
Products with functions on a strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalProducts
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting

/-!
# Products with functions on a strip

A function on a strip with complex linear values, which are real on the edges, commutes with the
operator `∂ₜ - i ∂ₛ` up to its derivative.

## Main result

* `FloerAnalysis.commutesUpTo_stripTerm`: products with such functions.
-/

open scoped BoundedContinuousFunction
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- **Products with functions on the strip** which are complex linear, and real on the edges. -/
theorem commutesUpTo_stripTerm (h : α < β)
    {W W₁ W₂ C : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (h₁ : ∀ s t, HasDerivAt (fun s => W (s, t)) (W₁ (s, t)) s)
    (h₂ : ∀ s t, HasDerivAt (fun t => W (s, t)) (W₂ (s, t)) t)
    (hI : ∀ p v, W p (Complex.I • v) = Complex.I • W p v)
    (hα : ∀ t v, conjVector d v = v → conjVector d (W (α, t) v) = W (α, t) v)
    (hβ : ∀ t v, conjVector d v = v → conjVector d (W (β, t) v) = W (β, t) v)
    (hC : ∀ p v, C p v = W₂ p v - Complex.I • W₁ p v) :
    CommutesUpTo (timeGreen (intervalInverse α β)) (sliceTerm α β W) (sliceTerm α β C) := by
  have h1 := commutesUpTo_timeGreen_of_hasDerivAt (isSymmetric_intervalInverse h subset_rfl)
    (b := sliceTerm α β W) (b' := sliceTerm α β W₂) (c := sliceTerm α β (C - W₂))
    (hasDerivAt_sliceTerm fun s _ t => h₂ s t) fun t x => by
      refine intervalInverse_fibreMul h (b := timeSlice W t) (b' := timeSlice W₁ t)
        (c := timeSlice (C - W₂) t) (fun s => h₁ s t) (fun s v => hI _ v) (hα t) (hβ t)
          (fun s v => ?_) x
      change C (s, t) v - W₂ (s, t) v = _
      rw [hC, sub_sub_cancel_left]
      rfl
  have h2 : sliceTerm α β W₂ + sliceTerm α β (C - W₂) = sliceTerm α β C := by
    ext1 t
    change fibreMul _ 2 (timeSlice W₂ t) + fibreMul _ 2 (timeSlice (C - W₂) t) =
      fibreMul _ 2 (timeSlice C t)
    rw [← map_add]
    congr 1
    ext1 s
    exact add_sub_cancel _ _
  rwa [h2] at h1

end FloerAnalysis
