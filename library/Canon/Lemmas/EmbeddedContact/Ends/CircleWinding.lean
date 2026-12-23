/-
Winding numbers of complex functions along circles.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PolynomialWinding
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies

/-!
# Winding numbers along circles

A complex function without zeros on an annulus turns equally often along all its circles. If it has
no zeros on a disc, then it does not turn.

## Main results

* `EmbeddedContact.Ends.HasWinding.of_circle`: functions on an annulus.
* `EmbeddedContact.Ends.hasWinding_circle`: functions on a disc.
-/

open Complex Metric Set

namespace EmbeddedContact.Ends

/-- A function without zeros on an annulus turns equally often along all its circles. -/
theorem HasWinding.of_circle {f : ℂ → ℂ} {S : Set ℝ} (hS : IsPreconnected S) (hS0 : S ⊆ Ici 0)
    (hf : ContinuousOn f {z | ‖z‖ ∈ S}) (h0 : ∀ z, ‖z‖ ∈ S → f z ≠ 0) {r s : ℝ} (hr : r ∈ S)
    (hs : s ∈ S) {k : ℤ} (h : HasWinding (fun t => f (r * exp (2 * Real.pi * t * I))) 1 k) :
    HasWinding (fun t => f (s * exp (2 * Real.pi * t * I))) 1 k := by
  have h1 (a : ℝ) (ha : a ∈ S) (t : ℝ) : ‖(a : ℂ) * exp (2 * Real.pi * t * I)‖ ∈ S := by
    have h2 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
    rwa [norm_mul, h2, mul_one, norm_real, Real.norm_of_nonneg (hS0 ha)]
  exact .of_isPreconnected hS (F := fun p : ℝ × ℝ => f (p.1 * exp (2 * Real.pi * p.2 * I)))
    (hf.comp (by fun_prop) fun p hp => h1 p.1 hp.1 p.2) (fun a ha t => h0 _ (h1 a ha t)) one_pos
      (fun a _ t => by simp [mul_add, add_mul, exp_add]) hr hs h

/-- A function without zeros on a disc does not turn along the boundary. -/
theorem hasWinding_circle {f : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hf : ContinuousOn f (closedBall 0 s))
    (h0 : ∀ z ∈ closedBall 0 s, f z ≠ 0) :
    HasWinding (fun t => f (s * exp (2 * Real.pi * t * I))) 1 0 := by
  have h1 : {z : ℂ | ‖z‖ ∈ Icc 0 s} = closedBall 0 s := by
    ext z
    simp
  refine .of_circle (isPreconnected_Icc (a := 0) (b := s)) (fun _ h => h.1) (h1 ▸ hf)
    (fun z hz => h0 z (h1 ▸ hz)) (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) ?_
  simpa [exp_log (h0 0 (mem_closedBall_self hs))] using
    hasWinding_exp (T := 1) (continuous_const (y := log (f 0))) rfl

end EmbeddedContact.Ends
