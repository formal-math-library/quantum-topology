/-
Winding numbers of complex functions on small circles.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.EmbeddedContact.Ends.Strands

/-!
# Winding numbers on small circles

## Main results

* `EmbeddedContact.Ends.eventually_hasWinding_of_hasOrder`: a function that has an order at a point
  turns that often on small circles.
-/

open Complex Filter Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)

namespace EmbeddedContact.Ends

/-- A function that has an order at a point turns that often on small circles. -/
theorem eventually_hasWinding_of_hasOrder {G : ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder G a m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HasWinding (fun t => G (a + r * exp (2 * Real.pi * t * I))) 1 m := by
  obtain ⟨R, L, hL, he⟩ := h
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos R)] with r hr
  let γ : ℝ → ℂ := fun t => (Real.log r : ℂ) + 2 * Real.pi * t * I
  have hγ (t : ℝ) : γ t ∈ {w : ℂ | w.re < R} := by
    simpa [γ] using (Real.log_lt_iff_lt_exp hr.1).2 hr.2
  have h1 (t : ℝ) : G (a + r * exp (2 * Real.pi * t * I)) = exp (L (γ t)) := by
    rw [← (he _ (hγ t)).1, exp_add, ← ofReal_exp, Real.exp_log hr.1]
  refine ⟨fun t => (h1 t).trans_ne (exp_ne_zero _), fun t => (L (γ t)).im / (2 * Real.pi), ?_,
    fun t => ?_, ?_⟩
  · exact (continuous_im.comp (hL.comp_continuous (by fun_prop) hγ)).div_const _
  · dsimp only
    rw [h1, norm_exp, ofReal_exp, ← exp_add]
    have h2 : (2 * Real.pi * ((L (γ t)).im / (2 * Real.pi) : ℝ) : ℂ) = (L (γ t)).im := by
      push_cast
      field_simp
    rw [h2, re_add_im]
  · have h2 : γ 1 = γ 0 + 2 * Real.pi * I := by simp [γ]
    dsimp only
    rw [h2, (he _ (hγ 0)).2, add_im,
      show ((m : ℂ) * (2 * Real.pi * I)).im = m * (2 * Real.pi) by simp]
    field_simp
    ring

end EmbeddedContact.Ends
