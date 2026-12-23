/-
Whitney's theorem on even functions of one variable.
-/
import Canon.Lemmas.Checks.BrokenSurface.EvenFunction

/-!
# Even functions of one variable are functions of the square

An even smooth function `f` of one real variable is `f s = g (s ^ 2)` for a smooth function `g` on
the whole line (Whitney): this is the theorem on functions of two variables, applied to a function
that does not depend on the first one.

## Main results

* `Checks.GenericFront.exists_eq_comp_sq`: even functions.
* `Checks.GenericFront.exists_eq_add_mul`: every smooth function is `g (s ^ 2) + s * h (s ^ 2)`.
-/

open scoped ContDiff

namespace Checks.GenericFront

/-- **Whitney's theorem**: an even smooth function is a smooth function of the square. -/
theorem exists_eq_comp_sq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : f.Even) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s, f s = g (s ^ 2) := by
  obtain ⟨g, hg, h⟩ := BrokenSurface.exists_eq_comp_sq (hf.comp contDiff_snd) fun _ => he
  exact ⟨fun u => g (0, u), hg.comp (contDiff_prodMk_right 0), h 0⟩

/-- Every smooth function of one variable is a function of the square plus the variable times a
function of the square. -/
theorem exists_eq_add_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g h : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ ∀ s, f s = g (s ^ 2) + s * h (s ^ 2) := by
  obtain ⟨g, h, hg, hh, e⟩ := BrokenSurface.exists_eq_comp_sq_add_mul (hf.comp contDiff_snd)
  exact ⟨fun u => g (0, u), fun u => h (0, u), hg.comp (contDiff_prodMk_right 0),
    hh.comp (contDiff_prodMk_right 0), e 0⟩

end Checks.GenericFront
