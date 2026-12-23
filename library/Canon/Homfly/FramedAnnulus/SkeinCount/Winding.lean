/-
The winding numbers of links in the thickened annulus.
-/
import Canon.Homfly.AnnulusStack
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Winding numbers

The skein of the solid torus is graded by the class of a link in the first homology.

## Main definitions

* `SkeinCount.HasWinding D k`: the link `D` winds `k` times around the axis.
* `SkeinCount.windingPart k`: the part of winding number `k` of the completed skein.
-/

open Homfly Real
open scoped LaurentPolynomial LaurentSeries

noncomputable section

namespace SkeinCount

/-- The framed link `D` in the thickened annulus **winds `k` times** around the axis: the winding
numbers of its components have the sum `k`.

See more: standard textbooks -/
def HasWinding (D : ClosedLink Annulus.region) (k : ℤ) : Prop :=
  ∑ j, ∫ t in (0 : ℝ)..1, deriv (fun t => shadow ((D.1.2.2.2 j).1 t)) t /
    shadow ((D.1.2.2.2 j).1 t) = 2 * π * Complex.I * k

/-- The **part of winding number `k`** of the completed skein of the solid torus: the series of
links that wind `k` times around the axis.

See more: standard textbooks -/
def windingPart (k : ℤ) : Submodule ℚ[T;T⁻¹]⸨X⸩ (CompletedSkein Annulus.region) where
  carrier := {x | ∀ N, ∃ y ∈ Submodule.span ℚ[T;T⁻¹]⸨X⸩
    {y | ∃ D, HasWinding D k ∧ y = linkClass D}, x.1 N = (y : CountSkein Annulus.region)}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, rfl⟩
  add_mem' hx hy N := by
    obtain ⟨a, ha, ha'⟩ := hx N
    obtain ⟨b, hb, hb'⟩ := hy N
    exact ⟨a + b, Submodule.add_mem _ ha hb, congrArg₂ (· + ·) ha' hb'⟩
  smul_mem' r x hx N := by
    obtain ⟨a, ha, ha'⟩ := hx (N - r.order)
    exact ⟨r • a, Submodule.smul_mem _ r ha,
      smul_apply_eq (coeff_eq_zero_of_lt r) ha' (by rw [add_sub_cancel])⟩

end SkeinCount
