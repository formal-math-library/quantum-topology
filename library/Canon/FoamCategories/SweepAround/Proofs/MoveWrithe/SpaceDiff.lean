/-
The difference of two space points read in coordinates of the plane below.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Mathlib.Analysis.Complex.Basic

/-!
# Differences of space points

Two points of space are compared by the difference of their heights and the difference of the
points below them, read through a homeomorphism of the plane as complex numbers.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.spaceDiff`: the difference.
-/

noncomputable section

open FoamCat

namespace FloerLinks.OnePigment.MoveWrithe

/-- The difference of the heights of `x` and `y`, and that of the points below them through `k`. -/
def spaceDiff (k : ℝ × ℝ → ℝ × ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (x 2 - y 2, Complex.equivRealProdCLM.symm (k (planeProj x) - k (planeProj y)))

variable {k : ℝ × ℝ → ℝ × ℝ} {x y : EuclideanSpace ℝ (Fin 3)}

/-- The point of the plane of the difference vanishes where the points below agree. -/
theorem spaceDiff_snd_eq_zero_iff (hk : Function.Injective k) :
    (spaceDiff k x y).2 = 0 ↔ planeProj x = planeProj y := by
  simp [spaceDiff, sub_eq_zero, hk.eq_iff]

/-- Different points have a difference. -/
theorem spaceDiff_ne_zero (hk : Function.Injective k) (h : x ≠ y) : spaceDiff k x y ≠ 0 := fun e =>
  h <| by
    have h' := (spaceDiff_snd_eq_zero_iff hk).1 (congrArg Prod.snd e)
    have h₂ : x 2 = y 2 := sub_eq_zero.1 (congrArg Prod.fst e)
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h', congrArg Prod.snd h', h₂]

end FloerLinks.OnePigment.MoveWrithe
