/-
Elementary cobordisms in the cylinder: traces, saddles, births and deaths.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingFunction
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Elementary cobordisms

A cobordism in the cylinder over the disc is elementary if it is the trace of a homeomorphism of the
disc, or if it is vertical off a smaller round disc, over which it is a saddle, or a cap or a cup
over one circle.

## Main definitions

* `BarNatan.DiskCob3.extremumFun`: the function `‖z‖² - c β(z)`, whose zeros are a circle for
  `c = 1`, and which has none for `c = -1`.
* `BarNatan.DiskCob3.IsPiece`: surfaces that are vertical off a disc.
* `BarNatan.DiskCob3.elementary`: the elementary cobordisms.
-/

open Set Metric CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

variable {B : Set ℂ}

/-- The function of the plane whose zero set is a circle for `c = 1` and empty for `c < 0`. -/
def extremumFun (c : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ 2 - c * Real.smoothTransition (1 - 2 * ‖z‖ ^ 2)

/-- Over the disc with the centre `a` and the radius `‖r‖` the surface `C` consists of the zeros of
the function `f`, placed there by the similarity `z ↦ a + r z`, and off this disc it is the curtain
over the curve `S`. -/
structure IsPiece (a r : ℂ) (f : ℂ × ℝ → ℝ) (S : Set ℂ) (C : Set (ℂ × ℝ)) : Prop where
  ne_zero : r ≠ 0
  norm_add_norm_lt_one : ‖a‖ + ‖r‖ < 1
  inside : ∀ z t, ‖z‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 → ((a + r * z, t) ∈ C ↔ f (z, t) = 0)
  outside : ∀ z t, ‖r‖ ≤ ‖z - a‖ → t ∈ Icc (0 : ℝ) 1 → ((z, t) ∈ C ↔ z ∈ S)

/-- The **elementary cobordisms** between smoothings: the traces of homeomorphisms of the disc, and
the surfaces that are vertical off a smaller disc and over it a saddle, a birth or a death of a
circle. -/
inductive elementary (B : Set ℂ) : MorphismProperty (DiskCob3 B)
  | ofCarries {S T : DiskCob3 B} {g : ℂ ≃ₜ ℂ} (hg : Carries g S T) : elementary B (traceIso hg).hom
  | saddle {S T : DiskCob3 B} {C : Set (ℂ × ℝ)} (hC : IsCobordism S T C) {a r : ℂ}
      (h : IsPiece a r (fun p => crossingFun (ramp (-1) 1 p.2) p.1) S.curve C) :
      elementary B (homMk C hC)
  | birth {S T : DiskCob3 B} {C : Set (ℂ × ℝ)} (hC : IsCobordism S T C) {a r : ℂ}
      (h : IsPiece a r (fun p => extremumFun (ramp 1 (-1) p.2) p.1) S.curve C) :
      elementary B (homMk C hC)
  | death {S T : DiskCob3 B} {C : Set (ℂ × ℝ)} (hC : IsCobordism S T C) {a r : ℂ}
      (h : IsPiece a r (fun p => extremumFun (ramp (-1) 1 p.2) p.1) S.curve C) :
      elementary B (homMk C hC)

end BarNatan.DiskCob3
