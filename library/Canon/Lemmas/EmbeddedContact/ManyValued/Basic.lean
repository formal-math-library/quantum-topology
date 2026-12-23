/-
Holomorphic curves in real dimension four as graphs of functions with several values.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Many-valued holomorphic functions

Over a small disc a holomorphic curve in `ℂ × ℂ` is the graph of a function with several values that
may come together at some points. We take `N` numbers without order that depend continuously on a
point of the plane and have square integrable weak derivatives. The almost complex structures are
those for which the planes `{x} × ℂ` are complex lines. No smoothness is asked, so limits of curves
are of this kind.

## Main definitions

* `EmbeddedContact.IsFibred`: these almost complex structures.
* `EmbeddedContact.IsManyValued`: these functions.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- Almost complex structures that send the tangent vector `(v, w)` at `(x, z)` to
`(a x z v, c x z v + i w)`. They are measurable in `x` and Lipschitz in `z`, the part `c` with the
constant `g x`. -/
structure IsFibred (K : ℝ) (g : ℂ → ℝ) (a c : ℂ → ℂ → ℂ →L[ℝ] ℂ) : Prop where
  measurable_left (z v : ℂ) : Measurable fun x => a x z v
  measurable_right (z v : ℂ) : Measurable fun x => c x z v
  apply_apply (x z v : ℂ) : a x z (a x z v) = -v
  pos (x z v : ℂ) (hv : v ≠ 0) : 0 < (conj v * a x z v).im
  norm_le (x z : ℂ) : ‖a x z‖ ≤ K
  norm_sub_le (x z w : ℂ) : ‖a x z - a x w‖ ≤ K * ‖z - w‖
  norm_sub_le_mul (x z w : ℂ) : ‖c x z - c x w‖ ≤ g x * ‖z - w‖

/-- The numbers `y x i` depend continuously on `x` in `D`, without order, and have the weak
derivatives `y' x i`. Their graph is complex for the structure given by `a` and `c`. The function
`g` bounds the derivatives, and its energy in small discs is bounded by a power of the radius. -/
structure IsManyValued {N : ℕ} (K : ℝ) (D : Set ℂ) (g : ℂ → ℝ) (a c : ℂ → ℂ → ℂ →L[ℝ] ℂ)
    (y : ℂ → Fin N → ℂ) (y' : ℂ → Fin N → ℂ →L[ℝ] ℂ) : Prop where
  isFibred : IsFibred K g a c
  continuousOn (h : ℂ → ℂ) (hh : Continuous h) : ContinuousOn (fun x => ∑ i, h (y x i)) D
  measurable (h : ℂ → (ℂ →L[ℝ] ℂ) → ℂ) (hh : Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => h p.1 p.2) :
    AEStronglyMeasurable (fun x => ∑ i, h (y x i) (y' x i)) (volume.restrict D)
  integral_eq_zero (f : ℂ × ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hD : tsupport f ⊆ D ×ˢ univ) (v : ℂ) :
    ∫ x in D, ∑ i, fderiv ℝ f (x, y x i) (v, y' x i v) = 0
  apply_eq : ∀ᵐ x, x ∈ D → ∀ i v, y' x i (a x (y x i) v) = I * y' x i v + c x (y x i) v
  norm_le : ∀ᵐ x, x ∈ D → ∀ i, ‖y' x i‖ ≤ g x
  measurable_bound : Measurable g
  exists_integral_le : ∃ δ : ℝ, 0 < δ ∧ ∀ x s, 0 < s →
    ∫⁻ w in D ∩ ball x s, ENNReal.ofReal (g w ^ 2) ≤ ENNReal.ofReal (K * s ^ δ)

end EmbeddedContact
