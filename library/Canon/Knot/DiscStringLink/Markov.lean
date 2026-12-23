/-
Closure and partial conjugation of string links.
-/
import Canon.Knot.DiscStringLink.Insertion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closure and partial conjugation of string links

The cylinder with its two faces identified is a solid torus, which sits in the 3-sphere as a
standard unknotted and untwisted solid torus.  This closes a string link to an ordered oriented
link.

## Main definitions

* `DiscStringLink.closure γ`: the closure of a string link in the 3-sphere.
* `DiscStringLink.HomotopyClass.IsPartialConjugation i α x x'`: `x'` is an `i`-th partial
  conjugate of `x`.
-/

open Set unitInterval

noncomputable section

namespace DiscStringLink

variable {n : ℕ}

/-- The point `(z, exp (2 π i h))` of the solid torus `D² × S¹`, scaled to the unit sphere of
`ℂ²`: the standard embedding of the solid torus, in which the core is an unknot and the circles
`z = const` do not link it. -/
def toSphere (z : ℂ) (h : ℝ) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨(Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • !₂[z, (Circle.exp (2 * Real.pi * h) : ℂ)], by
    have h0 : 0 < Real.sqrt (‖z‖ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0,
      EuclideanSpace.norm_eq]
    have he : ‖(Circle.exp (2 * Real.pi * h) : ℂ)‖ = 1 := Circle.norm_coe _
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he, one_pow]
    exact inv_mul_cancel₀ h0.ne'⟩

/-- The closure of a string link in the 3-sphere: the faces `D² × {0}` and `D² × {1}` of the
cylinder are identified by the identity of the disc and the solid torus so formed is embedded in
the standard unknotted, untwisted way.  The `i`-th component runs once round the core in the
direction of the `i`-th string and has period `2π`.

See more: kotorii-mizusawa-implementation-habegger-lin p.2
Convention: the 3-sphere is the unit sphere of `ℂ²` and the solid torus is `(z, w) ↦ (z, w) / √(|z|² + 1)` for `|w| = 1`. -/
def closure {p : Fin n ↪ openDisc} (γ : DiscStringLink p) (i : Fin n) (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  toSphere (γ.curve i (Int.fract (θ / (2 * Real.pi)))).1
    (γ.curve i (Int.fract (θ / (2 * Real.pi)))).2

/-- The class `x'` is an `i`-th partial conjugate of `x` for the escape arc `α` of the `i`-th
point (`DiscStringLink.IsEscapeArc`): writing `x = k * u`, where `u = s_i (δ_i x)` is the class got
from `x` by deleting its `i`-th string and adjoining a straight one along `α` and `k` lies in the
kernel of the deletion `δ_i`, `x' = y * k * y⁻¹ * u` for an element `y` of that kernel.

See more: Habegger–Lin 1990, §2
See more: kotorii-mizusawa-implementation-habegger-lin p.2
Convention: the section `s_i` is adjoining the straight string along an escape arc of `p i`, which the relation requires; `y` is an invertible element, as every element is by the theorem of Habegger and Lin. -/
def HomotopyClass.IsPartialConjugation {p : Fin (n + 1) ↪ openDisc} (i : Fin (n + 1))
    (α : C(I, ℂ)) (x x' : HomotopyClass p) : Prop :=
  IsEscapeArc p i α ∧ ∃ (k u : HomotopyClass p) (y : (HomotopyClass p)ˣ),
    sublinkHom i.succAboveEmb k = 1 ∧ sublinkHom i.succAboveEmb (y : HomotopyClass p) = 1 ∧
    IsStraightInsertion i α (sublinkHom i.succAboveEmb x) u ∧
    x = k * u ∧ x' = y * k * ↑y⁻¹ * u

/-- A move of the Markov-type theorem for link homotopy: a conjugation in `H(n)` or a partial
conjugation.  Here `α` fixes the sections: `α i` is an escape arc of the `i`-th point for every
`i`, and the straight `i`-th string is adjoined along it.

See more: kotorii-mizusawa-implementation-habegger-lin p.2
Convention: the arcs only define the sections `s_i` and must all be escape arcs; with any other choice of them the moves generate the same equivalence relation, that of link-homotopic closures. -/
def HomotopyClass.IsMove {p : Fin (n + 1) ↪ openDisc} (α : Fin (n + 1) → C(I, ℂ))
    (x x' : HomotopyClass p) : Prop :=
  (∀ i, IsEscapeArc p i (α i)) ∧
    ((∃ g : (HomotopyClass p)ˣ, x' = g * x * ↑g⁻¹) ∨ ∃ i, IsPartialConjugation i (α i) x x')

end DiscStringLink
