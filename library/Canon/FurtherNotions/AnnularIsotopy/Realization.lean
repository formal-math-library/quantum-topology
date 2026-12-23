/-
Annular Temperley–Lieb tangles read from top to bottom, after V. F. R. Jones, Planar algebras I.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle

/-!
# Realizations of words of cups and caps

An annular Temperley–Lieb tangle in the plane is read from top to bottom: the points where the
curve is horizontal are maxima (caps) and minima (cups) at different heights, and the hole lies
between those above it and those below it.  What is read is a word, an element of
`PlanarAlgebraB.AnnularTLTangle`, and the curve realizes this word.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.Realizes`: a curve realizes a word.

## See more

* V. F. R. Jones, *Planar algebras, I*.
-/

open Set AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The curve `T` turns at its point `q` as the entry `g` of a word says: near `q` it is the graph
of a smooth function with a non-degenerate extremum there, a maximum if `g` is a cap and a minimum
if `g` is a cup, and as many points of `T` as `g` says lie on the left of `q` at its height. -/
def TurnsAs (T : Set ℂ) (q : ℂ) (g : ℕ × Bool) : Prop :=
  q ∈ T ∧ {z ∈ T | z.im = q.im ∧ z.re < q.re}.encard = g.1 ∧
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ z in 𝓝 q, z ∈ T ↔ z.im = f z.re) ∧
      deriv f q.re = 0 ∧ if g.2 then deriv (deriv f) q.re < 0 else 0 < deriv (deriv f) q.re

/-- The tangle `T` realizes the word `w`: read from top to bottom, it has the cups and caps
of the first list of `w` above the hole, at the points `u`, then the hole, with `w.left` strings
passing on its left and `w.right` on its right, and then the cups and caps of the second list, at
the points `v`.  Horizontal lines between them cut the tangle into bands that hold one cup, one
cap or the hole each; the other strings of a band run through it from top to bottom.

See more: standard notion (an annular tangle diagram in general position, read from top to bottom as a word of cups and caps)
Convention: a cap is a maximum and a cup a minimum, and its position is the number of strings on its left; the strings that run through a band need not be straight, they only are nowhere horizontal, so that a word has many realizations. -/
def GeometricTangle.Realizes {a b : ShadedObj} (T : GeometricTangle a b)
    (w : AnnularTLTangle a b) : Prop :=
  ∃ u v : List ℂ, (u ++ v).Pairwise (fun q q' => q'.im < q.im) ∧
    (∀ q ∈ u, 1 < q.im) ∧ List.Forall₂ (TurnsAs T.curve) u w.above ∧
    (∀ q ∈ v, q.im < 0) ∧ List.Forall₂ (TurnsAs T.curve) v w.below ∧
    (∀ p ∈ T.curve \ annulusMarks a.weight b.weight, p ∉ u ++ v →
      IsSubmersiveOnAt 1 T.curve Complex.imLm ⊤ p) ∧
    ∀ y ∈ Icc (0 : ℝ) 1, {z ∈ T.curve | z.im = y ∧ z.re < 0}.encard = w.left ∧
      {z ∈ T.curve | z.im = y ∧ a.weight + 1 < z.re}.encard = w.right

end ComparisonTheorems.AnnularIsotopy
