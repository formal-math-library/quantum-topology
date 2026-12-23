/-
Geometric braids and the elements of the braid group that they represent, after Chmutov, Duzhin
and Mostovoy, Introduction to Vassiliev knot invariants, §1.7.
-/
import Canon.Braid.Geometric

/-!
# Geometric braids that represent a braid

A braid on `n` strands is a tangle of `n` intervals that descend through a box without ever
being horizontal; the classes of braids up to isotopy through braids form the braid group, in
which the class of the geometric braid of a word is the element that the word represents.

## Main definitions

* `Braid.IsGeometricBraidOf b β`: the subset `β` of the standard box is a braid on `n` strands
  whose class is the element `b` of the braid group.
-/

open scoped ContDiff

namespace Braid

/-- The subset `β` of space is a braid on `n` strands, in the box `-1/2 ≤ x ≤ n - 1/2`,
`-1 ≤ y ≤ 1`, `0 ≤ z ≤ 1`, whose class is the element `b` of the braid group.  It consists of
`n` smooth strands that descend from the points `(k, 0, 1)` of the top of the box to points
`(j, 0, 0)` of its bottom, each crossing every horizontal plane in between once and the `n`
strands at distinct points, away from the four side faces of the box; and it can be deformed
into the geometric braid of a word that represents `b`, through such families of strands in the
box with the same end points.

In full: there are a word `w` in the Artin generators and their inverses that represents `b` and
points `Γ v k s` of the plane `ℂ`, depending smoothly on the pair `(v, s)`, the place of the
strand `k` at the height `1 - s` at the time `v` of the deformation, such that, for `0 ≤ v ≤ 1`
and `0 ≤ s ≤ 1`,

* `Γ v k 0 = k` and `Γ v k 1 = Γ 0 k 1`: the end points do not move;
* the points `Γ v k s`, for `k < n`, are distinct;
* the real part of `Γ v k s` lies strictly between `-1/2` and `n - 1/2` and its imaginary part
  strictly between `-1` and `1`;

and such that the points `(x, y, 1 - s)` with `x + y i = Γ v k s`, for `k < n` and `0 ≤ s ≤ 1`,
make up the geometric braid of `w` for `v = 0` and the set `β` for `v = 1`.

See more: cdm-vassiliev-book p.29
See more: cdm-vassiliev-book p.30
Convention: box, end points and generators as for `Braid.geometricBraid`; a braid is a subset of space, a union of graphs of smooth curves over the height; braids are compared by isotopy through braids with fixed end points; the class of the geometric braid of a word is the element the word represents. -/
def IsGeometricBraidOf {n : ℕ} (b : BraidGroup n) (β : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (w : List (Fin (n - 1) × Bool)) (Γ : ℝ → Fin n → ℝ → ℂ),
    BraidGroup.mk n (FreeGroup.mk w) = b ∧
    (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective fun k => Γ v k s) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k,
      -1 / 2 < (Γ v k s).re ∧ (Γ v k s).re < n - 1 / 2 ∧ |(Γ v k s).im| < 1) ∧
    geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
    β = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]}

end Braid
