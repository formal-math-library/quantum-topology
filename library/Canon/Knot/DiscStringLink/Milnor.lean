/-
Non-repeating Milnor invariants of string links in the cylinder over the disc.
-/
import Canon.Knot.DiscStringLink
import Canon.Knot.DiscStringLink.Meridian
import Canon.GroupTheory.MagnusExpansion
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Milnor's invariants of string links in the cylinder

The group of a string link is that of its complement in `D² × [0, 1]`, based at a point of the
bottom circle.  Arcs in the disc from that point to the end points give meridians in the bottom
face and close a parallel of each string to a longitude.  Modulo each term of the lower central
series the longitude with framing zero is a word in the meridians; the coefficients of length `k`
of its Magnus expansion, read modulo the term `k + 1`, are Milnor's invariants.

## Main definitions

* `DiscStringLink.IsSmoothStringLink p L`: a smooth string link, not assumed vertical at its ends.
* `DiscStringLink.complement L`: its complement in the cylinder.
* `DiscStringLink.IsZeroFramedLongitudeWord p b a L k j w`: the word `w` represents the longitude
  of framing zero of the `j`-th string modulo the term `k + 1` of the lower central series.
* `DiscStringLink.IsMilnorInvariant p b a L J j μ`: the integer `μ` is `μ(J, j)` of `L`.
-/

open Set unitInterval
open scoped ContDiff

noncomputable section

namespace DiscStringLink

variable {n : ℕ}

/-- The curves `L i`, on the parameter interval `[0, 1]`, form a string link over the points `p`:
together they are a smooth embedding of `n` intervals in the cylinder, the `i`-th oriented from
`(p i, 0)` to `(p i, 1)`, meeting the boundary of the cylinder only at the ends. That is, they are
disjoint smooth embeddings of the unit interval in the sense of Mathlib
(`DiscStringLink.isSmoothStringLink_iff_isSmoothEmbedding`). Every one is isotopic to a
`DiscStringLink`, which is vertical near both ends
(`Checks.VerticalPosition.exists_smoothlyIsotopic_curve`).

See more: Habegger–Lin 1990, §1
See more: kotorii-mizusawa-implementation-habegger-lin p.2
Convention: an injective immersion of the compact intervals is an embedding; derivatives at the ends are one-sided. -/
def IsSmoothStringLink (p : Fin n → ℂ) (L : Fin n → ℝ → ℂ × ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (L i) (Icc 0 1)) ∧
  (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (L i) (Icc 0 1) s ≠ 0) ∧
  (∀ i, L i 0 = (p i, 0) ∧ L i 1 = (p i, 1)) ∧
  (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, L i s ∈ Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
  ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L i s = L j s' → i = j ∧ s = s'

/-- The complement of the images of the curves `L i` in the closed cylinder `D² × [0, 1]`.  The
inclusion in it of the complement of an open tubular neighbourhood is a homotopy equivalence
(`DiscStringLink.exists_homotopyEquiv_complement`).  For a smooth string link the fundamental group
of the complement, modulo each term of its lower central series, is the free nilpotent group on the
meridians in the bottom face (`LinkHomotopy.bijective_quotient_complement`).

See more: Habegger–Lin 1990, §1
Convention: the whole complement is used, which is homotopy equivalent to the exterior of an open tubular neighbourhood. -/
def complement (L : Fin n → ℝ → ℂ × ℝ) : Set (ℂ × ℝ) :=
  Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 \ ⋃ i, L i '' Icc 0 1

/-- For a string link `L` and a system of arcs `a` from the point `b` of the circle, the word `w`
in the meridians represents the **longitude of framing zero** of the `j`-th string modulo `F_(k+1)`:
its exponent sum in `x_j` is `0`, and in the group of `L` its image is congruent, modulo the term
`k + 1` of the lower central series, to the class of a longitude.  A longitude runs along `a j` at
the bottom to a point `q` of this arc, up a parallel of the string to the point above `q`, back
along `a j` at the top and down the vertical segment over `b`.  Every string of a smooth string link
has such words, for `k ≥ 1` exactly one class of the free group modulo `F_(k+1)`
(`LinkHomotopy.exists_isZeroFramedLongitudeWord`, `LinkHomotopy.longitudeWord_iff_inv_mul_mem`), and
the coefficients that the words give for sequences without repetitions depend only on the link up to
link homotopy (`LinkHomotopy.isMilnorInvariant_eq_of_linkHomotopic`).  For a string link of the box
carried to the cylinder by an affine map these are the words of
`TangleB.IsStringLink.IsZeroFramedLongitudeWord`
(`TangleB.IsStringLink.isZeroFramedLongitudeWord_cylinder_iff`).

Convention: meridians are loops in the bottom face, products of loops run the first factor first, `F_1 = F` and Mathlib's `lowerCentralSeries k` is `F_(k+1)`; `q` may be any point of the arc short of its end, which does not change the class. 

A parallel is a curve to which the string can be slid, its ends along `a j`, through curves that
miss `L` at all positive times.  The words for the longitudes are also words of the longitudes of
the closure in the 3-sphere, in the sense of `Knot.IsMilnorWords`
(`Checks.StringLinkClosure.isMilnorWords_closure`).

See more: Habegger–Lin 1990, §1
See more: meilhan-linking-number-milnor p.4 -/
def IsZeroFramedLongitudeWord (p : Fin n → ℂ) (b : puncturedDisc p) (a : Fin n → C(I, ℂ))
    (L : Fin n → ℝ → ℂ × ℝ) (k : ℕ) (j : Fin n) (w : FreeGroup (Fin n)) : Prop :=
  ‖(b : ℂ)‖ = 1 ∧ IsArcSystem p b a ∧ IsSmoothStringLink p L ∧
  ∃ (e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ)
    (ι : C(puncturedDisc p, complement L)) (K : C(I × I, ℂ × ℝ)) (τ : I) (l : Path (ι b) (ι b)),
    IsMeridianHom a e ∧ (∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0)) ∧
    τ ≠ 1 ∧ (∀ s : I, K (0, s) = L j s) ∧
    (∀ u : I, ∃ v : I, (v : ℝ) = 1 - u * (1 - τ) ∧
      K (u, 0) = (a j v, 0) ∧ K (u, 1) = (a j v, 1)) ∧
    (∀ u s : I, u ≠ 0 → K (u, s) ∈ complement L) ∧
    (∀ t : I, (l t : ℂ × ℝ) =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else ((b : ℂ), 4 * (1 - t))) ∧
    FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w = 1 ∧
    ((FundamentalGroup.map ι b).op (e w))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
      (⊤ : Subgroup (FundamentalGroup (complement L) (ι b))ᵐᵒᵖ).lowerCentralSeries k

/-- Milnor's invariant `μ(i₁ ⋯ i_k j)` of a string link `L` for the system of arcs `a` from the
point `b` of the circle, as a relation: for the non-empty list `J = [i₁, …, i_k]`, some word that
represents the longitude of framing zero of the `j`-th string modulo `F_(k+1)` has `μ` as the
coefficient of `X_{i₁} ⋯ X_{i_k}` in its Magnus expansion `x_i ↦ 1 + X_i`.  Every smooth string link
has exactly one value, for lists with and without repetitions
(`LinkHomotopy.existsUnique_milnorInvariant`).  For a string link of the box
`[0, 1] × [-1, 1] × [0, h]` carried to the cylinder by an affine map, the arcs `a` being the images
of the segments from the base point of the box, the values are those of
`TangleB.IsStringLink.IsMilnorInvariant` (`TangleB.IsStringLink.isMilnorInvariant_cylinder_iff`).
For distinct indices the values are unchanged under link homotopy
(`LinkHomotopy.isMilnorInvariant_eq_of_linkHomotopic`), and they classify string links up to it
(`LinkHomotopy.linkHomotopic_of_milnorInvariant_eq`).  The value is the number `Knot.milnorMu` of
the closure in the 3-sphere modulo the indeterminacy of the closure
(`Checks.StringLinkClosure.milnorMu_closure_modEq`).

Convention: the term of the lower central series is the one that goes with the length `k`; for distinct indices `k < n`, so a word modulo `F_n` is one modulo `F_(k+1)` and gives the same value; strings are numbered from 0. 

Isotopic string links have the same values, for all lists
(`DiscStringLink.isMilnorInvariant_iff_of_isotopic`).

See more: Habegger–Lin 1990, §1
See more: meilhan-linking-number-milnor p.5
See more: meilhan-linking-number-milnor p.8 -/
def IsMilnorInvariant (p : Fin n → ℂ) (b : puncturedDisc p) (a : Fin n → C(I, ℂ))
    (L : Fin n → ℝ → ℂ × ℝ) (J : List (Fin n)) (j : Fin n) (μ : ℤ) : Prop :=
  J ≠ [] ∧ ∃ w : FreeGroup (Fin n), IsZeroFramedLongitudeWord p b a L J.length j w ∧
    (FreeAlgebra.basisFreeMonoid ℤ (Fin n)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin n)) J.length
        (FreeGroup.magnus ℤ (Fin n) w : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin n))))
      (FreeMonoid.ofList J) = μ

end DiscStringLink
