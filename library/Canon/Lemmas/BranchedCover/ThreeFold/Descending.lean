/-
Descending diagrams with small circles at some of their crossings.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Descending diagrams with sites

A link in `ℂ × ℝ`, read as a diagram in `ℂ` with heights, is descending when each component lies
below the components after it wherever they cross and descends from a base point at which its
shadow is furthest to the right.  A site is a crossing with a direction transverse to both
branches and a vertical interval around their two heights: it carries the small vertical ellipses
that encircle exactly these two branches.

## Main definitions

* `BranchedCover.DescendingDiagram`, `BranchedCover.DescendingDiagram.combinedCurve`.
* `BranchedCover.pairPoint`: `(z, h)` as the point `(re z, im z, h)` of space.
-/

open Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

/-- The point of space over `z` at the height `h`. -/
def pairPoint (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1.re, q.1.im, q.2]

/-- Two parameters of one family of closed curves of period `1` are the same point of the circles. -/
def SameVisit {n : ℕ} (p q : Fin n × ℝ) : Prop :=
  p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k

/-- A descending diagram with sites at some of its crossings. -/
structure DescendingDiagram where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components: shadow and height, of period `1`. -/
  curve : Fin numComponents → ℝ → ℂ × ℝ
  contDiff_curve : ∀ k, ContDiff ℝ ∞ (curve k)
  periodic_curve : ∀ k, Periodic (curve k) 1
  deriv_shadow_ne_zero : ∀ k t, deriv (fun u => (curve k u).1) t ≠ 0
  finite_crossings : {p : Fin numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
    ∃ q, ¬SameVisit p q ∧ (curve p.1 p.2).1 = (curve q.1 q.2).1}.Finite
  double : ∀ p q r : Fin numComponents × ℝ, (curve p.1 p.2).1 = (curve q.1 q.2).1 →
    (curve p.1 p.2).1 = (curve r.1 r.2).1 → SameVisit p q ∨ SameVisit p r ∨ SameVisit q r
  transverse : ∀ p q : Fin numComponents × ℝ, ¬SameVisit p q →
    (curve p.1 p.2).1 = (curve q.1 q.2).1 →
      (deriv (fun u => (curve p.1 u).1) p.2 * conj (deriv (fun u => (curve q.1 u).1) q.2)).im ≠ 0
  re_lt_base : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, (curve k t).1.re < (curve k 0).1.re
  base_simple : ∀ k, ∀ q : Fin numComponents × ℝ, (curve k 0).1 = (curve q.1 q.2).1 →
    SameVisit (k, (0 : ℝ)) q
  lt_of_lt_component : ∀ j k, j < k → ∀ s t, (curve j s).1 = (curve k t).1 →
    (curve j s).2 < (curve k t).2
  descending : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s < t →
    (curve k s).1 = (curve k t).1 → (curve k t).2 < (curve k s).2
  /-- The number of sites. -/
  numSites : ℕ
  /-- The two visits of the crossing of a site. -/
  visit : Fin numSites → (Fin numComponents × ℝ) × (Fin numComponents × ℝ)
  /-- The direction of the circle at a site. -/
  direction : Fin numSites → ℂ
  /-- The middle height of the circle at a site. -/
  middle : Fin numSites → ℝ
  /-- The half height of the circle at a site. -/
  halfHeight : Fin numSites → ℝ
  visit_ne : ∀ j, ¬SameVisit (visit j).1 (visit j).2
  visit_shadow : ∀ j, (curve (visit j).1.1 (visit j).1.2).1 = (curve (visit j).2.1 (visit j).2.2).1
  site_injective : Injective fun j => (curve (visit j).1.1 (visit j).1.2).1
  direction_transverse : ∀ j,
    (direction j * conj (deriv (fun u => (curve (visit j).1.1 u).1) (visit j).1.2)).im ≠ 0 ∧
      (direction j * conj (deriv (fun u => (curve (visit j).2.1 u).1) (visit j).2.2)).im ≠ 0
  encircles : ∀ j, |(curve (visit j).1.1 (visit j).1.2).2 - middle j| < halfHeight j ∧
    |(curve (visit j).2.1 (visit j).2.2).2 - middle j| < halfHeight j

namespace DescendingDiagram

variable (D : DescendingDiagram)

/-- The crossing point of a site. -/
def sitePoint (j : Fin D.numSites) : ℂ :=
  (D.curve (D.visit j).1.1 (D.visit j).1.2).1

/-- The vertical ellipse of width `ε` at a site. -/
def siteCircle (ε : ℝ) (j : Fin D.numSites) (t : ℝ) : ℂ × ℝ :=
  (D.sitePoint j + ((ε * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * D.direction j,
    D.middle j + D.halfHeight j * Real.sin (2 * Real.pi * t))

/-- The components together with the circles of width `ε` at the sites. -/
def combinedCurve (ε : ℝ) : Fin (D.numComponents + D.numSites) → ℝ → ℂ × ℝ :=
  Fin.addCases D.curve (D.siteCircle ε)

end DescendingDiagram

end BranchedCover
