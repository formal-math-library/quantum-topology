/-
Links in symmetric position for the standard three-fold covering, and surgery along their tubes.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Standard
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Links in symmetric position

In the coordinates `(s, θ)` with `z = 2 cos s` the standard covering is `(s, θ) ↦ (3 s, θ)`, and
the strip `0 < Re s < π` has the two point reflections about `s = 2π/3` and `s = π/3` over the
two branch circles.  A lifted link has components that are invariant under one of them, with the
half between the two fixed points in the fundamental domain `Im s > 0`, `π/3 < Re s < 2π/3`.  Its
image under the covering is then a family of disjoint arcs with ends on the branch circles.

A tube of such a component that commutes with the reflection covers a ball twice; surgery along
the tubes is given by open gluing maps, without a smooth structure.

## Main definitions

* `BranchedCover.cosPoint`: the coordinates `(s, θ)`.
* `BranchedCover.tubeFold`: the quotient of `ℝ × ℂ` by `(t, z) ↦ (-t, z̄)` and the period, as a
  map onto `ℝ × ℂ`.
* `BranchedCover.LiftedLink`, `BranchedCover.LiftedLink.Tubes`.
* `BranchedCover.IsOpenFilling`: surgery along open tubes, topologically.
-/

open Metric Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

/-- The point with `z = 2 cos s` at the angle `θ`. -/
def cosPoint (q : ℂ × ℝ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  axisPoint (2 * Complex.cos q.1, q.2)

/-- In the coordinates `(s, θ)` the covering is `s ↦ 3 s`. -/
theorem cubicCover_cosPoint (q : ℂ × ℝ) :
    cubicCover (cosPoint q) = cosPoint (3 * q.1, q.2) := by
  rw [cosPoint, cubicCover_axisPoint, cubic_two_mul_cos, cosPoint]

/-- The map `(t, a + ib) ↦ (a, cos (2πt + ib))`, whose fibres are the orbits of the period and of
`(t, z) ↦ (-t, z̄)`. -/
def tubeFold (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.2.re, Complex.cos ((2 * Real.pi * p.1 : ℝ) + (p.2.im : ℂ) * Complex.I))

/-- The involution `(t, z) ↦ (-t, z̄)` of the solid torus. -/
def tubeFlip (p : ℝ × ℂ) : ℝ × ℂ :=
  (-p.1, conj p.2)

/-- The folding map does not see the involution. -/
theorem tubeFold_tubeFlip (p : ℝ × ℂ) : tubeFold (tubeFlip p) = tubeFold p := by
  refine Prod.ext (by simp [tubeFold, tubeFlip]) ?_
  show Complex.cos _ = Complex.cos _
  rw [← Complex.cos_neg]
  congr 1
  simp [tubeFlip]
  ring

/-- The centre of a component: `2π/3` over the branch circle `z = 2` downstairs and `π/3` over
the other one. -/
def reflectCentre (side : Bool) : ℝ :=
  if side then 2 * Real.pi / 3 else Real.pi / 3

/-- The linear part of the reflections: a vector `(v, h)` goes to `(-v, h)`. -/
def reflectVec (v : ℂ × ℝ) : ℂ × ℝ :=
  (-v.1, v.2)

/-- Closed curves in symmetric position for the standard three-fold covering: each is invariant,
its parameter reversed, under the reflection about its centre, runs between its two fixed points
in the fundamental domain, and the halves in the fundamental domain are disjoint and embedded. -/
structure LiftedLink where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The branch circle on which each component folds. -/
  side : Fin numComponents → Bool
  /-- The components, of period `1`. -/
  curve : Fin numComponents → ℝ → ℂ × ℝ
  contDiff_curve : ∀ i, ContDiff ℝ ∞ (curve i)
  periodic_curve : ∀ i, Periodic (curve i) 1
  deriv_curve_ne_zero : ∀ i t, deriv (curve i) t ≠ 0
  curve_neg : ∀ i t,
    curve i (-t) = (2 * (reflectCentre (side i) : ℂ) - (curve i t).1, (curve i t).2)
  im_pos : ∀ i, ∀ t ∈ Ioo (0 : ℝ) (1 / 2), 0 < (curve i t).1.im
  re_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
    (curve i t).1.re ∈ Ioo (Real.pi / 3) (2 * Real.pi / 3)
  height_mem : ∀ i t, (curve i t).2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  eq_imp : ∀ i j, ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
    curve i t = curve j u → i = j ∧ t = u
  ends_injective : Injective fun e : Fin numComponents × Bool =>
    (curve e.1 (if e.2 then 0 else 1 / 2)).2

namespace LiftedLink

variable (L : LiftedLink)

/-- Two fields along each component which with its velocity span space and which the reflection
carries to themselves, the second with its sign changed. -/
structure Tubes where
  /-- The field in the real direction of the disc. -/
  first : Fin L.numComponents → ℝ → ℂ × ℝ
  /-- The field in the imaginary direction of the disc. -/
  second : Fin L.numComponents → ℝ → ℂ × ℝ
  contDiff_first : ∀ i, ContDiff ℝ ∞ (first i)
  contDiff_second : ∀ i, ContDiff ℝ ∞ (second i)
  periodic_first : ∀ i, Periodic (first i) 1
  periodic_second : ∀ i, Periodic (second i) 1
  first_neg : ∀ i t, first i (-t) = reflectVec (first i t)
  second_neg : ∀ i t, second i (-t) = -reflectVec (second i t)
  independent : ∀ i t, LinearIndependent ℝ ![deriv (L.curve i) t, first i t, second i t]

variable {L}

/-- The affine tube along a component. -/
def Tubes.map (T : L.Tubes) (i : Fin L.numComponents) (p : ℝ × ℂ) : ℂ × ℝ :=
  L.curve i p.1 + p.2.re • T.first i p.1 + p.2.im • T.second i p.1

/-- The tube of radius `ρ` with `n` turns, on all of `ℝ × ℂ`, in the sphere. -/
def Tubes.sphereTube (T : L.Tubes) (ρ : ℝ) (n : Fin L.numComponents → ℤ)
    (i : Fin L.numComponents) (p : ℝ × ℂ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  cosPoint (T.map i (p.1, ((ρ / Real.sqrt (1 + ‖p.2‖ ^ 2) : ℝ) : ℂ) * p.2 *
    Complex.exp ((2 * Real.pi * n i * p.1 : ℝ) * Complex.I)))

/-- The radius is good: the thin tubes lie in the coordinate box, are immersed, meet one another
and the branch circles only as the symmetry requires, also after the covering. -/
structure Tubes.IsGoodRadius (T : L.Tubes) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  mem_box : ∀ i p, ‖p.2‖ ≤ ρ →
    (T.map i p).1.re ∈ Ioo 0 Real.pi ∧ (T.map i p).2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  deriv_bijective : ∀ i p, ‖p.2‖ ≤ ρ → Bijective (fderiv ℝ (T.map i) p)
  eq_imp : ∀ i j p q, ‖p.2‖ ≤ ρ → ‖q.2‖ ≤ ρ →
    cubicCover (cosPoint (T.map i p)) = cubicCover (cosPoint (T.map j q)) →
      i = j ∧ ((q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) ∨ (q.2 = conj p.2 ∧ ∃ k : ℤ, q.1 = -p.1 + k))
  mem_branch_iff : ∀ i p, ‖p.2‖ ≤ ρ →
    (cubicCover (cosPoint (T.map i p)) ∈ cubicBranch ↔ p.2.im = 0 ∧ ∃ k : ℤ, 2 * p.1 = k)

end LiftedLink

/-- The maps `ψ` and `σ` present `M` as the surgery on the open tubes `τ` in which the two angles
are exchanged, topologically: `ψ` embeds the complement of the cores, each `σ i` is a solid torus
glued to the punctured `i`-th tube, and the new cores fill up the rest. -/
structure IsOpenFilling {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (τ : ι → ℝ × ℂ → X) (ψ : X → M) (σ : ι → ℝ × ℂ → M) : Prop where
  isOpenEmbedding :
    Topology.IsOpenEmbedding ((⋃ i, range fun t => τ i (t, 0))ᶜ.domRestrict ψ)
  isLocalHomeomorph : ∀ i, IsLocalHomeomorph (σ i)
  periodic : ∀ i t z, σ i (t + 1, z) = σ i (t, z)
  gluing : ∀ i t u, ∀ r : ℝ, 0 < r →
    σ i (t, r * Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)) =
      ψ (τ i (u, r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)))
  core_eq_imp : ∀ i j s t, σ i (s, 0) = σ j (t, 0) → i = j ∧ ∃ k : ℤ, t = s + k
  core_notMem : ∀ i t, σ i (t, 0) ∉ ψ '' (⋃ i, range fun t => τ i (t, 0))ᶜ
  cover : ∀ x, x ∈ ψ '' (⋃ i, range fun t => τ i (t, 0))ᶜ ∨ ∃ i t, σ i (t, 0) = x

end BranchedCover
