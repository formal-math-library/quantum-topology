/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.Consistent
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Scattering diagrams in the coordinates of the exponents

Walls, consistent diagrams, broken lines and theta functions of an exchange matrix `B` with rows
`ι` and columns `ex`, written on the space `ℝ ^ ι` whose lattice `ℤ ^ ι` consists of the exponents
`g` of the Laurent monomials `x ^ g`. The positive integers `d j`, `j ∈ ex`, skew-symmetrise `B`:
`d i * B i j = -d j * B j i`. For `a : ex →₀ ℕ` the monomial `ŷ ^ a` is that of the exponent `B a`,
and the walls of functions in `ŷ ^ a` lie in the hyperplane `∑ j, a j * d j * g j = 0`.

The library has the walls of `Cluster.Wall` in coordinates in which this hyperplane is
`∑ j, a j * g j = 0`. The two are compared in the other files of this folder.

## Main definitions

* `Cluster.LatticeWall`, `Cluster.LatticeDiagram`: walls and collections of walls.
* `Cluster.LatticeDiagram.IsConsistent`, `Cluster.LatticeDiagram.IsClusterDiagram`.
* `Cluster.LatticeBrokenLine`: broken lines, as piecewise linear maps on `(-∞, 0]`.
* `Cluster.LatticeDiagram.theta`: theta functions.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A *wall* `(𝔡, f)`: a closed convex rational polyhedral cone `𝔡` of codimension one in the
hyperplane `∑ j, a j * d j * g j = 0` of a primitive vector `a` of natural numbers, and a power
series `f` in the monomial `ŷ ^ a` with constant term `1`.  The cone determines the vector `a`
(`Cluster.LatticeWall.exponent_eq_of_support_eq`). -/
structure LatticeWall (d : ex → ℕ+) (k : Type*) [CommRing k] where
  /-- The cone `𝔡`. -/
  support : Set (ι → ℝ)
  /-- The vector `a`. -/
  exponent : ex →₀ ℕ
  /-- The function `f`, a power series in `ŷ ^ a`. -/
  series : PowerSeries k
  /-- The vector `a` is primitive; in particular it is not zero. -/
  exponent_primitive : Finset.univ.gcd exponent = 1
  /-- The constant term of `f` is `1`. -/
  series_constantCoeff : PowerSeries.constantCoeff series = 1
  /-- The cone lies in the hyperplane of `a`. -/
  support_subset : ∀ g ∈ support, ∑ j : ex, (exponent j * (d j : ℕ) : ℝ) * g j = 0
  /-- The cone is cut out by finitely many inequalities with integral coefficients. -/
  support_polyhedral : ∃ S : Finset (ι → ℤ), support = {g | ∀ c ∈ S, 0 ≤ intPairing c g}
  /-- The cone has codimension one. -/
  support_dim : Module.finrank ℝ (Submodule.span ℝ support) + 1 = Fintype.card ι

namespace LatticeWall

variable {d : ex → ℕ+} {k : Type*} [CommRing k] (W : LatticeWall d k)

/-- The function of a wall as a unit, which has all integral powers. -/
def unit : (PowerSeries k)ˣ where
  val := W.series
  inv := PowerSeries.invOfUnit W.series 1
  val_inv := PowerSeries.mul_invOfUnit _ _ (by rw [W.series_constantCoeff, Units.val_one])
  inv_val := PowerSeries.invOfUnit_mul _ _ (by rw [W.series_constantCoeff, Units.val_one])

/-- The normal `n_𝔡` with non-negative entries: the primitive vector on the ray of the vector with
the entries `a j * d j` at the indices of `ex` and `0` elsewhere. -/
def normal : ι → ℤ :=
  Function.extend Subtype.val (fun j : ex =>
    ((W.exponent j * d j / Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ) : ℕ) : ℤ)) 0

/-- The function of the wall is not `1` modulo the terms of `ŷ`-degree at least `K`. -/
def IsNontrivial (K : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j * W.exponent.degree < K ∧ PowerSeries.coeff j W.series ≠ 0

/-- The action of a crossing of the wall with the velocity `v`: it multiplies `x ^ g` by
`f ^ (n · g)`, a series in `ŷ ^ a`, for the one of the two normals `n` that is negative on `v`. -/
def crossing (v : ι → ℝ) (g : ι → ℤ) : MvPowerSeries ex k :=
  PowerSeries.subst (MvPowerSeries.monomial W.exponent (1 : k))
    (W.unit ^ (-(SignType.sign (intPairing W.normal v) : ℤ) * (W.normal ⬝ᵥ g))).val

/-- The wall is `({g : g j = 0}, 1 + ŷ j)`. -/
def IsInitial (j : ex) : Prop :=
  W.support = {g | g j = 0} ∧ W.exponent = Finsupp.single j 1 ∧ W.series = 1 + PowerSeries.X

/-- The action of a list of crossings, each given by a velocity and a wall, the first one first. -/
def crossingProduct [DecidableEq ι] (B : Matrix ι ex ℤ) :
    List ((ι → ℝ) × LatticeWall d k) → (ι → ℤ) → MvPowerSeries ex k
  | [] => fun _ => 1
  | x :: l => crossingComp B (crossingProduct B l) (x.2.crossing x.1)

end LatticeWall

/-- A collection of walls such that, for every `K`, only finitely many of them have a function that
is not `1` modulo `ŷ`-degree at least `K`. -/
structure LatticeDiagram (d : ex → ℕ+) (k : Type*) [CommRing k] where
  /-- The walls. -/
  walls : Set (LatticeWall d k)
  /-- Finitely many walls are non-trivial to each order. -/
  finite_isNontrivial : ∀ K, {W | W ∈ walls ∧ W.IsNontrivial K}.Finite

namespace LatticeDiagram

variable {d : ex → ℕ+} {k : Type*} [CommRing k] (𝔇 : LatticeDiagram d k)

/-- The points that a path in general position avoids: the relative boundaries of the walls and the
intersections of two walls that have codimension two. -/
def singularLocus : Set (ι → ℝ) :=
  (⋃ W ∈ 𝔇.walls, intrinsicFrontier ℝ W.support) ∪
    ⋃ W₁ ∈ 𝔇.walls, ⋃ W₂ ∈ 𝔇.walls,
      {x | x ∈ W₁.support ∩ W₂.support ∧
        Module.finrank ℝ (Submodule.span ℝ (W₁.support ∩ W₂.support)) + 2 = Fintype.card ι}

/-- A smooth arc in general position: an immersion that avoids the singular locus, is transversal
to every wall that it meets, and begins and ends off the walls. -/
structure IsGeneralArc (γ : ℝ → ι → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  deriv_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0
  notMem_singularLocus : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ 𝔇.singularLocus
  begin_notMem : ∀ W ∈ 𝔇.walls, γ 0 ∉ W.support
  end_notMem : ∀ W ∈ 𝔇.walls, γ 1 ∉ W.support
  transversal : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ W ∈ 𝔇.walls, γ t ∈ W.support →
    intPairing W.normal (deriv γ t) ≠ 0

/-- The list enumerates, in the order of time, the times at which the arc meets a wall whose
function is not `1` modulo `ŷ`-degree at least `K`, each with the wall. -/
structure IsCrossingList (γ : ℝ → ι → ℝ) (K : ℕ) (l : List (ℝ × LatticeWall d k)) : Prop where
  nodup : l.Nodup
  ordered : l.Pairwise fun x y => x.1 ≤ y.1
  mem_iff : ∀ x, x ∈ l ↔
    x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ x.2 ∈ 𝔇.walls ∧ x.2.IsNontrivial K ∧ γ x.1 ∈ x.2.support

variable [DecidableEq ι]

/-- The diagram is *consistent*: along every closed path in general position the product of the
crossings is the identity, modulo `ŷ`-degree at least `K` for every `K`. The path consists of the
smooth arcs `γ 0, …, γ (r - 1)`, and `γ i` runs from `P i` to `P (i + 1)`. -/
def IsConsistent (B : Matrix ι ex ℤ) : Prop :=
  ∀ (K r : ℕ) (P : ℕ → ι → ℝ) (γ : ℕ → ℝ → ι → ℝ) (l : ℕ → List (ℝ × LatticeWall d k)),
    P r = P 0 → (∀ i < r, 𝔇.IsGeneralArc (γ i) ∧ γ i 0 = P i ∧ γ i 1 = P (i + 1) ∧
      𝔇.IsCrossingList (γ i) K (l i)) →
    ∀ (g : ι → ℤ) (ν : ex →₀ ℕ), ν.degree < K →
      MvPowerSeries.coeff ν (LatticeWall.crossingProduct B ((List.range r).flatMap fun i =>
        (l i).map fun x => (deriv (γ i) x.1, x.2)) g) = MvPowerSeries.coeff ν 1

/-- The diagram is consistent, contains the walls `({g : g j = 0}, 1 + ŷ j)`, and the exponent of
`ŷ ^ a` does not lie on any other wall of functions in `ŷ ^ a`. -/
structure IsClusterDiagram (B : Matrix ι ex ℤ) : Prop where
  isConsistent : 𝔇.IsConsistent B
  exists_isInitial : ∀ j : ex, ∃ W ∈ 𝔇.walls, W.IsInitial j
  notMem_support : ∀ W ∈ 𝔇.walls, (∀ j : ex, ¬W.IsInitial j) →
    (fun i => (wallExponent B W.exponent i : ℝ)) ∉ W.support

/-- The monomial `p'` is a term of the product of the monomial `p` with the powers
`f ^ |n_𝔡 · g|` of the functions of the walls through `x`, where `g` is the exponent of `p`. Only
the finitely many walls that are non-trivial to the order of the term enter. -/
def IsTerm (B : Matrix ι ex ℤ) (x : ι → ℝ) (p p' : k × (ι → ℤ)) : Prop :=
  ∃ ν : ex →₀ ℕ, p'.2 = p.2 + wallExponent B ν ∧ p'.1 ≠ 0 ∧
    p'.1 = p.1 * MvPowerSeries.coeff ν
      (∏ᶠ (W : LatticeWall d k)
        (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.IsNontrivial (ν.degree + 1)),
        PowerSeries.subst (MvPowerSeries.monomial W.exponent (1 : k))
          (W.series ^ (W.normal ⬝ᵥ p.2).natAbs))

end LatticeDiagram

variable {d : ex → ℕ+} {k : Type*} [CommRing k]

/-- A *broken line* for `g ≠ 0` that ends at `Q`: a continuous piecewise linear map `γ` on
`(-∞, 0]` in general position, with finitely many maximal intervals of linearity, which carry
monomials `c x ^ g'`. The set `breaks` contains the end points of the intervals before `0`, and the
value of `monomial` at such an end point belongs to the interval before it. -/
@[ext]
structure LatticeBrokenLine (𝔇 : LatticeDiagram d k) (B : Matrix ι ex ℤ) (g : ι → ℤ)
    (Q : ι → ℝ) where
  /-- The map `γ`. -/
  path : Set.Iic (0 : ℝ) → ι → ℝ
  /-- The end points of the intervals of linearity. -/
  breaks : Finset ℝ
  /-- The monomials of the intervals of linearity. -/
  monomial : Set.Iic (0 : ℝ) → k × (ι → ℤ)
  exponent_ne_zero : g ≠ 0
  breaks_neg : ∀ t ∈ breaks, t < 0
  continuous : Continuous path
  path_zero : path ⟨0, Set.self_mem_Iic⟩ = Q
  /-- The path is in general position. -/
  notMem_singularLocus : ∀ t, path t ∉ 𝔇.singularLocus
  /-- Times of one interval have one monomial. -/
  monomial_eq : ∀ s t : Set.Iic (0 : ℝ), (∀ r ∈ breaks, r < s ↔ r < t) → monomial s = monomial t
  /-- The first monomial is `x ^ g`. -/
  monomial_first : ∀ t : Set.Iic (0 : ℝ), (∀ r ∈ breaks, t ≤ r) → monomial t = (1, g)
  /-- The velocity on an interval is minus the exponent of its monomial. -/
  velocity : ∀ s t : Set.Iic (0 : ℝ), (∀ r ∈ breaks, r < s ↔ r < t) →
    path t - path s = -((t : ℝ) - s) • fun i => ((monomial t).2 i : ℝ)
  /-- Two consecutive intervals have different exponents. -/
  exponent_ne : ∀ s t : Set.Iic (0 : ℝ), (s : ℝ) ∈ breaks → s < t → (∀ r ∈ breaks, r ≤ s ∨ t ≤ r) →
    (monomial t).2 ≠ (monomial s).2
  /-- The next monomial is a term of the product of the last one with the functions of the walls
  through the point between the two intervals. -/
  isTerm : ∀ s t : Set.Iic (0 : ℝ), (s : ℝ) ∈ breaks → s < t → (∀ r ∈ breaks, r ≤ s ∨ t ≤ r) →
    𝔇.IsTerm B (path s) (monomial s) (monomial t)

/-- The *theta function* `ϑ_g`, as the function that sends `b` to the coefficient of `x ^ b`: the
sum of the last coefficients of the broken lines for `g` that end at `Q` and whose last exponent is
`b`. For `g = 0` it is `1`. -/
def LatticeDiagram.theta [DecidableEq ι] (𝔇 : LatticeDiagram d k) (B : Matrix ι ex ℤ) (Q : ι → ℝ)
    (g b : ι → ℤ) : k :=
  if g = 0 then (if b = 0 then 1 else 0)
  else ∑ᶠ γ : LatticeBrokenLine 𝔇 B g Q,
    if (γ.monomial ⟨0, Set.self_mem_Iic⟩).2 = b then (γ.monomial ⟨0, Set.self_mem_Iic⟩).1 else 0

end Cluster
