/-
Lagrangian solid tori in submanifolds of a vector space, and their relative homology.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.AlgebraicTopology.RelativeHomology
import Mathlib.Analysis.Complex.Exponential

/-!
# Parametrised Lagrangian solid tori

A solid torus `S¹ × ℝ²` in a vector space is parametrised by a map of `ℝ × ℂ` of period `2π` in
the first variable.

## Main definitions

* `ConifoldTransition.IsProperSolidTorus`: proper smooth embeddings of `S¹ × ℝ²`.
* `ConifoldTransition.IsLagrangianImmersion`: immersions whose tangent spaces are their own
  orthogonals for a two-form.
* `ConifoldTransition.IsExactPullback`: maps that pull a one-form back to an exact one.
* `ConifoldTransition.IsAsymptoticToCone`: solid tori exponentially asymptotic to the cone over a
  Legendrian torus of the unit cotangent bundle of the three-sphere.
* `ConifoldTransition.IsAsymptoticToConeInConifold`: the same in the resolved conifold, whose end
  is the symplectisation by the conifold transition.
* `ConifoldTransition.HasZeroMaslovClass`: solid tori whose phase of `Ω` lifts to an angle.
* `ConifoldTransition.IsGeneratedBySphereAndDisc`: the second relative homology of a pair is free
  on a sphere and a class with boundary generating the first homology of the smaller space.
-/

open scoped ContDiff
open Real AlgebraicTopology

noncomputable section

universe u

namespace ConifoldTransition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `i` of `ℝ × ℂ` is a proper embedding of `S¹ × ℝ²` into `V`: it is smooth, of period
`2π` in the first variable, an immersion, injective up to the period, and only a bounded part of
`[0, 2π] × ℂ` goes into each ball.  Its image is then a closed submanifold diffeomorphic to
`S¹ × ℝ²`.

See more: standard textbooks
Convention: the circle is `ℝ / 2πℤ` and the plane is `ℂ`; proper is meant in `V`, which is the same as proper in any closed subset of `V` containing the image. -/
def IsProperSolidTorus (i : ℝ × ℂ → V) : Prop :=
  ContDiff ℝ ∞ i ∧ (∀ t v, i (t + 2 * π, v) = i (t, v)) ∧
    (∀ x, Function.Injective (fderiv ℝ i x)) ∧
    (∀ x y, i x = i y → x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * π)) ∧
    ∀ r : ℝ, Bornology.IsBounded {x : ℝ × ℂ | x.1 ∈ Set.Icc 0 (2 * π) ∧ ‖i x‖ ≤ r}

/-- The map `i` is a Lagrangian immersion of `ℝ × ℂ` into a symplectic manifold lying in `V`, with
tangent space `T z` at its point `z` and symplectic form `η`: `i` is smooth with injective
differential, and at every point the image of the differential is its own `η`-orthogonal in the
tangent space of the manifold, that is, it is tangent to the manifold, `η` vanishes on it, and it is
maximal with this property.

See more: standard textbooks
Convention: the symplectic manifold is given by its tangent spaces, as subsets of `V`, and by a form on `V`; for a nondegenerate form and a six-dimensional manifold the condition is that `η` pulls back to zero on the three-dimensional `ℝ × ℂ`. -/
def IsLagrangianImmersion (T : V → Set V) (η : V → V [⋀^Fin 2]→L[ℝ] ℝ) (i : ℝ × ℂ → V) : Prop :=
  ContDiff ℝ ∞ i ∧ ∀ x, Function.Injective (fderiv ℝ i x) ∧
    ∀ w, (w ∈ T (i x) ∧ ∀ u, η (i x) ![fderiv ℝ i x u, w] = 0) ↔ w ∈ Set.range (fderiv ℝ i x)

/-- The pullback of the one-form `l` by the map `i` of `S¹ × ℝ²` is exact: it is the differential
of a function.  For `l` a primitive of a symplectic form this says that a Lagrangian `i` is exact.

See more: standard textbooks
Convention: functions on `S¹ × ℝ²` are functions of `ℝ × ℂ` of period `2π` in the first variable. -/
def IsExactPullback (l : V → V [⋀^Fin 1]→L[ℝ] ℝ) (i : ℝ × ℂ → V) : Prop :=
  ∃ g : ℝ × ℂ → ℝ, (∀ t v, g (t + 2 * π, v) = g (t, v)) ∧ Differentiable ℝ g ∧
    ∀ x u, fderiv ℝ g x u = l (i x) ![fderiv ℝ i x u]

/-- The solid torus `i` in the symplectisation `T^*S³ ∖ S³` of the unit cotangent bundle of `S³`
is asymptotically Legendrian at infinity with limit `Λ`: its end, as a subset, is asymptotic to
the symplectisation `ℝ × Λ` of the Legendrian torus `Λ`, exponentially in the symplectisation
coordinate.

The end of `i` has a parametrisation `j` of the following kind: for every `r` the image under
either of `i`, `j` of some `|v| > r'` lies in the image under the other of `|v| > r`.  For
`|v| > R` with some `R`, `j` is smooth, has period `2π` in the first variable and lies in the
symplectisation.  The torus `Λ` lies in the unit cotangent bundle and has a parametrisation `Z` by
`(θ, φ)` on whose velocities the Liouville form vanishes, and the point of `(θ, e^{s + iφ})` of
`j`, moved back by the Liouville flow for time `s`, differs from `Z (θ, φ)` by at most
`C e^{-δ s}` with every derivative for `e^s > R`, for a `δ > 0`.  How `i` parametrises its image,
and what it does on a compact set of `v`, does not matter.

See more: ekholm-shende-skeins-branes p.44
Convention: closeness is asked of all derivatives in `(θ, φ, s)` for some parametrisation of the end, `s = log |v|` being the symplectisation coordinate, with some rate `δ > 0`; the adjective only: that `i` is Lagrangian is `IsLagrangianImmersion`, asked apart. -/
def IsAsymptoticToCone (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
    (∀ r : ℝ, ∃ r' : ℝ,
      i '' {x | r' < ‖x.2‖} ⊆ j '' {x | r < ‖x.2‖} ∧
        j '' {x | r' < ‖x.2‖} ⊆ i '' {x | r < ‖x.2‖}) ∧
  ∃ R > 0, (∀ x : ℝ × ℂ, R < ‖x.2‖ → j x ∈ cotangentSphere ∧ (j x).2 ≠ 0) ∧
    (∀ (t : ℝ) (v : ℂ), R < ‖v‖ → j (t + 2 * π, v) = j (t, v)) ∧
    ContDiffOn ℝ ∞ j {x | R < ‖x.2‖} ∧
  ∃ (δ : ℝ) (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
    0 < δ ∧ ContDiff ℝ ∞ Z ∧
    (∀ a b, Z (a + 2 * π, b) = Z (a, b) ∧ Z (a, b + 2 * π) = Z (a, b)) ∧
    (∀ x, Function.Injective (fderiv ℝ Z x)) ∧
    (∀ x y, Z x = Z y →
      ∃ k l : ℤ, x.1 - y.1 = k * (2 * π) ∧ x.2 - y.2 = l * (2 * π)) ∧
    (∀ x, Z x ∈ cotangentSphere ∧ ‖(Z x).2‖ = 1) ∧
    (∀ x u, liouvilleOneForm (Z x) ![fderiv ℝ Z x u] = 0) ∧
    Set.range Z = Λ ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ θ φ s : ℝ, R < Real.exp s →
      ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ =>
          liouvilleFlow (-x.2.2) (j (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) -
            Z (x.1, x.2.1))
        (θ, φ, s)‖ ≤ C * Real.exp (-δ * s)

/-- The solid torus `i` in the resolved conifold `X` is asymptotically Legendrian at infinity with
limit `Λ`: the end of `X` is the symplectisation of the unit cotangent bundle by the conifold
transition, and the end of `i` is carried over from a torus there that is asymptotic to the
symplectisation of `Λ`.

See more: ekholm-shende-skeins-branes p.44
Convention: the end of `i` is its part with `|v| > R` for some `R`, which is the transition of the torus in `T^*S³ ∖ S³`; the transition is injective there, so that torus is unique far out. -/
def IsAsymptoticToConeInConifold (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : Prop :=
  ∃ G, IsAsymptoticToCone Λ G ∧ ∃ R, ∀ x : ℝ × ℂ, R < ‖x.2‖ → conifoldMap (G x) = i x

/-- The Maslov class of the solid torus `i` in the resolved conifold is zero: `i` is smooth, takes
values in the resolved conifold and has period `2π` in `t`, the holomorphic volume form is nonzero
on its tangent frame `(∂_t, ∂_x, ∂_y)` and its phase there has a continuous
real lift of period `2π` in `t`.

See more: ekholm-shende-skeins-branes p.13
Convention: the Maslov class is that of the squared phase of `Ω`; as `S¹ × ℝ²` is oriented by this frame, its vanishing is the lifting of the phase itself; meant for Lagrangians, on whose frames `Ω` does not vanish, and read the same for any totally real solid torus. -/
def HasZeroMaslovClass (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : Prop :=
  ContDiff ℝ ∞ i ∧ (∀ x, i x ∈ resolvedConifold) ∧ (∀ t v, i (t + 2 * π, v) = i (t, v)) ∧
  ∃ θ : ℝ × ℂ → ℝ, Continuous θ ∧ (∀ t v, θ (t + 2 * π, v) = θ (t, v)) ∧
    ∀ x, let Ω := holomorphicVolume (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1),
        fderiv ℝ i x (0, Complex.I)]
      Ω ≠ 0 ∧ Ω = (‖Ω‖ : ℂ) * Complex.exp (θ x * Complex.I)

/-- For subspaces `P, L` of `X`, with `P` a sphere and `H₁(L)` infinite cyclic in the intended
use: the relative group `H₂(X, L; ℤ)` is free of rank two on the image of a generator of
`H₂(P; ℤ)` and a class whose boundary generates the infinite cyclic group `H₁(L; ℤ)`.

See more: ekholm-shende-skeins-branes p.39
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.14.
See more: Miller, Lectures on Algebraic Topology, Definition 8.6; Sossinsky, Topology-2; Ranicki,
Algebraic and Geometric Surgery, Definition 3.21
Convention: the inclusions of `P` and `L` in `X` are arguments; `H₂(P)` is the homology of the pair `(P, ∅)`. -/
def IsGeneratedBySphereAndDisc {M : Type u} [TopologicalSpace M] (X P L : Set M) (hP : P ⊆ X)
    (hL : L ⊆ X) : Prop :=
  ∃ (e : relativeHomology ℤ X L hL 2 ≃ₗ[ℤ] ℤ × ℤ)
    (g : relativeHomology ℤ P ∅ (Set.empty_subset P) 2) (b : relativeHomology ℤ X L hL 2),
    (∀ c, ∃ k : ℤ, k • g = c) ∧
      e ((relativeHomology.map ℤ (ContinuousMap.id M) (Set.empty_subset P) hL hP
        (Set.mapsTo_empty _ _) 2).hom g) = (1, 0) ∧
      e b = (0, 1) ∧
      Function.Bijective fun k : ℤ => k • (relativeHomology.boundary ℤ X L hL 1).hom b

end ConifoldTransition
