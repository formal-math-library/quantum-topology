import Canon.Cluster.Scattering.Diagram
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Sign.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Consistent quantum scattering diagrams and the quantum scattering diagram of a seed

The path-ordered product of the quantum wall-crossing automorphisms of a scattering diagram,
consistency for a quantum parameter `q`, and the properties that single out the quantum
scattering diagram of a seed, after Davison and Mandel.

A wall with normal `n₀` carries a power series `f` in one variable `X`, which stands for the
monomial of exponent `p*(n₀)`; in the quantum torus `z ^ m * X ^ j` is
`q ^ (j * ⟨n₀, m⟩) • z ^ (m + j • p*(n₀))`. Crossing the wall acts on the monomial `z ^ m` by
`z ^ m ↦ z ^ m * ∏ j ∈ {1, …, |s|}, f (q ^ (-sgn s * (2 * j - 1)) * X) ^ (± 1)`, where
`s = ⟨n₀, m⟩`. For `q = 1` this is the rule `z ^ m ↦ z ^ m * f ^ (± s)` of Gross, Hacking, Keel
and Kontsevich, and for `f = 1 + X` it is conjugation by a quantum dilogarithm.

## Main definitions

* `Cluster.ScatteringDiagram.IsQuantumConsistent`: the path-ordered product of the quantum
  wall-crossing automorphisms depends only on the end points of the path.
* `Cluster.ScatteringDiagram.IsQuantumClusterDiagram`: the diagram is consistent, contains the
  initial walls, and all its other walls are outgoing.
-/

open scoped ContDiff

namespace Cluster

open Matrix

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The value `⟨n, m⟩ = ∑ j, n j * m j` of `n : ex →₀ ℕ` on the exponent `m`. -/
noncomputable def wallHeight (n : ex →₀ ℕ) (m : ι → ℤ) : ℤ :=
  m ⬝ᵥ wallNormal n

/-- The product `∏ j ∈ {1, …, |s|}, f (q ^ (-sgn s * (2 * j - 1)) * X)`, by which a wall with
function `f` multiplies a monomial of height `s` that crosses it towards the side on which its
own exponent is negative. -/
noncomputable def wallFactor {k : Type*} [CommRing k] (q : kˣ) (f : PowerSeries k) (s : ℤ) :
    PowerSeries k :=
  ∏ j ∈ Finset.range s.natAbs,
    PowerSeries.rescale ((q ^ (-(SignType.sign s : ℤ) * (2 * (j : ℤ) + 1)) : kˣ) : k) f

/-- The series by which a wall multiplies a monomial of height `s` that crosses it with a
velocity of sign `σ` on the normal covector of the wall: `wallFactor` when the monomial moves
towards the side on which its exponent is negative, its inverse when it moves towards the other
side, and `1` when `s = 0`. -/
noncomputable def crossingSeries {k : Type*} [CommRing k] (q : kˣ) (f : PowerSeries k) (s : ℤ)
    (σ : SignType) : PowerSeries k :=
  if σ = SignType.sign s then PowerSeries.invOfUnit (wallFactor q f s) 1 else wallFactor q f s

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The quantum wall-crossing automorphism of a wall `W`, for a crossing with velocity of sign
`σ` on the normal covector of the wall, recorded by its values on monomials: `W.crossing q σ m`
is the series `F` in the variables `X j`, `j ∈ ex`, such that `z ^ m` is mapped to the sum of
the `coeff ν F • z ^ (m + p*(ν))`. Only the multiples `ν = j • n₀` of the normal occur, with the
coefficient of `X ^ j` in `z ^ m * crossingSeries`, where `z ^ m * X ^ j` is
`q ^ (j * ⟨n₀, m⟩) • z ^ (m + j • p*(n₀))`. -/
noncomputable def Wall.crossing (W : Wall B k) (q : kˣ) (σ : SignType) (m : ι → ℤ) :
    MvPowerSeries ex k :=
  fun ν => ∑ j ∈ Finset.range (ν.degree + 1),
    if ν = j • W.normal then
      ((q ^ ((j : ℤ) * wallHeight W.normal m) : kˣ) : k) *
        PowerSeries.coeff j (crossingSeries q W.series (wallHeight W.normal m) σ)
    else 0

/-- The composite of two continuous linear maps of the completed quantum torus that are
recorded by their values on monomials: first `Θ₁`, then `Θ₂`. -/
noncomputable def crossingComp (B : Matrix ι ex ℤ)
    (Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k) : (ι → ℤ) → MvPowerSeries ex k :=
  fun m ν => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν,
    MvPowerSeries.coeff p.1 (Θ₁ m) * MvPowerSeries.coeff p.2 (Θ₂ (m + wallExponent B p.1))

namespace ScatteringDiagram

/-- The paths along which the path-ordered product of a scattering diagram is defined: smooth
immersions `γ` of the interval from `0` to `1` in the complement of the singular locus, with
end points off the support, that are transversal to every wall that they meet. -/
def IsAdmissiblePath (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ 𝔇.singularLocus) ∧ γ 0 ∉ 𝔇.support ∧ γ 1 ∉ 𝔇.support ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ W ∈ 𝔇.walls, γ t ∈ W.support →
      intPairing (wallNormal W.normal) (deriv γ t) ≠ 0

/-- The list `l` enumerates, in the order of time and without repetition, all the pairs of a
time `t` strictly between `0` and `1` and a wall, non-trivial to the order `N`, on which the
path `γ` lies at the time `t`. -/
def IsCrossingList (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ) (N : ℕ)
    (l : List (ℝ × Wall B k)) : Prop :=
  l.Nodup ∧ l.Pairwise (fun x y => x.1 ≤ y.1) ∧
    ∀ x : ℝ × Wall B k, x ∈ l ↔
      0 < x.1 ∧ x.1 < 1 ∧ x.2 ∈ 𝔇.walls ∧ x.2.NontrivialAt N ∧ x.1 ∈ γ ⁻¹' x.2.support

end ScatteringDiagram

/-- The path-ordered product along `γ` of a list of crossings, recorded by its values on
monomials: the composite of the quantum wall-crossing automorphisms of the walls in the list,
the first one applied first, each for the sign of the velocity of `γ` on the normal covector of
its wall. -/
noncomputable def pathOrderedProduct (q : kˣ) :
    (ℝ → ι → ℝ) → List (ℝ × Wall B k) → (ι → ℤ) → MvPowerSeries ex k
  | _, [] => fun _ => 1
  | γ, x :: l => crossingComp B (pathOrderedProduct q γ l)
      (x.2.crossing q (SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1))))

namespace ScatteringDiagram

/-- A scattering diagram is *consistent as a quantum scattering diagram*, for the quantum
parameter `q`, when the path-ordered product of the quantum wall-crossing automorphisms of its
walls depends only on the end points of the path: for two admissible paths with the same end
points, the images of every monomial `z ^ m` under the two products have the same coefficient
at every `X ^ ν`. This coefficient is that of the product over the walls that are non-trivial
to the order of `ν`; the walls that are trivial to this order do not change it.

The automorphisms act on the completed quantum torus, in which the monomial `X` of exponent
`p*(n₀)` satisfies `z ^ m * X ^ j = q ^ (j * ⟨n₀, m⟩) • z ^ (m + j • p*(n₀))`. For `q = 1`
this is the consistency of Gross, Hacking, Keel and Kontsevich.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: Mandel, Scattering diagrams, theta functions, and refined tropical curve counts (2021), Section 2
Convention: crossing a wall `(n₀, f)` towards the side where `n₀` is positive maps `z ^ m` to `z ^ m * ∏ j ∈ {1, …, |s|}, f (q ^ (-sgn s * (2 * j - 1)) * X) ^ (-sgn s)`, `s = ⟨n₀, m⟩`, the other way to the inverse; for a compatible pair `Λ B = d ι` with `z ^ a * z ^ b = v ^ Λ(a, b) • z ^ (a + b)`, `q = v ^ d`. -/
def IsQuantumConsistent (𝔇 : ScatteringDiagram B k) (q : kˣ) : Prop :=
  ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' → γ 0 = γ' 0 → γ 1 = γ' 1 →
    ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
      𝔇.IsCrossingList γ ν.degree l → 𝔇.IsCrossingList γ' ν.degree l' →
        ∀ m : ι → ℤ, MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) =
          MvPowerSeries.coeff ν (pathOrderedProduct q γ' l' m)

end ScatteringDiagram

/-- The wall is the initial wall of the exchangeable index `j`: its normal is the basis vector
`e j`, its support is the whole hyperplane of `e j`, and its wall function is `1 + X`. -/
def Wall.IsInitial (W : Wall B k) (j : ex) : Prop :=
  W.normal = Finsupp.single j 1 ∧ W.support = wallHyperplane (Finsupp.single j 1) ∧
    W.series = 1 + PowerSeries.X

/-- The scattering diagram is a *quantum scattering diagram of the seed* with exchange matrix
`B`, for the quantum parameter `q`: it is consistent as a quantum scattering diagram, it
contains the initial wall of every exchangeable index `j`, the hyperplane `e j ^⊥` with the
function `1 + X`, which acts by conjugation by the quantum dilogarithm of the monomial of
exponent `p*(e j)`, and all its other walls are outgoing. For `q = 1` these are the three
conditions of Theorem 1.12 of Gross, Hacking, Keel and Kontsevich, by which such a diagram
exists and is unique up to equivalence.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: Mandel, Scattering diagrams, theta functions, and refined tropical curve counts (2021), Section 2
Convention: `q` is the quantum parameter of `Cluster.ScatteringDiagram.IsQuantumConsistent`; for a quantum seed with `Λ B = d ι` and `z ^ a * z ^ b = v ^ Λ(a, b) • z ^ (a + b)` it is `v ^ d`. -/
def ScatteringDiagram.IsQuantumClusterDiagram (𝔇 : ScatteringDiagram B k) (q : kˣ) : Prop :=
  𝔇.IsQuantumConsistent q ∧ (∀ j : ex, ∃ W ∈ 𝔇.walls, W.IsInitial j) ∧
    ∀ W ∈ 𝔇.walls, (∀ j : ex, ¬ W.IsInitial j) → ¬ W.IsIncoming

end Cluster
