import Canon.Cluster.Scattering.Consistent
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Quantum broken lines and quantum theta functions

Broken lines of a scattering diagram for a quantum parameter `q` and the quantum theta
functions that they define, after Davison and Mandel: the broken lines and theta functions of
Gross, Hacking, Keel and Kontsevich, with the quantum wall-crossing automorphisms of
`Canon.Cluster.Scattering.Consistent` at the bends.

A broken line is recorded by the list of its bends. Between two bends it moves with velocity
minus the exponent of the monomial that it carries, and it ends at the point `Q` at time `0`.

## Main definitions

* `Cluster.QuantumBrokenLine`: the quantum broken lines for an exponent `m₀` with end point
  `Q`.
* `Cluster.ScatteringDiagram.quantumTheta`: the coefficients of the quantum theta function
  `ϑ_{Q, m₀}`.
-/

namespace Cluster

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

namespace ScatteringDiagram

/-- The coefficient of `z ^ (m + j • p*(n))` in the image of the monomial `z ^ m` under the
quantum crossing, at the point `x`, of the walls of the diagram through `x`, all of normal `n`,
when `z ^ m` moves towards the side on which its exponent is negative: the coefficient of
`X ^ j` in `z ^ m` times the product of the series `wallFactor` of these walls, where
`z ^ m * X ^ j` is `q ^ (j * ⟨n, m⟩) • z ^ (m + j • p*(n))`. Only the finitely many walls that
are non-trivial to the order of `X ^ j` are taken, the others do not change this coefficient. -/
noncomputable def bendCoeff (𝔇 : ScatteringDiagram B k) (q : kˣ) (x : ι → ℝ) (n : ex →₀ ℕ)
    (m : ι → ℤ) (j : ℕ) : k :=
  ((q ^ ((j : ℤ) * wallHeight n m) : kˣ) : k) *
    PowerSeries.coeff j
      (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
        wallFactor q W.series (wallHeight n m))

/-- The monomial `c' • z ^ m'` is a term, other than `c • z ^ m` itself, of the image of
`c • z ^ m` under the quantum crossing of the walls of the diagram through the point `x`, which
all have the same normal `n`: it is `c • bendCoeff j • z ^ (m + j • p*(n))` for some `j ≥ 1`,
and its coefficient is not zero. -/
def IsBend (𝔇 : ScatteringDiagram B k) (q : kˣ) (x : ι → ℝ) (c : k) (m : ι → ℤ) (c' : k)
    (m' : ι → ℤ) : Prop :=
  ∃ n : ex →₀ ℕ, (∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n) ∧
    ∃ j : ℕ, 0 < j ∧ m' = m + j • wallExponent B n ∧ c' = c * 𝔇.bendCoeff q x n m j ∧ c' ≠ 0

end ScatteringDiagram

/-- The piecewise linear path that ends at `Q` at time `0`, has velocity minus `m₀` before the
first time of the list, and after each time `t` of the list, which is in increasing order, has
velocity minus the exponent listed with `t`. -/
noncomputable def brokenPath (m₀ : ι → ℤ) : List (ℝ × (ι → ℤ)) → (ι → ℝ) → ℝ → ι → ℝ
  | [], Q, t => Q - t • fun i => (m₀ i : ℝ)
  | b :: l, Q, t =>
    if t ≤ b.1 then brokenPath b.2 l Q b.1 + (b.1 - t) • fun i => (m₀ i : ℝ)
    else brokenPath b.2 l Q t

/-- A *quantum broken line* of the scattering diagram `𝔇`, for the quantum parameter `q`, for
the exponent `m₀ ≠ 0` and with end point `Q` off the support of `𝔇`. It is given by its bends
in the order of time: the time `t < 0` of the bend, and the coefficient and the exponent of the
monomial that the line carries after it. Before the first bend the monomial is `z ^ m₀`. The
path runs over `(-∞, 0]` with velocity minus the exponent that it carries, ends at `Q`, avoids
the singular locus, and at each bend the new monomial is a term of the image of the old one
under the quantum wall-crossing automorphism of the walls through the bend point, with a
different exponent. For `q = 1` these are the broken lines of Gross, Hacking, Keel and
Kontsevich.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: Mandel, Scattering diagrams, theta functions, and refined tropical curve counts (2021), Section 2
Convention: the wall-crossing rule is the quantum rule of `Cluster.ScatteringDiagram.IsQuantumConsistent` for `q`; a term is a monomial with non-zero coefficient; off the singular locus the walls through a point have the same normal, and to each order finitely many act, so their product is finite. -/
structure QuantumBrokenLine (𝔇 : ScatteringDiagram B k) (q : kˣ) (m₀ : ι → ℤ) (Q : ι → ℝ) where
  /-- The bends: time, and coefficient and exponent of the monomial after the bend. -/
  bends :
    List (ℝ × k × (ι → ℤ))
  /-- The initial exponent is not zero. -/
  initial_ne_zero : m₀ ≠ 0
  /-- The end point is not on a wall. -/
  endpoint_notMem : Q ∉ 𝔇.support
  /-- The times of the bends increase. -/
  times_increasing : bends.Pairwise (fun a b => a.1 < b.1)
  /-- The bends happen before the time `0`. -/
  times_neg : ∀ b ∈ bends, b.1 < 0
  /-- At each bend the exponent changes, and the new monomial is a term of the wall-crossing
  image of the old one at the bend point. -/
  bend_rule : List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
      𝔇.IsBend q (brokenPath m₀ (bends.map fun b => (b.1, b.2.2)) Q b.1) a.2.1 a.2.2 b.2.1 b.2.2)
    ((0, 1, m₀) :: bends)
  /-- The path does not meet the singular locus. -/
  avoids_singularLocus : ∀ t ≤ 0, brokenPath m₀ (bends.map fun b => (b.1, b.2.2)) Q t ∉
    𝔇.singularLocus

namespace QuantumBrokenLine

variable {𝔇 : ScatteringDiagram B k} {q : kˣ} {m₀ : ι → ℤ} {Q : ι → ℝ}

/-- The path of a broken line, a map from `(-∞, 0]` to `M_ℝ`. -/
noncomputable def path (γ : QuantumBrokenLine 𝔇 q m₀ Q) : ℝ → ι → ℝ :=
  brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q

/-- The coefficient `c(γ)` of the monomial carried by the last segment of a broken line. -/
def finalCoeff (γ : QuantumBrokenLine 𝔇 q m₀ Q) : k :=
  (γ.bends.getLast?.map fun b => b.2.1).getD 1

/-- The exponent `F(γ)` of the monomial carried by the last segment of a broken line. -/
def finalExponent (γ : QuantumBrokenLine 𝔇 q m₀ Q) : ι → ℤ :=
  (γ.bends.getLast?.map fun b => b.2.2).getD m₀

end QuantumBrokenLine

/-- The *quantum theta function* `ϑ_{Q, m₀}` of a scattering diagram, for the quantum parameter
`q`, as the function that sends an exponent `a` to the coefficient of `z ^ a`: the sum of the
final coefficients `c(γ)` over the quantum broken lines `γ` for `m₀` with end point `Q` whose
final exponent `F(γ)` is `a`. For `m₀ = 0` it is `1`. For `q = 1` it is the theta function of
Gross, Hacking, Keel and Kontsevich.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: Mandel, Scattering diagrams, theta functions, and refined tropical curve counts (2021), Section 2
Convention: for `m₀ ≠ 0` the value is `0` where infinitely many broken lines with final exponent `a` have a non-zero final coefficient, and when `Q` lies on a wall. -/
noncomputable def ScatteringDiagram.quantumTheta (𝔇 : ScatteringDiagram B k) (q : kˣ)
    (Q : ι → ℝ) (m₀ : ι → ℤ) (a : ι → ℤ) : k :=
  if m₀ = 0 then (if a = 0 then 1 else 0)
  else ∑ᶠ γ : QuantumBrokenLine 𝔇 q m₀ Q, if γ.finalExponent = a then γ.finalCoeff else 0

end Cluster
