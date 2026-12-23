import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Cluster.Scattering.Theta

/-!
# Theta functions for fixed data with multipliers

Broken lines and theta functions of Gross, Hacking, Keel and Kontsevich for fixed data whose
multipliers `d i` need not be `1`.  A line that carries the monomial `c z ^ m`, `m ∈ M°`, and
bends on walls with normal `n₀` takes a term of `c z ^ m * ∏ f ^ |⟨n₀', m⟩|`, where `n₀'` is the
generator of `ℝ≥0 n₀ ∩ N°`.  For `d = 1` these are the broken lines and theta functions of
`Canon.Cluster.Scattering.Theta`.

## Main definitions

* `Cluster.MultiplierBrokenLine`: the broken lines.
* `Cluster.ScatteringDiagram.multiplierTheta`: the coefficients of the theta functions.
-/

namespace Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

namespace ScatteringDiagram

/-- The monomial `c' • z ^ m'` is a term, other than `c • z ^ m` itself, of
`c • z ^ m * ∏ f ^ |⟨n₀', m⟩|`, the product over the walls through the point `x`, which all have
the normal `n₀`.  To the order of the term only finitely many of them differ from `1`, and only
these enter the product. -/
def IsMultiplierBend (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (x : ι → ℝ) (c : k) (m : ι → ℤ)
    (c' : k) (m' : ι → ℤ) : Prop :=
  ∃ n : ex →₀ ℕ, (∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n) ∧
    ∃ j : ℕ, 0 < j ∧ m' = m + j • wallExponent B n ∧
      c' = c * PowerSeries.coeff j
        (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
          W.series ^ (dualNormalPairing d n m).natAbs) ∧
      c' ≠ 0

end ScatteringDiagram

/-- A *broken line* of the scattering diagram `𝔇` for fixed data whose form has the matrix `B`
and whose multipliers are `d`, for an exponent `m₀ ∈ M° \ {0}` and with end point `Q` off the
support.  Its path runs over `(-∞, 0]`, avoids the singular locus, ends at `Q` and has the
velocity minus the exponent of the monomial that it carries.  It starts with `z ^ m₀`, and at
each bend the monomial becomes a term of another exponent of `c z ^ m * ∏ f ^ |⟨n₀', m⟩|`, the
product over the walls through the point, `n₀'` the primitive element of `N°` on the ray of their
normal.

See more: ghkk-canonical-bases-cluster p.39
See more: ghkk-canonical-bases-cluster p.40
Convention: `B` and `d` come from one fixed data (`Cluster.HasMultipliers`; no lines otherwise), with coordinates as in `Cluster.ScatteringDiagram.IsConsistent`; a path is its bend times and monomials; walls through a regular point share a normal; a term is non-zero; `k` any commutative ring. -/
structure MultiplierBrokenLine (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (m₀ : ι → ℤ)
    (Q : ι → ℝ) where
  /-- The bends: time, and coefficient and exponent of the monomial after the bend. -/
  bends : List (ℝ × k × (ι → ℤ))
  /-- The initial exponent is not zero. -/
  initial_ne_zero : m₀ ≠ 0
  /-- The initial exponent lies in `M°`. -/
  initial_mem : IsMultiplierExponent d m₀
  /-- The matrix is that of the form of fixed data with the multipliers `d`: it fixes the
  denominator of the coordinates, the least common multiple of the `d i`. -/
  hasMultipliers : HasMultipliers B d
  /-- The end point is not on a wall. -/
  endpoint_notMem : Q ∉ 𝔇.support
  /-- The times of the bends increase. -/
  times_increasing : bends.Pairwise (fun a b => a.1 < b.1)
  /-- The bends happen before the time `0`. -/
  times_neg : ∀ b ∈ bends, b.1 < 0
  /-- At each bend the exponent changes, and the new monomial is a term of the wall-crossing
  image of the old one at the bend point. -/
  bend_rule : List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
      𝔇.IsMultiplierBend d (brokenPath m₀ (bends.map fun b => (b.1, b.2.2)) Q b.1)
        a.2.1 a.2.2 b.2.1 b.2.2)
    ((0, 1, m₀) :: bends)
  /-- The path does not meet the singular locus. -/
  avoids_singularLocus : ∀ t ≤ 0, brokenPath m₀ (bends.map fun b => (b.1, b.2.2)) Q t ∉
    𝔇.singularLocus

namespace MultiplierBrokenLine

variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {m₀ : ι → ℤ} {Q : ι → ℝ}

/-- The coefficient `c(γ)` of the monomial on the last segment of a broken line. -/
def finalCoeff (γ : MultiplierBrokenLine 𝔇 d m₀ Q) : k :=
  (γ.bends.getLast?.map fun b => b.2.1).getD 1

/-- The exponent `F(γ)` of the monomial on the last segment of a broken line. -/
def finalExponent (γ : MultiplierBrokenLine 𝔇 d m₀ Q) : ι → ℤ :=
  (γ.bends.getLast?.map fun b => b.2.2).getD m₀

end MultiplierBrokenLine

/-- The *theta function* `ϑ_{Q, m₀}` of a scattering diagram for fixed data with multipliers `d`,
given by its coefficients: the coefficient of `z ^ a` is the sum of the final coefficients
`c(γ)` of the broken lines `γ` for `m₀` with end point `Q` and final exponent `a`.  For `m₀ = 0`
it is `1`.

See more: ghkk-canonical-bases-cluster p.40
Convention: coefficients, no completed ring; for `m₀ ≠ 0` all `0` if `Q` is on a wall, `m₀` outside `M°` or `B`, `d` not from one fixed data (`Cluster.HasMultipliers`), all outside the source's domain; finitely many lines share a final exponent, by the Injectivity Assumption of every wall. -/
noncomputable def ScatteringDiagram.multiplierTheta (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+)
    (Q : ι → ℝ) (m₀ : ι → ℤ) (a : ι → ℤ) : k :=
  if m₀ = 0 then (if a = 0 then 1 else 0)
  else ∑ᶠ γ : MultiplierBrokenLine 𝔇 d m₀ Q, if γ.finalExponent = a then γ.finalCoeff else 0

end Cluster
