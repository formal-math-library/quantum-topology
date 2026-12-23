import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Cluster.Scattering.PrincipalCoefficients
import Mathlib.Topology.Algebra.Monoid

/-!
# The exponents with finite theta functions and the structure constants of theta functions

The set `Θ` of Gross, Hacking, Keel and Kontsevich, of the exponents whose theta functions are
finite sums, and the structure constants `α(p, q, r)`, sums over pairs of broken lines that end
near `r`.  They define the middle cluster algebra, with a basis indexed by `Θ`.

A general point is one whose coordinates are linearly independent over `ℚ`: it lies on no
rational hyperplane.

## Main definitions

* `Cluster.ThetaTerm`: the terms of a theta function.
* `Cluster.ScatteringDiagram.thetaIndexSet`: the set `Θ` of a seed.
* `Cluster.ScatteringDiagram.brokenLinePairs`: the pairs of broken lines that are counted by a
  structure constant at a point.
* `Cluster.ScatteringDiagram.HasStructureConstant`: the structure constant `α(p, q, r)`.
-/

open Filter Topology

namespace Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A term of the theta function `ϑ_{Q, m}`: a broken line for `m` with end point `Q`, which
contributes its final monomial, or, for `m = 0`, whose theta function is `1`, the one term `1`.

See more: ghkk-canonical-bases-cluster p.40
Convention: the exponent `0` has no broken line and the single term `1`. -/
abbrev ThetaTerm (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (m : ι → ℤ) (Q : ι → ℝ) :=
  MultiplierBrokenLine 𝔇 d m Q ⊕ PLift (m = 0)

namespace ThetaTerm

variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {m : ι → ℤ} {Q : ι → ℝ}

/-- The exponent of a term of a theta function. -/
def exponent : ThetaTerm 𝔇 d m Q → ι → ℤ :=
  Sum.elim MultiplierBrokenLine.finalExponent fun _ => 0

/-- The coefficient of a term of a theta function. -/
def coeff : ThetaTerm 𝔇 d m Q → k :=
  Sum.elim MultiplierBrokenLine.finalCoeff fun _ => 1

end ThetaTerm

namespace ScatteringDiagram

/-- The exponents `m` in `M°` for which only finitely many broken lines end at each general point
of a set `R`, general meaning that the coordinates are linearly independent over `ℚ`. -/
def finiteThetaExponents (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (R : Set (ι → ℝ)) :
    Set (ι → ℤ) :=
  {m | IsMultiplierExponent d m ∧
    ∀ Q ∈ R, LinearIndependent ℚ Q → Finite (MultiplierBrokenLine 𝔇 d m Q)}

/-- The exponents `m` in `M°` for which only finitely many broken lines end at each general point
of the interior of the positive chamber `C⁺` of the data of the diagram. -/
def chamberThetaExponents (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) : Set (ι → ℤ) :=
  𝔇.finiteThetaExponents d (interior (positiveChamber ex))

/-- The set **`Θ`** of Gross, Hacking, Keel and Kontsevich of the seed with the matrix `B` and the
multipliers `d`: for the cluster scattering diagram `𝔇` of the data with principal coefficients,
the points `m` of `M° ⊕ N` such that only finitely many broken lines for `m` end at a general
point of the interior of the cluster chamber `C⁺` of the seed.  By Proposition 7.1 of the source
one general point there will do, and any cluster chamber gives the same set.

See more: ghkk-canonical-bases-cluster p.67
Convention: the chamber `σ` of Definition 7.2 is `C⁺` of the seed, and finiteness is asked at all its general points (some and any agree, Proposition 7.1); general means coordinates linearly independent over `ℚ`; `𝔇` is any representative of the cluster diagram, `k` a field of characteristic `0`. -/
def thetaIndexSet {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {k : Type*} [Field k]
    [CharZero k] {B : Matrix ι ex ℤ} {d : ι → ℕ+}
    (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k)
    (_h : 𝔇.IsClusterDiagram (Sum.elim d d)) : Set (ι ⊕ ι → ℤ) :=
  𝔇.chamberThetaExponents (Sum.elim d d)

/-- The pairs of broken lines with initial exponents `p` and `q`, both with end point `z`, whose
final exponents add up to `r`. For an initial exponent `0`, whose theta function is `1`, the one
term `1` takes the place of a broken line.

See more: ghkk-canonical-bases-cluster p.58
See more: ghkk-canonical-bases-cluster p.40
Convention: the initial exponent `0` has the single final monomial `1`, as the theta function `ϑ_{z, 0}`. -/
def brokenLinePairs (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (z : ι → ℝ) (p q r : ι → ℤ) :
    Set (ThetaTerm 𝔇 d p z × ThetaTerm 𝔇 d q z) :=
  {x | x.1.exponent + x.2.exponent = r}

/-- The element `c` is the **structure constant** `α(p, q, r)` of the theta functions: at every
general point `z` sufficiently close to `r` the pairs of broken lines with initial exponents `p`
and `q` that end at `z` and whose final exponents add up to `r` are finitely many, and the
products of their two final coefficients add up to `c`. Thus `α(p, q, r)` is the coefficient of
`ϑ_r` in the product `ϑ_p * ϑ_q`.

See more: ghkk-canonical-bases-cluster p.59
See more: ghkk-canonical-bases-cluster p.58
Convention: a general point has coordinates linearly independent over `ℚ`; a predicate, since that there is such a value, independent of `z`, is a theorem; `r` is the point with the same coordinates. -/
def HasStructureConstant (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (p q r : ι → ℤ) (c : k) :
    Prop :=
  ∀ᶠ z in 𝓝 (fun i => (r i : ℝ)), LinearIndependent ℚ z →
    (𝔇.brokenLinePairs d z p q r).Finite ∧
      ∑ᶠ x ∈ 𝔇.brokenLinePairs d z p q r, x.1.coeff * x.2.coeff = c

end ScatteringDiagram

end Cluster
