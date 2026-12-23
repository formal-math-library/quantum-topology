import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Walls of scattering diagrams

Walls in the sense of Gross, Hacking, Keel and Kontsevich, for fixed data given in coordinates
by the matrix `B` of their skew-symmetric form, with rows `ι` and columns the exchangeable
indices `ex`. Here `N = ℤ ^ ι` with its basis vectors `e i`, and `M_ℝ = ι → ℝ` in the
coordinates dual to this basis, multiplied by a positive integer `D` for which the numbers
`B i j = D * {e j, e i}` are integers. Thus `⟨n, x⟩ = (∑ i, n i * x i) / D`, the hyperplane
`n^⊥` is the set of the points with `∑ i, n i * x i = 0`, and `p*(e j) = {e j, ·}` is the
column `j` of `B`. The set `N⁺` is the set of the non-zero vectors `n : ex →₀ ℕ`, the
combinations of the `e j` with `j` exchangeable, and `p*(n) = B n`. As in the source, walls
exist only under the Injectivity Assumption, that `p*` is injective on `N_uf = ℤ ^ ex`. The
integers `d i` of the fixed data and the lattices `N°` and `M°` do not enter these notions. For fixed data of
skew-symmetric type, where all `d i = 1`, one takes `D = 1`: then `B` is the exchange matrix
and the lattice of exponents is `M = M° = ℤ ^ ι`, with `⟨n, m⟩ = ∑ i, n i * m i`.

## Main definitions

* `Cluster.positiveChamber`: the chamber `C⁺`.
* `Cluster.Wall`: a wall, with its support, its normal and its wall function.
* `Cluster.Wall.IsIncoming`: incoming walls.
-/

namespace Cluster

open Matrix

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The value `∑ i, c i * x i` of an integer covector `c` on a real vector `x`. -/
def intPairing (c : ι → ℤ) (x : ι → ℝ) : ℝ :=
  (Int.cast ∘ c) ⬝ᵥ x

/-- The exponent `p*(n) = B n` attached to `n : ex →₀ ℕ`, a point of `M_ℝ` with integer
coordinates. -/
def wallExponent (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) : ι → ℤ :=
  B *ᵥ (Nat.cast ∘ n)

/-- The vector of `ℤ ^ ι` with the coordinates of `n : ex →₀ ℕ` at the exchangeable indices
and `0` at the other indices: it pairs with `x` to `∑ j, n j * x j`, which is `D * ⟨n, x⟩`. -/
noncomputable def wallNormal (n : ex →₀ ℕ) : ι → ℤ :=
  Function.extend Subtype.val (fun j => (n j : ℤ)) 0

/-- The hyperplane `n^⊥` of `M_ℝ`: the points `x` with `∑ j, n j * x j = 0`, that is, with
`⟨n, x⟩ = 0`. -/
def wallHyperplane (n : ex →₀ ℕ) : Set (ι → ℝ) :=
  {x | intPairing (wallNormal n) x = 0}

/-- The positive chamber `C⁺` of a seed with exchangeable indices `ex`: the points of `M_ℝ` on
which the basis vectors `e j` of `N`, for `j` exchangeable, are non-negative; that is, the
points whose coordinates at the exchangeable indices are non-negative.

See more: ghkk-canonical-bases-cluster p.33
Convention: `M_ℝ = ι → ℝ` in the coordinates of `Cluster.Wall`, dual to the basis `e i` of `N` and multiplied by a positive integer `D`, with `D = 1` for skew-symmetric type, so that `⟨e j, m⟩` is the coordinate `m j` divided by `D`. -/
def positiveChamber (ex : Finset ι) : Set (ι → ℝ) :=
  {x | ∀ j ∈ ex, 0 ≤ x j}

/-- A wall in `M_ℝ = ι → ℝ` for fixed data whose skew-symmetric form has the matrix `B`, over
the ground ring `k`: a primitive `n₀ ∈ N⁺`, a cone `𝔡` contained in the hyperplane `n₀^⊥` and
of the same dimension as this hyperplane, cut out there by finitely many inequalities with
integer coefficients, and a wall function `f = 1 + ∑ j ≥ 1, c j * X ^ j`, where `X` stands for
the monomial of exponent `p*(n₀)`. The integers `d i` and the lattice `N°` of the fixed data do
not enter; for fixed data of skew-symmetric type, where all `d i = 1` and one takes `D = 1`,
the matrix `B` is the exchange matrix and `M = M° = ℤ ^ ι`. The fixed data satisfy the Injectivity
Assumption of the source, that `p*` is injective on `N_uf`: then `p*(n₀) ≠ 0`, the powers of `X`
are different monomials and some strictly convex cone contains all exponents `p*(n)`, `n ∈ N⁺`.

See more: ghkk-canonical-bases-cluster p.19
See more: ghkk-canonical-bases-cluster p.20
See more: ghkk-canonical-bases-cluster p.17
Convention: `N = ℤ ^ ι` with basis `e i`; `M_ℝ = ι → ℝ` in the dual coordinates times a positive integer `D` making `B i j = D * {e j, e i}` integers; so `n^⊥` is `∑ i, n i * x i = 0`, and `p*(e j)` is column `j` of `B`, skew on `ex` as the form is; `f` records the group element by its action on monomials. -/
structure Wall (B : Matrix ι ex ℤ) (k : Type*) [CommRing k] where
  /-- The support `𝔡` of the wall. -/
  support :
    Set (ι → ℝ)
  /-- The normal `n₀ ∈ N⁺` of the wall. -/
  normal :
    ex →₀ ℕ
  /-- The wall function `f`, a power series in the monomial of exponent `p*(n₀)`. -/
  series : PowerSeries k
  /-- The form of the fixed data is skew-symmetric: the rows of `B` at the exchangeable indices
  form a skew-symmetric matrix. -/
  skew : ∀ i j : ex, B i j = -B j i
  /-- The Injectivity Assumption: `p*`, given by the columns of `B`, is injective on
  `N_uf = ℤ ^ ex`. -/
  injective : Function.Injective B.mulVec
  /-- The normal is primitive; in particular it is not zero. -/
  normal_primitive : Finset.univ.gcd normal = 1
  /-- The wall function has constant term `1`. -/
  series_constantCoeff : PowerSeries.constantCoeff series = 1
  /-- The support is a rational polyhedral cone in the hyperplane of the wall: its intersection
  with finitely many closed half-spaces of integer covectors. -/
  support_polyhedral : ∃ S : Finset (ι → ℤ),
    support = wallHyperplane normal ∩ ⋂ a ∈ S, intPairing a ⁻¹' Set.Ici 0
  /-- The support spans a hyperplane of `M_ℝ`: its dimension is the rank minus one. -/
  support_dim : Module.finrank ℝ (Submodule.span ℝ support) + 1 = Fintype.card ι

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A wall is incoming when the exponent `p*(n₀)` of its monomial lies in its support, and
outgoing otherwise.

See more: ghkk-canonical-bases-cluster p.21 -/
def Wall.IsIncoming (W : Wall B k) : Prop :=
  (Int.cast ∘ wallExponent B W.normal) ∈ W.support

end Cluster
