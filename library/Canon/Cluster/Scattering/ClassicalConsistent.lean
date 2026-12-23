import Canon.Cluster.Scattering.Consistent
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.PNat.Defs

/-!
# Consistent scattering diagrams

A scattering diagram in the sense of Gross, Hacking, Keel and Kontsevich is consistent when the
path-ordered product of its wall-crossing automorphisms along a path depends only on the end
points of the path.

The fixed data have positive multipliers `d i`, so that `N° ⊆ N = ℤ ^ ι` has the basis
`d i • e i`. With `D` the least common multiple of the `d i`, and in the coordinates of
`Cluster.Wall` for this `D`, the lattice `M°` dual to `N°` consists of the `m : ι → ℤ` with
`D ∣ d i * m i` for all `i`. If `n₀'` is the generator of the monoid `ℝ≥0 n₀ ∩ N°`, then
`n₀' = c • n₀` for the least positive `c` with `d i ∣ c * n₀ i` for all `i`, and the automorphism
of a wall with normal `n₀` and function `f` maps `z ^ m`, `m ∈ M°`, to
`z ^ m * f ^ ⟨n₀', m⟩`, where `⟨n₀', m⟩ = c * (∑ i, n₀ i * m i) / D`. For `d = 1` this is the
skew-symmetric case, in which `D = c = 1`.

## Main definition

* `Cluster.ScatteringDiagram.IsConsistent`: the path-ordered product depends only on the end
  points of the path.
-/

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The least common multiple `D` of the multipliers. -/
def multiplierLcm (d : ι → ℕ+) : ℕ :=
  Finset.univ.lcm fun i => (d i : ℕ)

/-- The point with the integer coordinates `m`, in the coordinates for
`D = multiplierLcm d`, lies in the lattice `M°` dual to `N° = ⨁ i, ℤ (d i • e i)`: its values
`d i * m i / D` on the basis of `N°` are integers. -/
def IsMultiplierExponent (d : ι → ℕ+) (m : ι → ℤ) : Prop :=
  ∀ i, (multiplierLcm d : ℤ) ∣ (d i : ℕ) * m i

/-- The matrix `B i j = D * {e j, e i}`, for `D = multiplierLcm d`, is that of the form of fixed
data with the multipliers `d`: the form is integral on `N_uf × N°` and on
`N × (N_uf ∩ N°)`. -/
def HasMultipliers (B : Matrix ι ex ℤ) (d : ι → ℕ+) : Prop :=
  ∀ (i : ι) (j : ex), (multiplierLcm d : ℤ) ∣ (d i : ℕ) * B i j ∧
    (multiplierLcm d : ℤ) ∣ (d j : ℕ) * B i j

/-- The least positive `c` for which `c • n` lies in `N°`, that is, `d j ∣ c * n j` for every
exchangeable index `j`. -/
def normalMultiplier (d : ι → ℕ+) (n : ex →₀ ℕ) : ℕ :=
  Finset.univ.lcm fun j : ex => (d j : ℕ) / (n j).gcd (d j)

/-- The value `⟨c • n, m⟩` on `m ∈ M°` of the generator `c • n` of `ℝ≥0 n ∩ N°`, for a primitive
`n`; the division is exact on `M°`. -/
noncomputable def dualNormalPairing (d : ι → ℕ+) (n : ex →₀ ℕ) (m : ι → ℤ) : ℤ :=
  (normalMultiplier d n : ℤ) * wallHeight n m / (multiplierLcm d : ℤ)

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The wall-crossing automorphism of a wall `W` for the multipliers `d` and a crossing with
velocity of sign `σ` on the normal, recorded by its values on monomials: `z ^ m` is mapped to
`z ^ m * f ^ (-σ * ⟨n₀', m⟩)`, in which the power `X ^ j` of the variable of `f` stands at the
index `j • n₀`. -/
noncomputable def Wall.classicalCrossing (W : Wall B k) (d : ι → ℕ+) (σ : SignType)
    (m : ι → ℤ) : MvPowerSeries ex k :=
  fun ν => ∑ j ∈ Finset.range (ν.degree + 1),
    if ν = j • W.normal then
      PowerSeries.coeff j (crossingSeries 1 W.series (dualNormalPairing d W.normal m) σ)
    else 0

/-- The composite of the wall-crossing automorphisms for the multipliers `d` along a list of
crossings of the path `γ`, the first crossing applied first. -/
noncomputable def classicalPathOrderedProduct (d : ι → ℕ+) :
    (ℝ → ι → ℝ) → List (ℝ × Wall B k) → (ι → ℤ) → MvPowerSeries ex k
  | _, [] => fun _ => 1
  | γ, x :: l => crossingComp B (classicalPathOrderedProduct d γ l)
      (x.2.classicalCrossing d
        (SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1))))

/-- A scattering diagram for fixed data with multipliers `d` is *consistent* when the
path-ordered product of its wall-crossing automorphisms depends only on the end points of the
path: any two paths along which the product is defined and which have the same initial point and
the same final point have the same product.

A wall with normal `n₀` and function `f` maps a monomial `z ^ m`, `m ∈ M°`, to
`z ^ m * f ^ ⟨n₀', m⟩` when the velocity of the path is negative on `n₀`, and to
`z ^ m * f ^ (-⟨n₀', m⟩)` when it is positive; here `n₀'` is the generator of
`ℝ≥0 n₀ ∩ N°`. The paths are the smooth immersions that avoid the singular locus, are transversal
to the walls and have end points off the support. For `d = 1` this is consistency as a quantum
scattering diagram for the quantum parameter `1`. The reading of `B` as the form of fixed data
needs `Cluster.HasMultipliers B d`, under which the crossings keep the exponents in `M°`.

See more: ghkk-canonical-bases-cluster p.21
See more: ghkk-canonical-bases-cluster p.21
Convention: fixed data in the coordinates of `Cluster.Wall`, `D` the lcm of the `d i`, so `B i j = D * {e j, e i}` and `M°` is the `m` with `D ∣ d i * m i`; the product is compared degree by degree in truncations; `B`, `d` without `HasMultipliers B d`, outside the source's domain, get the same formula. -/
def ScatteringDiagram.IsConsistent (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) : Prop :=
  ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' → γ 0 = γ' 0 →
    γ 1 = γ' 1 → ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
      𝔇.IsCrossingList γ ν.degree l → 𝔇.IsCrossingList γ' ν.degree l' →
        ∀ m : ι → ℤ, IsMultiplierExponent d m →
          MvPowerSeries.coeff ν (classicalPathOrderedProduct d γ l m) =
            MvPowerSeries.coeff ν (classicalPathOrderedProduct d γ' l' m)

end Cluster
