import Canon.AlgebraicTopology.Chromatic.Height
import Canon.RingTheory.FormalGroup.Height.Field

noncomputable section

namespace FormalGroup.FGL

variable {R : Type*} [CommRing R]

/-- The Verschiebung `V : Ĝ^{(p)} → Ĝ` of a 1-dimensional formal group `Ĝ` (a formal group law
`F` in a coordinate `t`) over a commutative `𝔽_p`-algebra `R`: the map with `[p] = V ∘ φ_Ĝ`, `φ_Ĝ`
the relative Frobenius `t ↦ t ^ p`. In the coordinate it is the series `V(t) = Σ_k c_{pk} t ^ k`,
`c_j` the coefficient of `t ^ j` in the `p`-series `[p]_F(t)`, the unique series with
`[p]_F(t) = V(t ^ p)`.
See more: Lurie, Elliptic cohomology II, Example 4.4.7, unnumbered.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 76, prose.
Catalogue: ht-def-verschiebung. -/
def verschiebung (F : FGL R) (p : ℕ) [Fact p.Prime] (_hR : (p : R) = 0) : PowerSeries R :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (p * k) (F.toFormalGroup.nSeries p)

open IsLocalRing in
/-- The height `h ∈ {1, 2, …, ∞}` of a formal group `G` (a formal group law `F`) over a local
ring `R` of residue characteristic `p`: the `p`-series satisfies
`[pᵐ](t) ≡ ε t^{p^{mh}} + (higher terms) mod 𝔪_R` with `ε` a unit. It is the height of the
reduction of `F` to the residue field `R/𝔪_R`, the largest `h` with `p ^ h ≤ ord [p](t)` there,
and `∞` if `[p](t) ≡ 0 mod 𝔪_R`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, Example 9.7, unnumbered
definition embedded in the example.
Catalogue: ht-def-height-of-a-formal-group. -/
def height [IsLocalRing R] (F : FGL R) (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] : ℕ∞ :=
  ((baseChange (residue R)).obj F).toFormalGroup.height p

/-- A 1-dimensional formal group `Ĝ` (a formal group law `F`) over `R` *has height `< n`*: its
`n`-th Landweber ideal `I_n` is all of `R`; equivalently, `Ĝ` has height `≥ n` over no nonzero
quotient of `R`, and over no residue field of `R`.
See more: Lurie, Elliptic cohomology II, Definition 4.4.16.
Catalogue: ht-def-height-of-a-formal-group-5. -/
def HasHeightLessThan (F : FGL R) (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  F.landweberIdeal p n = ⊤

end FormalGroup.FGL

namespace EInfinityRingSpace

universe u

variable {P : Operad.EInfinityPair.{u}}

/-- A 1-dimensional formal group `Ĝ` over an `E∞` ring `A` *has height `< n`*: the `n`-th
Landweber ideal `I^Ĝ_n ⊆ π₀ A` is all of `π₀ A`. Here `π₀ A` is the ring `R` and `Ĝ` is given by
its formal group `G₀` over `π₀ A`. Equivalently, no point `x ∈ |Spec A|` has fibre `Ĝ_{κ(x)}` of
height `≥ n` over the residue field `κ(x)`.
See more: Lurie, Elliptic cohomology II, Definition 4.4.16.
Catalogue: ht-def-height-of-a-formal-group-5. -/
def HasHeightLessThan (A : EInfinityRingSpace P) (R : A.Pi0Ring) (p : ℕ) [Fact p.Prime]
    (G₀ : FormalGroup.FGL R.ring) (n : ℕ) : Prop :=
  A.landweberIdeal R p G₀ n = ⊤

end EInfinityRingSpace
