import Canon.RingTheory.FormalGroup.Height
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.Ideal.Quotient.Defs

noncomputable section

namespace FormalGroup.FGL

variable {R : Type*} [CommRing R] (F : FGL R) (p : ℕ) [hp : Fact p.Prime]

/-- `Ĝ` has *height `≥ n`*: for `n ≥ 1`, `p = 0` in `R` and `[p] : Ĝ → Ĝ` factors through the
`n`-fold relative Frobenius `φⁿ : Ĝ → Ĝ^{(pⁿ)}`, i.e. `[p]_F(t) = T(t ^ pⁿ)` for some power series
`T` (the map `T : Ĝ^{(pⁿ)} → Ĝ`); every formal group has height `≥ 0`.
See more: Lurie, Elliptic cohomology II, Definition 4.4.1.
Catalogue: ht-def-height-of-a-formal-group-4. -/
def HasHeightAtLeast (n : ℕ) : Prop :=
  n ≠ 0 → (p : R) = 0 ∧ ∃ T : PowerSeries R,
    F.toFormalGroup.nSeries p = PowerSeries.expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) T

/-- The `n`-th *Hasse invariant* `v_n` of `Ĝ` of height `≥ n`: for `n ≥ 1`, the map
`T^* : ω_Ĝ → ω_{Ĝ^{(pⁿ)}} ≅ ω_Ĝ^{⊗pⁿ}` induced by the factorisation `[p] = T ∘ φⁿ`, an element of
`ω_Ĝ^{⊗(pⁿ-1)}`; in the coordinate `t` (`ω = R · dt`) it is `T'(0)`, the coefficient of `t` in
`T`. For `n = 0`, `v₀ = p ∈ R`.
See more: Lurie, Elliptic cohomology II, Construction 4.4.9.
Catalogue: ht-con-hasse-invariant. -/
def hasseInvariant (n : ℕ) (h : F.HasHeightAtLeast p n) : R :=
  if hn : n = 0 then (p : R) else PowerSeries.coeff 1 (h hn).2.choose

/-- The `n`-th *Landweber ideal* `I_n ⊆ R` of `Ĝ`: the smallest ideal `J` such that `Ĝ` has height
`≥ n` over `R/J`, here the infimum of all such `J`; a ring map `R → R'` kills `I_n` iff `Ĝ_{R'}`
has height `≥ n` (Proposition 4.4.10). `I₀ = 0`.
See more: Lurie, Elliptic cohomology II, Definition 4.4.11.
Catalogue: ht-def-landweber-ideal. -/
def landweberIdeal (n : ℕ) : Ideal R :=
  sInf {J : Ideal R | ((baseChange (Ideal.Quotient.mk J)).obj F).HasHeightAtLeast p n}

/-- `Ĝ` has *exact height `n`*: it has height `≥ n` and height `< n + 1`, i.e. the `(n + 1)`-st
Landweber ideal is all of `R` (no residue field of `R` over which `Ĝ` has height `≥ n + 1`).
See more: Lurie, Elliptic cohomology II, Definition 4.4.17.
Catalogue: ht-def-exact-height-of-a-formal-group. -/
def HasExactHeight (n : ℕ) : Prop :=
  F.HasHeightAtLeast p n ∧ F.landweberIdeal p (n + 1) = ⊤

/-- The Hasse invariant `v̄_n ∈ R/I_n` of `Ĝ` modulo its `n`-th Landweber ideal: `v_n` of the base
change `Ĝ₀` of `Ĝ` to `R/I_n`, which has height `≥ n` (`h`; Proposition 4.4.10). When `Ĝ`
comes from an `E∞` ring `A` (`R = π₀ A`, `ω = π₂ A` trivialised by the coordinate),
`I_n = I^A_n` and this is the Hasse invariant `v_n ∈ π_{2(pⁿ-1)} A / I^A_n` of `A`.
See more: Lurie, Elliptic cohomology II, Definition 4.5.1.
Catalogue: ht-def-landweber-ideal-2. -/
def hasseInvariantModLandweber (n : ℕ)
    (h : ((baseChange (Ideal.Quotient.mk (F.landweberIdeal p n))).obj F).HasHeightAtLeast p n) :
    R ⧸ F.landweberIdeal p n :=
  hasseInvariant _ p n h

end FormalGroup.FGL

namespace EInfinityRingSpace

universe u

variable {P : Operad.EInfinityPair.{u}}

/-- The `n`-th Landweber ideal `I^Ĝ_n ⊆ π₀ A` of a 1-dimensional formal group `Ĝ` over an `E∞`
ring `A`: the `n`-th Landweber ideal of the formal group `Ĝ₀` over the commutative ring `π₀ A`
(here `R`, a `Pi0Ring` of `A`) determined by `Ĝ` (given here as `G₀`).
See more: Lurie, Elliptic cohomology II, Variant 4.4.13.
See more: Lurie, Elliptic cohomology II, Definition 4.5.1.
Catalogue: ht-def-landweber-ideal-3. -/
def landweberIdeal (A : EInfinityRingSpace P) (R : A.Pi0Ring) (p : ℕ) [Fact p.Prime]
    (G₀ : FormalGroup.FGL R.ring) (n : ℕ) : Ideal R.ring :=
  G₀.landweberIdeal p n

end EInfinityRingSpace
