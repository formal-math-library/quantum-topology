import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Weight
import Mathlib.NumberTheory.Divisors

noncomputable section

open CategoryTheory Opposite TopPair SequentialPrespectrum

namespace FormalGroup

/-- `αt⁻¹(X) = Σ_{n ≥ 1} t_{n-1} Xⁿ` over `ℤ[t₁, t₂, …]`, `t₀ = 1`.
See more: Hazewinkel, Formal groups and applications, (34.1.4)-(34.1.5).
Catalogue: ht-con-the-cohomology-theory-mu-t-and-the-universal-isomorphism-ser. -/
def universalIsoSeriesInv : PowerSeries (MvPolynomial ℕ+ ℤ) :=
  PowerSeries.mk fun m => if h : 2 ≤ m then .X ⟨m - 1, by omega⟩ else if m = 1 then 1 else 0

/-- `αt(X)`, the compositional inverse of `αt⁻¹(X)`.
See more: Hazewinkel, Formal groups and applications, (34.1.6)-(34.1.8).
Catalogue: ht-con-euler-classes-and-cohomology-transformation-rt-mu-mu-t-class. -/
def universalIsoSeries : PowerSeries (MvPolynomial ℕ+ ℤ) :=
  universalIsoSeriesInv.substInvOfIsUnit (by
    simp only [universalIsoSeriesInv, PowerSeries.coeff_mk, Nat.not_ofNat_le_one, ↓reduceDIte,
      ↓reduceIte, isUnit_one])

/-- The modified logarithm `mog = f_{U,T}(X) = Σ_{i ≥ 1} f(Tᵢ Xⁱ)` of `f`, `T₁ = 1`, `Tᵢ = t_{i-1}`.
See more: Hazewinkel, Formal groups and applications, (34.1.11).
Catalogue: ht-con-landweber-novikov-operations-2. -/
def modifiedLog {B : Type*} [CommRing B] (f : PowerSeries B) : PowerSeries (MvPolynomial ℕ+ B) :=
  PowerSeries.mk fun m => ∑ d ∈ m.divisors, MvPolynomial.C (PowerSeries.coeff (m / d) f) *
    MvPolynomial.map (Int.castRingHom B) (PowerSeries.coeff d universalIsoSeriesInv) ^ (m / d)

/-- `F_{U,T}(X, Y) = f_{U,T}⁻¹(f_{U,T}(X) + f_{U,T}(Y))`, for `f(X) = X + ⋯`.
See more: Hazewinkel, Formal groups and applications, (34.1.11).
Catalogue: ht-con-landweber-novikov-operations-2. -/
def modifiedLaw {B : Type*} [CommRing B] (f : PowerSeries B) (hf : PowerSeries.coeff 1 f = 1) :
    FGL (MvPolynomial ℕ+ B) :=
  FGL.ofLogarithm (modifiedLog f) (by
    simp only [modifiedLog, PowerSeries.constantCoeff_mk, Nat.divisors_zero,
      Finset.sum_empty]) (by
    simp only [modifiedLog, universalIsoSeriesInv, PowerSeries.coeff_mk, Nat.divisors_one,
      Finset.sum_singleton, Order.lt_one_iff, Nat.div_self, hf,
      Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte, map_one, one_pow, mul_one])

/-- The universal strict isomorphism `α_{U,T}(X) = f_{U,T}⁻¹(f(X)) : F → F_{U,T}`.
See more: Hazewinkel, Formal groups and applications, (34.1.11).
Catalogue: ht-con-landweber-novikov-operations-2. -/
def universalIsoUT {B : Type*} [CommRing B] (f : PowerSeries B) (hf : PowerSeries.coeff 1 f = 1) :
    PowerSeries (MvPolynomial ℕ+ B) :=
  ((modifiedLog f).substInvOfIsUnit (by
    simp only [modifiedLog, universalIsoSeriesInv, PowerSeries.coeff_mk, Nat.divisors_one,
      Finset.sum_singleton, Order.lt_one_iff, Nat.div_self, hf,
      Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte, map_one, one_pow, mul_one,
      isUnit_one])).subst (PowerSeries.map MvPolynomial.C f)

end FormalGroup

namespace ComplexCobordismTheory

/-- The weight `|n| = Σ i nᵢ` of a multi-index `n`; `tⁿ` has degree `-2|n|`.
See more: Hazewinkel, Formal groups and applications, (34.1.4)-(34.1.5).
Catalogue: ht-con-the-cohomology-theory-mu-t-and-the-universal-isomorphism-ser. -/
abbrev indexWeight : (ℕ+ →₀ ℕ) →+ ℕ := Finsupp.weight fun i : ℕ+ => (i : ℕ)

end ComplexCobordismTheory

/-- The Milnor hypersurface `H_{r,s} = {([x], [y]) | Σ_{i ≤ min(r,s)} xᵢ yᵢ = 0} ⊆ ℂPʳ × ℂPˢ`; with
`P = xx*/|x|²`, `Q = yy*/|y|²` the condition is `Pᵀ J Q = 0`, `J_{ij} = [i = j]`.
See more: Hazewinkel, Formal groups and applications, (34.2.7)-(34.2.8).
Catalogue: ht-con-milnor-hypersurface. -/
def milnorHypersurface (r s : ℕ) : Set (grassmannian ℂ 1 (r + 1) × grassmannian ℂ 1 (s + 1)) :=
  {p | Matrix.transpose (p.1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) *
    Matrix.of (fun (i : Fin (r + 1)) (j : Fin (s + 1)) => if (i : ℕ) = j then (1 : ℂ) else 0) *
      (p.2 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) = 0}
