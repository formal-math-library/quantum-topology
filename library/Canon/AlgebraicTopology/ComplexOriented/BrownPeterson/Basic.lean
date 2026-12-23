import Canon.AlgebraicTopology.ComplexOriented.ComplexCobordism
import Canon.AlgebraicTopology.ComplexOriented.Cobordism
import Canon.RingTheory.FormalGroup.PTypical

noncomputable section

open CategoryTheory Opposite TopPair SequentialPrespectrum

namespace FormalGroup

/-- Hazewinkel's `Ψ_P` for a number `p` (a prime in the source): the `R`-algebra endomorphism of
`R[U]` with `U_i ↦ U_i` if `i` is a power of `p` and `U_i ↦ 0` otherwise (also when `p ∣ i`, e.g.
`U₆` at `p = 2`). The source's `Ψ_P : ℤ[U] → ℤ[U]` is `R = ℤ`; `R = ℤ_(p)`, `ℚ` are its base
changes.
See more: Hazewinkel, Formal Groups and Applications, (34.3.2)-(34.3.3).
Catalogue: ht-con-p-typification-of-a-formal-group-law. -/
def hazewinkelPsi (p : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial {n : ℕ // 2 ≤ n} R →ₐ[R] MvPolynomial {n : ℕ // 2 ≤ n} R :=
  MvPolynomial.aeval fun i ↦ if p ^ Nat.log p i.1 = i.1 then MvPolynomial.X i else 0

/-- Hazewinkel's `f_V(X)` over `ℚ[U]`, with `V_i` identified with `U_{p^i}`.
See more: Hazewinkel, Formal Groups and Applications, (34.3.2)-(34.3.3).
Catalogue: ht-con-p-typification-of-a-formal-group-law. -/
def hazewinkelLogVU (p : ℕ) [Fact p.Prime] : PowerSeries (MvPolynomial {n : ℕ // 2 ≤ n} ℚ) :=
  PowerSeries.map (MvPolynomial.rename (R := ℚ) fun i : ℕ+ ↦ (⟨p ^ (i : ℕ),
    (Fact.out : p.Prime).two_le.trans (le_self_pow₀ (Fact.out : p.Prime).one_le i.ne_zero)⟩ :
      {n : ℕ // 2 ≤ n})).toRingHom (hazewinkelLogV p)

/-- Hazewinkel's `α_{U,V}(X) = f_V⁻¹(f_U(X))` over `ℚ[U]` (`V_i = U_{p^i}`), the strict isomorphism
`F_U → F_V`, for the choice `χ` of the integers `n(i₁, …, i_s)` defining `f_U`. Its coefficients
lie in `ℤ_(p)[U]` (a theorem).
See more: Hazewinkel, Formal Groups and Applications, (34.3.2)-(34.3.3).
Catalogue: ht-con-p-typification-of-a-formal-group-law. -/
def hazewinkelAlphaUV (χ : HazewinkelChoice) (p : ℕ) [Fact p.Prime] :
    PowerSeries (MvPolynomial {n : ℕ // 2 ≤ n} ℚ) :=
  ((hazewinkelLogVU p).substInvOfIsUnit (by
    have hp : p ≠ 1 := (Fact.out : p.Prime).ne_one
    simp only [hazewinkelLogVU, AlgHom.toRingHom_eq_coe, hazewinkelLogV,
      PowerSeries.functionalEquationSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      PowerSeries.functionalEquationSeries.go, _root_.zero_add, PowerSeries.coeff_one_X,
      Finset.range_one, Nat.dvd_one, pow_eq_one_iff, hp, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, or_self, ↓reduceIte, Finset.sum_const_zero, _root_.add_zero, map_one,
      isUnit_one])).subst (hazewinkelLog χ)

namespace FGL

/-- The identification of a ring `L` with a formal group law `F` (`MU(pt)` with `F_MU`) with
`(ℤ[U], F_U)`: a ring isomorphism `φ : L ≅ ℤ[U]` with `φ_* F = F_U`, compared over `ℚ[U]`.
See more: Hazewinkel, Formal Groups and Applications, (34.3.1).
Catalogue: ht-con-identification-mu-pt-z-u-fmu-x-y-fu-x-y-and-the-logarithm-co. -/
structure HazewinkelUCoordinates {L : Type*} [CommRing L] (F : FGL L) (χ : HazewinkelChoice) where
  /-- The isomorphism `φ : L ≅ ℤ[U]`. -/
  equiv : L ≃+* MvPolynomial {n : ℕ // 2 ≤ n} ℤ
  /-- `φ_* F = F_U`. -/
  map_eq : (baseChange ((MvPolynomial.map (Int.castRingHom ℚ)).comp equiv.toRingHom)).obj F =
    hazewinkelUniversal χ

/-- The generator `u_i = φ⁻¹(U_{i+1}) ∈ L`, `i ≥ 1` (of degree `2i` for `L = MU(pt)`).
See more: Hazewinkel, Formal Groups and Applications, (34.4.1)-(34.4.3).
See more: Hazewinkel, Formal Groups and Applications, (31.1.10) Generators for MU(pt) and BP(pt).
Catalogue: ht-con-polynomial-generators-u1-u2-for-mu-pt,
ht-con-polynomial-generators-u-i-of-mu-pt-and-v-i-of-bp-pt-and-the. -/
def HazewinkelUCoordinates.generator {L : Type*} [CommRing L] {F : FGL L} {χ : HazewinkelChoice}
    (e : F.HazewinkelUCoordinates χ) (i : ℕ+) : L :=
  e.equiv.symm (MvPolynomial.X ⟨i + 1, by have := i.pos; omega⟩)

/-- The identification of a ring `L` with a formal group law `F` (`BP(pt)` with `F_BP`) with
`(ℤ_(p)[V], F_V)`: a ring isomorphism `ψ : L ≅ ℤ_(p)[V]` with `ψ_* F = F_V`.
See more: Hazewinkel, Formal Groups and Applications, (34.5.1).
Catalogue: ht-con-identification-bp-pt-z-p-v-fbp-x-y-fv-x-y. -/
structure HazewinkelVCoordinates (p : ℕ) [Fact p.Prime] {L : Type*} [CommRing L] (F : FGL L) where
  /-- The isomorphism `ψ : L ≅ ℤ_(p)[V]`. -/
  equiv : L ≃+* MvPolynomial ℕ+ (Localization.AtPrime (Ideal.span {(p : ℤ)}))
  /-- `ψ_* F = F_V`. -/
  map_eq : (baseChange equiv.toRingHom).obj F =
    (baseChange (MvPolynomial.map (Int.castRingHom _))).obj (hazewinkelV p)

/-- The generator `v_i = ψ⁻¹(V_i) ∈ L`, `i ≥ 1` (of degree `2(p^i - 1)` for `L = BP(pt)`).
See more: Hazewinkel, Formal Groups and Applications, (31.1.10) Generators for MU(pt) and BP(pt).
Catalogue: ht-con-polynomial-generators-u-i-of-mu-pt-and-v-i-of-bp-pt-and-the. -/
def HazewinkelVCoordinates.generator {p : ℕ} [Fact p.Prime] {L : Type*} [CommRing L]
    {F : FGL L} (e : HazewinkelVCoordinates p F) (i : ℕ+) : L :=
  e.equiv.symm (MvPolynomial.X i)

end FGL

end FormalGroup
