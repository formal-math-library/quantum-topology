import Canon.RingTheory.FormalGroup.FunctionalEquation
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent

noncomputable section

open MvPolynomial

namespace WeierstrassCurve

/-- The universal Weierstrass curve, whose coefficients are the variables of the polynomial
ring `A = ℤ[a₁, a₂, a₃, a₄, a₆]`, with the variables `X 0, …, X 4` standing for
`a₁, a₂, a₃, a₄, a₆`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), equation (4.5).
Catalogue: ht-con-universal-weierstrass-curve. -/
def universal : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
  ⟨X 0, X 1, X 2, X 3, X 4⟩

/-- The ring map `ℤ[a₁, a₂, a₃, a₄, a₆] → R` classifying a Weierstrass curve `W` over `R`: it sends
each `aᵢ` to the coefficient `aᵢ` of `W`, so that `W` is the base change of `universal` along it.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), equation (4.5).
Catalogue: ht-con-universal-weierstrass-curve. -/
def classifyingHom {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    MvPolynomial (Fin 5) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The coordinate ring `R[z, w]/(w + a₁zw + a₃w² - z³ - a₂z²w - a₄zw² - a₆w³)` of the affine chart
`Y ≠ 0` of the projective Weierstrass curve, in the coordinates `z = X/Y = x/y`, `w = Z/Y = 1/y`
(variables `X 0`, `X 1`): Mathlib's projective equation `W(X, Y, Z)` dehomogenised at `Y = 1`.
It is the chart containing the point at infinity `e = [0:1:0]`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-the-hodge-invariant-differential-line-bundle. -/
abbrev InfinityChart : Type _ :=
  MvPolynomial (Fin 2) R ⧸
    Ideal.span {aeval (![X 0, 1, X 1] : Fin 3 → MvPolynomial (Fin 2) R) W.toProjective.polynomial}

/-- The ideal `(z, w)` of the point at infinity `e = [0:1:0]` in the chart `Y ≠ 0`: the ideal
sheaf `O_C(-e)` on that chart.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-the-hodge-invariant-differential-line-bundle. -/
def zeroSectionIdeal : Ideal W.InfinityChart :=
  Ideal.span {Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)}

/-- The Hodge line `ω = H⁰(O_C(-e)/O_C(-2e))` of invariant differentials: the conormal module
`I/I²` of the point at infinity `e`, computed in the affine chart `Y ≠ 0` around `e` (the sheaf
`O_C(-e)/O_C(-2e)` is supported at `e`), as an `R`-module. It is `e^*Ω¹_C ≅ p_*Ω¹_C`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-the-hodge-invariant-differential-line-bundle. -/
abbrev HodgeLine : Type _ :=
  W.zeroSectionIdeal.Cotangent

/-- The invariant differential `u = dx/(2y + a₁x + a₃)` as an element of `ω`: near `e` one has
`x = z⁻² + ⋯`, `2y + a₁x + a₃ = 2z⁻³ + ⋯`, so `u = -(1 + ⋯) dz` and its class in `I/I²` is `-[z]`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-the-hodge-invariant-differential-line-bundle. -/
def invariantDifferential : W.HodgeLine :=
  -W.zeroSectionIdeal.toCotangent
    ⟨Ideal.Quotient.mk _ (X 0), Ideal.subset_span (Set.mem_insert _ _)⟩

/-- The graded ring `A_* = ⨁_{n ∈ ℤ} A_{2n}`, `A_{2n} = ω^{⊗n}`, of sections of the powers of the
invertible module of differentials: presented canonically as `Sym_R(ω ⊕ ω^∨)` modulo
`ℓ · φ = φ(ℓ)` for `ℓ ∈ ω`, `φ ∈ ω^∨ = Hom_R(ω, R)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-graded-ring-of-sections-a-of-powers-of-the-sheaf-of-differen. -/
def SectionRing : Type _ :=
  SymmetricAlgebra R (W.HodgeLine × Module.Dual R W.HodgeLine) ⧸
    Ideal.span (Set.range fun p : W.HodgeLine × Module.Dual R W.HodgeLine =>
      SymmetricAlgebra.ι R _ (p.1, 0) * SymmetricAlgebra.ι R _ (0, p.2) -
        algebraMap R _ (p.2 p.1))

/-- The commutative ring structure on `A_*`, that of the quotient ring.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-graded-ring-of-sections-a-of-powers-of-the-sheaf-of-differen. -/
instance : CommRing W.SectionRing :=
  Ideal.Quotient.commRing _

/-- The `R`-algebra structure on `A_*`, that of the quotient algebra.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-graded-ring-of-sections-a-of-powers-of-the-sheaf-of-differen. -/
instance : Algebra R W.SectionRing :=
  Ideal.Quotient.algebra _

/-- The inclusion `ω = A_2 → A_*`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-graded-ring-of-sections-a-of-powers-of-the-sheaf-of-differen. -/
def SectionRing.ofHodge : W.HodgeLine →ₗ[R] W.SectionRing :=
  (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ SymmetricAlgebra.ι R _ ∘ₗ
    LinearMap.inl R W.HodgeLine (Module.Dual R W.HodgeLine)

/-- The inclusion `ω^∨ = A_{-2} → A_*`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-graded-ring-of-sections-a-of-powers-of-the-sheaf-of-differen. -/
def SectionRing.ofDual : Module.Dual R W.HodgeLine →ₗ[R] W.SectionRing :=
  (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ SymmetricAlgebra.ι R _ ∘ₗ
    LinearMap.inr R W.HodgeLine (Module.Dual R W.HodgeLine)

/-- The graded piece `A_{2n} ⊆ A_*`: the image of `ω^{⊗n}` (products of `n` elements of `ω`) for
`n ≥ 0`, and of `(ω^∨)^{⊗|n|}` for `n < 0`; in particular `A_0` is the image of `R`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-graded-ring-of-sections-a-of-powers-of-the-sheaf-of-differen. -/
def sections : ℤ → Submodule R W.SectionRing
  | .ofNat k => Submodule.span R
      (Set.range fun v : Fin k → W.HodgeLine => ∏ i, SectionRing.ofHodge W (v i))
  | .negSucc k => Submodule.span R
      (Set.range fun v : Fin (k + 1) → Module.Dual R W.HodgeLine =>
        ∏ i, SectionRing.ofDual W (v i))

/-- The modular form `c₄ ∈ A_8`: Mathlib's `c₄ = b₂² - 24b₄` times `u⁴`, `u` the invariant
differential. Over `A[1/6]`, completing the square and the cube gives
`ỹ² = x̃³ - (c₄/48)x̃ - c₆/864`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-con-c4-and-c6-invariants-of-a-weierstrass-curve. -/
def c₄Form : W.SectionRing :=
  algebraMap R W.SectionRing W.c₄ * SectionRing.ofHodge W W.invariantDifferential ^ 4

/-- The modular form `c₆ ∈ A_12`: Mathlib's `c₆ = -b₂³ + 36b₂b₄ - 216b₆` times `u⁶`, `u` the
invariant differential.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-con-c4-and-c6-invariants-of-a-weierstrass-curve. -/
def c₆Form : W.SectionRing :=
  algebraMap R W.SectionRing W.c₆ * SectionRing.ofHodge W W.invariantDifferential ^ 6

end WeierstrassCurve

end
