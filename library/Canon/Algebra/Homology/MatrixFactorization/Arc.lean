import Canon.Algebra.Homology.MatrixFactorization.TensorProduct
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Sign.Defs
import Mathlib.RingTheory.PowerSeries.Basic

universe v u

open CategoryTheory TensorProduct

noncomputable section

namespace KhovanovRozansky

variable {A : Type*} [CommRing A]

/-- The divided difference `π_xy = (x^{n+1} - y^{n+1})/(x - y) = ∑_{i+j=n} xⁱ yʲ`, by `π₀ = 1`,
`π_{n+1} = x π_n + y^{n+1}`. For a general commutative ring `A` (source: ℚ⟦x, y⟧) the quotient
means only `divDiffPow x y n * (x - y) = x^(n+1) - y^(n+1)`; the sum defines it.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 34, unnumbered
(Figure 18).
Catalogue: qt-def-the-arc-factorization-l-x-y-factorization-of-the-identity-fu. -/
def divDiffPow (x y : A) : ℕ → A
  | 0 => 1
  | n + 1 => x * divDiffPow x y n + y ^ (n + 1)

/-- `e_xyz = ∑_{i+j+k=n-1} xⁱ yʲ zᵏ`, by `e₀ = 0`, `e_{n+1} = x e_n + π_n(y, z)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 39, unnumbered.
Catalogue: qt-def-the-mark-adding-morphism-y-l-x-z-l-x-y-l-y-z. -/
def secondDivDiffPow (x y z : A) : ℕ → A
  | 0 => 0
  | n + 1 => x * secondDivDiffPow x y z n + divDiffPow y z n

end KhovanovRozansky

open KhovanovRozansky

namespace LinearMap

/-- An `A`-linear map `g : P → Q` into a `B`-module on which `A` acts through `B`, read as a
`B`-linear map on `P` with scalars restricted along a section `φ` of `algebraMap A B`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 35, unnumbered (in the
proof of Proposition 15; Figure 19).
Catalogue: qt-def-the-mark-removal-morphism-1-l-x-y-m-z-y-m-z-x. -/
def restrictScalarsOfSection {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (φ : B →+* A) (hφ : (algebraMap A B).comp φ = RingHom.id B)
    {P : ModuleCat.{u} A} {Q : Type u} [AddCommGroup Q] [Module A Q] [Module B Q]
    [IsScalarTower A B Q] (g : P →ₗ[A] Q) : (ModuleCat.restrictScalars φ).obj P →ₗ[B] Q where
  toFun := g
  map_add' := g.map_add
  map_smul' b p := (g.map_smul (φ b) p).trans <| by
    rw [← algebraMap_smul B (φ b) (g p), ← RingHom.comp_apply, hφ]

end LinearMap

namespace Duplex

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The multivariable identity factorization `L = ⊗ᵢ (R --wᵢ--> R --(xᵢ - yᵢ)--> R)`, `wᵢ` the
telescoping quotients of `w` between `x` and `y`, so that `∑ᵢ wᵢ (xᵢ - yᵢ) = w(x) - w(y)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §4, unnumbered (p. 44).
Catalogue: qt-con-the-multivariable-identity-functor-factorization-l. -/
def identityFactorization (K : Type u) [CommRing K] [Algebra K A] {m : ℕ}
    (w : MvPolynomial (Fin m) K) (x y : Fin m → A) :
    Duplex.{u} A (∑ i, MvPolynomial.telescopingQuotient K w x y i * (x i - y i)) :=
  koszulFactorization m (MvPolynomial.telescopingQuotient K w x y) fun i => x i - y i

end Duplex

namespace MatrixFactorization

/-- The potential `∑ⱼ sⱼ xⱼ^{n+1}` of a factor of a network with orientation signs `s`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §4, unnumbered (p. 42,
prose and Figure 30).
Catalogue: qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
def Network.boxPotential (K : Type u) [CommRing K] {J : Type} [Fintype J] (n : ℕ)
    (s : J → SignType) : MvPowerSeries J K :=
  ∑ j, ((s j : ℤ) : MvPowerSeries J K) * MvPowerSeries.X j ^ (n + 1)

/-- The gluing condition of a network: every mark is a loose endpoint of exactly one factor, or
joins exactly two factors with opposite orientations.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §4, unnumbered (p. 42,
prose and Figure 30).
Catalogue: qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
def Network.IsGlued {I J : Type} [Fintype I] (s : I → J → SignType) : Prop :=
  ∀ j, ∑ i, |(s i j : ℤ)| = 1 ∨ (∑ i, |(s i j : ℤ)| = 2 ∧ ∑ i, (s i j : ℤ) = 0)

/-- A network of factorizations: factors `Mᵢ` over `K⟦xⱼ : j ∈ J⟧`, each a factorization (both
modules free) of potential `∑ⱼ sᵢⱼ xⱼ^{n+1}`, glued along the marks `j`. The arc factorizations
`L` are not a separate field: they are factors of potential `x^{n+1} - y^{n+1}`, and a change of
marks is another network. Each `Mᵢ` lives over the full ring `K⟦xⱼ : j ∈ J⟧` (the source's `Mᵢ`
enters by base change; extension is not required). `L^x_x` cannot be a factor with the mark `x`
at both ends. `K` is any commutative ring (the source: ℚ).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §4, unnumbered (p. 42,
prose and Figure 30).
Catalogue: qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
structure Network (K : Type u) [CommRing K] (n : ℕ) where
  /-- The factors. -/
  I : Type
  /-- The marks, each carrying one variable. -/
  J : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  [fintypeJ : Fintype J]
  /-- The orientation sign of mark `j` at factor `i` (`0` if `j` is not an endpoint of `i`). -/
  sign : I → J → SignType
  /-- The factors are glued along the marks. -/
  isGlued : Network.IsGlued sign
  /-- The factors, each a factorization (both modules free). -/
  M : (i : I) → MatrixFactorization.{v} (MvPowerSeries J K) (Network.boxPotential K n (sign i))

attribute [instance] Network.fintypeI Network.decEqI Network.fintypeJ

/-- The tensor product `Z₁ = ⊗ᵢ Mᵢ` of a network, the sign-coherent product of its factors'
duplexes. Not claimed: that `Z₁` is free (a factorization).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §4, unnumbered (p. 42,
prose and Figure 30).
Catalogue: qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
def Network.tensorProduct {K : Type u} [CommRing K] {n : ℕ} (N : Network.{v} K n) :
    Duplex.{max u v} (MvPowerSeries N.J K) (∑ i, Network.boxPotential K n (N.sign i)) :=
  Duplex.cliffordTensor (fun i => (N.M i).obj) rfl

end MatrixFactorization
