import Canon.AlgebraicTopology.KTheory.Connective.Basic
import Canon.AlgebraicTopology.Spectrum.Moore
import Canon.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order

universe v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

noncomputable section

namespace PowerSeries

/-- The power series `ln(1+z)/z = 1 - z/2 + z²/3 - z³/4 + ⋯` over `ℚ`: `log(1+z)` with the
factor `z` of its order divided out.
See more: hopkins-lin-shi-xu-10-8, Appendix A, unnumbered (prose before Lemma A.2).
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
def logDivXPowOrder : ℚ⟦X⟧ :=
  divXPowOrder (log ℚ)

/-- The coefficient `b_m` of `z^m` in `f(z) = (ln(1+z)/z)^{4k+1}`.
See more: hopkins-lin-shi-xu-10-8, Appendix A, unnumbered (prose before Lemma A.2).
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
def logDivXPowCoeff (k m : ℕ) : ℚ :=
  coeff m (logDivXPowOrder ^ (4 * k + 1))

/-- The contribution `b_{(c₀,c₁,c₂,…)}` of a tuple `c` to `b_m`: the coefficient of the monomial
`1^{c₀}(-z/2)^{c₁}(z²/3)^{c₂}⋯` in the multinomial expansion of `(1 - z/2 + z²/3 - ⋯)^{4k+1}`,
`(-1)^{c₁+c₃+⋯} · (4k+1)!/(c₀! c₁! c₂! ⋯) · 1/(2^{c₁} 3^{c₂} ⋯)`.
See more: hopkins-lin-shi-xu-10-8, Appendix A, unnumbered (prose before Lemma A.2).
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
def logDivXPowTupleCoeff (k : ℕ) (c : ℕ →₀ ℕ) : ℚ :=
  ((4 * k + 1).factorial : ℚ) / (c.prod fun _ n => (n.factorial : ℚ)) *
    c.prod fun i n => ((-1 : ℚ) ^ i / (i + 1)) ^ n

end PowerSeries

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The cofiber `X_{Q/Z}` of the rationalization `X → X_ℚ = S_ℚ ∧ X`: an object with maps
`q : X_ℚ → X_{Q/Z}`, `∂ : X_{Q/Z} → ΣX` making `X → X_ℚ --q--> X_{Q/Z} --∂--> ΣX` distinguished.
See more: hopkins-lin-shi-xu-10-8, §8.1, p. 84, prose.
Catalogue: ht-con-the-spectrum-ko-q-z. -/
structure RationalizationCofiber (M : SubringMooreSpectrum C ⊤) (X : C) where
  /-- The spectrum `X_{Q/Z}`. -/
  obj : C
  /-- The map `q : X_ℚ → X_{Q/Z}`. -/
  quot : M.localization X ⟶ obj
  /-- The connecting map `∂ : X_{Q/Z} → ΣX`. -/
  bdry : obj ⟶ X⟦(1 : ℤ)⟧
  /-- `X → X_ℚ → X_{Q/Z} → ΣX` is distinguished. -/
  distinguished : Triangle.mk (M.hurewicz X) quot bdry ∈ distTriang C

end CategoryTheory.Pretriangulated

namespace SSet.SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  (L : SSet.SymmetricSpectrum.{0} ⥤ C)

/-- The spectrum `ko_{Q/Z}`, the cofiber of the rationalization `ko → ko_ℚ` of connective real
K-theory, carried with its triangle `ko → ko_ℚ → ko_{Q/Z} → Σko`. The unit of `C` is the sphere
(`sphereIso`) and `⟦1⟧` is the suspension (`suspIso`), so `S_ℚ ⊗ ko` is `S_ℚ ∧ ko`.
See more: hopkins-lin-shi-xu-10-8, §8.1, p. 84, prose.
Catalogue: ht-con-the-spectrum-ko-q-z. -/
abbrev KoRatModInt [L.IsLocalization stableEquivalences]
    (_sphereIso : L.obj sphereSpectrum ≅ 𝟙_ C)
    (_suspIso : ∀ X, L.obj (suspension X) ≅ (L.obj X)⟦(1 : ℤ)⟧)
    (M : SubringMooreSpectrum C ⊤) : Type _ :=
  RationalizationCofiber M (L.obj connectiveRealKTheory)

/-- The complexification `c : ko → ku` and the Chern character `ch : ku → ∏_{n ≥ 0} Σ^{2n}Hℚ`
as maps of spectra, with their rational laws: `ℚ ⊗ π_k c` is injective for every `k`, and `ch`
is a rational equivalence onto the product `∏_{n ≥ 0} Hℚ⟦2n⟧` (so `ch` induces
`ku⁰(W) → ∏_{n ≥ 0} H^{2n}(W; ℚ)`). The unit of `C` is the sphere (`sphereIso`) and `⟦1⟧` is
the suspension (`suspIso`), so `[𝟙_ C⟦k⟧, −]` is `π_k` and `Hℚ⟦2n⟧` is `Σ^{2n}Hℚ`.
See more: hopkins-lin-shi-xu-10-8, Definition 9.1.
Catalogue: ht-def-ko-injective-spectrum. -/
structure KoChernCharacter [L.IsLocalization stableEquivalences]
    (_sphereIso : L.obj sphereSpectrum ≅ 𝟙_ C)
    (_suspIso : ∀ X, L.obj (suspension X) ≅ (L.obj X)⟦(1 : ℤ)⟧)
    (H : EilenbergMacLaneObject C ℚ) where
  /-- The complexification `c : ko → ku`. -/
  complexification : L.obj connectiveRealKTheory ⟶ L.obj connectiveComplexKTheory
  /-- `ℚ ⊗ π_k c` is injective for every `k`. -/
  rationallyInjective (k : ℤ) : Function.Injective (LinearMap.lTensor (⊤ : Subring ℚ)
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) complexification).toIntLinearMap)
  /-- The product `∏_{n ≥ 0} Σ^{2n}Hℚ`. -/
  evenRational : C
  /-- Its projections to the factors `Hℚ⟦2n⟧`. -/
  proj (n : ℕ) : evenRational ⟶ H.obj⟦(2 * n : ℤ)⟧
  /-- `evenRational` is the product of the `Hℚ⟦2n⟧`. -/
  isLimit : IsLimit (Fan.mk evenRational proj)
  /-- The Chern character `ch : ku → ∏_{n ≥ 0} Σ^{2n}Hℚ`. -/
  chern : L.obj connectiveComplexKTheory ⟶ evenRational
  /-- `ch` is a rational equivalence. -/
  isREquivalence : IsREquivalence ⊤ chern

variable {L} [L.IsLocalization stableEquivalences] {sphereIso : L.obj sphereSpectrum ≅ 𝟙_ C}
  {suspIso : ∀ X, L.obj (suspension X) ≅ (L.obj X)⟦(1 : ℤ)⟧} {H : EilenbergMacLaneObject C ℚ}

/-- A spectrum `W` is ko-injective if `α ↦ ch(c(α))`, `ko⁰(W) = [W, ko] → ∏_{n ≥ 0} H^{2n}(W; ℚ)`,
is injective. Defined for every `W`; the source takes `W` a finite CW-spectrum, where the product
is `⊕ H^{2*}(W; ℚ)`, and statements carry this as `SymmetricSpectrum.IsFiniteSpectrum W`
(`Canon.AlgebraicTopology.Spectrum.Symmetric.Flat`).
See more: hopkins-lin-shi-xu-10-8, Definition 9.1.
Catalogue: ht-def-ko-injective-spectrum. -/
def KoChernCharacter.IsKoInjective (χ : KoChernCharacter L sphereIso suspIso H) (W : C) :
    Prop :=
  Function.Injective fun α : W ⟶ L.obj connectiveRealKTheory => α ≫ χ.complexification ≫ χ.chern

end SSet.SymmetricSpectrum
