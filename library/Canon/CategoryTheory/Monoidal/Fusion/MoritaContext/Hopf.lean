import Canon.CategoryTheory.Monoidal.Fusion.MoritaContext
import Canon.RingTheory.HopfAlgebra.Pairing
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

universe w v u u₁ v₁

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory.MoritaContext

variable {B : Type u} [Bicategory.{w, v} B] (E : MoritaContext B)

/-- The *Fourier transform* `F : A → B` of a Morita context, `a` rotated by one click: a cup
`ε_J` on the right feeds `a`, whose output `J̄` is capped by `d_J` with the input `J`. It is the
mate bijection of `J̄ ⊣ J` and `J ⊣ J̄`, so `F` is bijective, `F⁻¹` being the opposite
rotation.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
def fourier : (E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) ≃ (E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :=
  mateEquiv E.adj' E.adj

/-- The *Fourier transform* `F̂ : B → A`, the mirror rotation (same direction): a cup `e_J` on
the right feeds `x`, whose output `J` is capped by `η_J` with the input `J̄`; the mate bijection
of `J ⊣ J̄` and `J̄ ⊣ J`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
def fourierHat : (E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) ≃ (E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :=
  mateEquiv E.adj E.adj'

/-- The *antipode* `S = F̂ ∘ F : A → A`, the rotation of `a` by two clicks.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
def antipode (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J :=
  E.fourierHat (E.fourier a)

/-- The *antipode* `Ŝ = F ∘ F̂ : B → B`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
def antipodeHat (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar :=
  E.fourier (E.fourierHat x)

/-- The *convolution product* on `A`, `a ⋆ a' = F⁻¹(F(a) ∘ F(a'))`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
def convMul (a a' : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J :=
  E.fourier.symm (E.fourier a' ≫ E.fourier a)

/-- The *convolution product* on `B`, `x ⋆ x' = F̂⁻¹(F̂(x) ∘ F̂(x'))`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
def convMulHat (x x' : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar :=
  E.fourierHat.symm (E.fourierHat x' ≫ E.fourierHat x)

/-- The trace `Tr_A(c) ∈ End(𝟙_a)` of `c ∈ A`: both strands of `J̄J` closed on the right
through the composite adjunction `J̄J ⊣ J̄J`, `J̄` by `e_J`, `η_J` and `J` by `ε_J`, `d_J`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-duality-pairing-a-b-f-of-a-morita-context. -/
def trace (c : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) : 𝟙 E.a ⟶ 𝟙 E.a :=
  (E.adj'.comp E.adj).unit ≫ c ▷ (E.Jbar ≫ E.J) ≫ (E.adj'.comp E.adj).counit

/-- The *duality pairing* `⟨a, x⟩ = d(J)⁻¹ Tr_A(a ∘ F⁻¹(x)) ∈ End(𝟙_a)`,
`d(J) = e_J ≫ η_J`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 44.
Catalogue: qt-con-duality-pairing-a-b-f-of-a-morita-context. -/
def pairing (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    𝟙 E.a ⟶ 𝟙 E.a :=
  inv (I := E.isIso_bubble_a) (E.adj'.unit ≫ E.adj.counit) ≫ E.trace (E.fourier.symm x ≫ a)

/-- The *counit* `ε(a) = ⟨a, 1_B⟩` of `A`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 45.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
def counit (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) : 𝟙 E.a ⟶ 𝟙 E.a :=
  E.pairing a (𝟙 _)

/-- The *counit* `ε̂(x) = ⟨1_A, x⟩` of `B`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 45.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
def counitHat (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) : 𝟙 E.a ⟶ 𝟙 E.a :=
  E.pairing (𝟙 _) x

/-- The *coproduct* `Δ` of `A`, as its transpose:
`Δ(a)(x, y) = ⟨Δ(a), x ⊗ y⟩ = ⟨a, x ∘ y⟩`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 45.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
def comul (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) (x y : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    𝟙 E.a ⟶ 𝟙 E.a :=
  E.pairing a (y ≫ x)

/-- The *coproduct* `Δ̂` of `B`, as its transpose:
`Δ̂(x)(a, a') = ⟨a ⊗ a', Δ̂(x)⟩ = ⟨a ∘ a', x⟩`.
See more: Müger, From subfactors to categories and topology I, §6.3, prose (before Definition 6.17),
p. 45.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
def comulHat (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) (a a' : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    𝟙 E.a ⟶ 𝟙 E.a :=
  E.pairing (a' ≫ a) x

/-- The *comparison map* `Φ₁(a ⊗ x) = (id_J ⊗ x) ∘ (a ⊗ id_J) ∈ C`: `a` on the last two
factors of `J ≫ J̄ ≫ J`, then `x` on the first two.
See more: Müger, From subfactors to categories and topology I, Lemma 6.18, item 1 (maps defined in
statement, depicted in Figure 5), p. 45.
Catalogue: qt-con-comparison-maps-1-2-a-b-c-of-a-depth-two-irreducible-morita. -/
def comparisonOne (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.J ≫ E.Jbar ≫ E.J ⟶ E.J ≫ E.Jbar ≫ E.J :=
  E.J ◁ a ≫ (α_ E.J E.Jbar E.J).inv ≫ x ▷ E.J ≫ (α_ E.J E.Jbar E.J).hom

/-- The *comparison map* `Φ₂(a ⊗ x) = (a ⊗ id_J) ∘ (id_J ⊗ x) ∈ C`: `x` first, then
`a`.
See more: Müger, From subfactors to categories and topology I, Lemma 6.18, item 1 (maps defined in
statement, depicted in Figure 5), p. 45.
Catalogue: qt-con-comparison-maps-1-2-a-b-c-of-a-depth-two-irreducible-morita. -/
def comparisonTwo (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.J ≫ E.Jbar ≫ E.J ⟶ E.J ≫ E.Jbar ≫ E.J :=
  (α_ E.J E.Jbar E.J).inv ≫ x ▷ E.J ≫ (α_ E.J E.Jbar E.J).hom ≫ E.J ◁ a

end CategoryTheory.Bicategory.MoritaContext

namespace HopfAlgebra

open TensorProduct

variable {k : Type u₁} [Field k] {H : Type v₁} [Ring H] [HopfAlgebra k H]

/-- The *conventional Fourier transforms* `F_{σ,σ'} : H → Ĥ` of a left integral `λ ∈ Ĥ`
(`true` is `+`): `F₊₊(h) = λ(· h)`, `F₊₋(h) = λ(S(h) ·)`, `F₋₊(h) = λ(h ·)`,
`F₋₋(h) = λ(· S(h))`, the linear maps with `F(1) = λ` intertwining left (`σ = +`) or right
(`σ = −`) multiplication on `H` with translation on `Ĥ`, through the antipode when `σ' = −`.
See more: Müger, From subfactors to categories and topology II, §A, p. 58, prose, cited from [42].
Catalogue: qt-def-conventional-fourier-transforms-between-a-hopf-algebra-and-i. -/
def conventionalFourier (l : leftIntegrals k H) : Bool → Bool → H →ₗ[k] Module.Dual k H
  | true, true => (LinearMap.mul k H).flip.compr₂ (l : Module.Dual k H)
  | true, false => (LinearMap.mul k H).compr₂ (l : Module.Dual k H) ∘ₗ antipode k
  | false, true => (LinearMap.mul k H).compr₂ (l : Module.Dual k H)
  | false, false => (LinearMap.mul k H).flip.compr₂ (l : Module.Dual k H) ∘ₗ antipode k

/-- The *selfdual Fourier transform* `S₊(b) = (id ⊗ μ)(R₂₁ (1 ⊗ b) R₁₂)` of
`R ∈ H ⊗ H`, for a left integral `μ ∈ Ĥ`.
See more: Müger, From subfactors to categories and topology II, Definition A.6, p. 56.
Catalogue: qt-def-selfdual-fourier-transform. -/
def selfdualFourierPlus (R : H ⊗[k] H) (μ : leftIntegrals k H) : H →ₗ[k] H :=
  firstLegs.flip (μ : Module.Dual k H) ∘ₗ LinearMap.mulRight k R ∘ₗ
    LinearMap.mulLeft k (Algebra.TensorProduct.comm k H H R) ∘ₗ TensorProduct.mk k H H 1

/-- The *selfdual Fourier transform* `S₋(b) = (id ⊗ μ)(R₁₂⁻¹ (1 ⊗ b) R₂₁⁻¹)` of
an invertible `R ∈ H ⊗ H`, for a left integral `μ ∈ Ĥ`.
See more: Müger, From subfactors to categories and topology II, Definition A.6, p. 56.
Catalogue: qt-def-selfdual-fourier-transform. -/
def selfdualFourierMinus (R : (H ⊗[k] H)ˣ) (μ : leftIntegrals k H) : H →ₗ[k] H :=
  firstLegs.flip (μ : Module.Dual k H) ∘ₗ
    LinearMap.mulRight k (Algebra.TensorProduct.comm k H H ↑R⁻¹) ∘ₗ
    LinearMap.mulLeft k (↑R⁻¹ : H ⊗[k] H) ∘ₗ TensorProduct.mk k H H 1

end HopfAlgebra
