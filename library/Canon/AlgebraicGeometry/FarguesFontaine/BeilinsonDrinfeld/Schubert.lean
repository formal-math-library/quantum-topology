import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.Length

universe u

open CategoryTheory PeriodSheaf

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ` on commutative `O`-algebras. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- `B⁺_{Div^d}(S) → B_{Div^d}(S)` along `(ξ)`, as a morphism of `O`-algebras. -/
local notation "ι⁺" O:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {ξ})) (BDiv ξ))

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The dominance order on cocharacters `N = X_*(T)`: `µ' ≤ µ` iff `µ - µ'` is a sum of positive
coroots with `ℤ≥0`-coefficients (`AlgebraicGroup.BruhatLE` for the positive coroots of `b`). The
source uses it on the dominant `X_*(T)⁺`; it is defined on all of `N`.
See more: fargues-scholze-geometrization, p. 197, prose, unnumbered.
Catalogue: nt-def-dominance-order. -/
def CoweightDominanceLE (μ' μ : N) : Prop :=
  AlgebraicGroup.BruhatLE (P.coroot '' {i | b.IsPos i}) μ' μ

/-- `d_µ = ⟨2ρ, µ⟩ = ∑_{α > 0} ⟨α, µ⟩`, the dimension of the open Schubert cell of `µ` (finite `ι`).
See more: fargues-scholze-geometrization, §VI.7.1, unnumbered.
Catalogue: nt-def-schubert-cell. -/
def twoRhoPairing (μ : N) : ℤ := ∑ᶠ (i) (_ : b.IsPos i), P.toLinearMap (P.root i) μ

end RootPairing.Base

namespace Submodule

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The relative position of a lattice `L` with respect to `B⁺ = 1 ⊆ B` (`B⁺ = R`,
`B = R[1/ξ]`): `ℓ((B⁺ + L)/L) - ℓ((B⁺ + L)/B⁺)`, where `ℓ` is the `R`-length. For `L ⊆ B⁺` it is
`ℓ(B⁺/L)`, so `ξᵐB⁺ ↦ m` when `B⁺` is a discrete valuation ring with uniformiser `ξ` (and
`∑ᵢ mᵢ` on a finite product of them, `B⁺` at a geometric point of `S`). For general `S` it is
taken at each point. Infinite lengths (`L` not open and bounded) count as `0`.
See more: fargues-scholze-geometrization, p. 203, prose.
Catalogue: nt-def-relative-position-of-two-lattices. -/
def relativePosition (L : Submodule R B) : ℤ :=
  ((Module.length R (↥(1 ⊔ L) ⧸ L.comap (1 ⊔ L).subtype)).toNat : ℤ) -
    (Module.length R (↥(1 ⊔ L) ⧸ (1 : Submodule R B).comap (1 ⊔ L).subtype)).toNat

end Submodule

namespace AlgebraicGroup

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A] {Λ : Type*} [AddCommGroup Λ] (ι : Λ → (𝔾ₘ[O] ⟶ G))

/-- `µ(ξ) ∈ LG(S) = G(B_{Div^d}(S))`: the cocharacter `µ : 𝔾_m → G` at the unit `ξ` of `B⁺[1/ξ]`;
`[µ]` is its class in `Gr_{G,Div^d}(S)` (with the library's sign, `µ(ξ)⁻¹`).
See more: fargues-scholze-geometrization, p. 198, prose, unnumbered (before Proposition VI.2.4).
Catalogue: nt-con-the-canonical-section-of-the-open-schubert-cell. -/
def cocharacterAt (μ : Λ) (ξ : A) : G.obj (CommAlgCat.of O (BDiv ξ)) :=
  ((ι μ).app (CommAlgCat.of O (BDiv ξ))).hom
    (IsLocalization.Away.algebraMap_isUnit (S := BDiv ξ)
      (algebraMap A (BDivPlus (Ideal.span {ξ})) ξ)).unit

/-- The Cartan stratum `L⁺G(S) µ(ξ)⁻¹ L⁺G(S) ⊆ LG(S)` of `µ`: at a geometric point, the
modifications of relative position `µ` (library sign), the points of `Hck` given by `µ`.
See more: fargues-scholze-geometrization, Definition VI.2.2.
Catalogue: nt-def-closed-schubert-variety. -/
def heckeCell (μ : Λ) (ξ : A) : Set (G.obj (CommAlgCat.of O (BDiv ξ))) :=
  {g | ∃ h₁ h₂ : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ}))),
    g = (G.map (ι⁺ O ξ)).hom h₁ * (cocharacterAt G ι μ ξ)⁻¹ * (G.map (ι⁺ O ξ)).hom h₂}

/-- `Hck_{≤ν}` at a geometric point: the union of the strata of the dominant `µ' ≤ ν` (`dom` the
dominant cocharacters, `Φ` the positive coroots).
See more: fargues-scholze-geometrization, Definition VI.2.2.
Catalogue: nt-def-closed-schubert-variety. -/
def boundedHeckeCell (Φ dom : Set Λ) (ν : Λ) (ξ : A) : Set (G.obj (CommAlgCat.of O (BDiv ξ))) :=
  ⋃ μ' ∈ {μ' ∈ dom | BruhatLE Φ μ' ν}, heckeCell G ι μ' ξ

/-- The preimage in `Gr_{G,Div^d}(S) = LG(S)/L⁺G(S)` of a substack `s ⊆ LG(S)` of `Hck`: the
classes all of whose representatives lie in `s`.
See more: fargues-scholze-geometrization, Definition VI.2.2.
Catalogue: nt-def-closed-schubert-variety. -/
def grassmannianPreimage {ξ : A} (s : Set (G.obj (CommAlgCat.of O (BDiv ξ)))) :
    Set (BeilinsonDrinfeldGrassmannianDiv G ξ) :=
  {y | ∀ g, (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannianDiv G ξ) = y → g ∈ s}

variable (Φ dom : Set Λ) {X : Type*} {Ax : X → Type u} [∀ x, CommRing (Ax x)]
  [∀ x, Algebra O (Ax x)]

/-- The closed Schubert variety `Hck_{G,Div¹,≤µ}`: the `g ∈ LG(S)` which at every geometric point
`x` of `S` (`f x : B⁺(S) → B⁺(C_x)`, `f x (ξ) = ξ_x`) lie in `Hck_{≤µ}`; `Gr_{G,Div¹,≤µ}` is its
`grassmannianPreimage`. Library sign: the source's `Hck_{G,Div¹,≤µ}` is ours at `-w₀µ`.
See more: fargues-scholze-geometrization, Definition VI.2.2.
Catalogue: nt-def-closed-schubert-variety. -/
def closedSchubertVarietyDiv (μ : Λ) (ξ : A) {ξx : ∀ x, Ax x}
    (f : ∀ x, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x}))
    (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x)) :
    Set (G.obj (CommAlgCat.of O (BDiv ξ))) :=
  {g | ∀ x, (G.map (CommAlgCat.ofHom (bDivMap (f x) (hf x)))).hom g ∈
    boundedHeckeCell G ι Φ dom μ (ξx x)}

/-- The open Schubert cell `Hck_{G,Div¹,µ} = Hck_{≤µ} ∖ ⋃_{µ' < µ} Hck_{≤µ'}` (`µ'` dominant), an
open subfunctor of `Hck_{≤µ}` of dimension `d_µ = ⟨2ρ, µ⟩`; `Gr_{G,Div¹,µ}` is its preimage. Its
`S`-points are taken pointwise: the `g ∈ LG(S)` whose image at every geometric point `x` of `S`
lies in `Hck_{≤µ} ∖ ⋃_{µ' < µ} Hck_{≤µ'}` at `ξ_x`, i.e. in the stratum of `µ`; so it is stable
under restricting the points. Library sign: the source's `Hck_{G,Div¹,µ}` is ours at `-w₀µ`.
See more: fargues-scholze-geometrization, p. 197-198, prose, unnumbered (immediately after
Proposition VI.2.3).
See more: fargues-scholze-geometrization, §VI.7.1, unnumbered.
Catalogue: nt-def-open-schubert-cell, nt-def-schubert-cell. -/
def openSchubertCellDiv (μ : Λ) (ξ : A) {ξx : ∀ x, Ax x}
    (f : ∀ x, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x}))
    (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x)) :
    Set (G.obj (CommAlgCat.of O (BDiv ξ))) :=
  {g | ∀ x, (G.map (CommAlgCat.ofHom (bDivMap (f x) (hf x)))).hom g ∈
    boundedHeckeCell G ι Φ dom μ (ξx x) \
      ⋃ μ' ∈ {μ' ∈ dom | BruhatLE Φ μ' μ ∧ μ' ≠ μ}, boundedHeckeCell G ι Φ dom μ' (ξx x)}

/-- The canonical section `[µ] : Div¹ → Gr_{G,Div¹,µ}` at `S`: the class of `µ(ξ)⁻¹` (library
sign), for `ξ` a generator of `I_S`; up to `L⁺G`, independent of `ξ`.
See more: fargues-scholze-geometrization, p. 198, prose, unnumbered (before Proposition VI.2.4).
Catalogue: nt-con-the-canonical-section-of-the-open-schubert-cell. -/
def schubertSection (μ : Λ) (ξ : A) : BeilinsonDrinfeldGrassmannianDiv G ξ :=
  QuotientGroup.mk (cocharacterAt G ι μ ξ)⁻¹

/-- `B_{Div^d}(S) = B⁺[1/ξ] → B_x = B⁺_x[1/ξ_x]` induced by `f : B⁺ → B⁺_x` with `f(ξ)` invertible
in `B_x` (`x` a geometric point of `S` with one untilt `ξ_x` of the divisor).
See more: fargues-scholze-geometrization, Definition VI.2.6.
Catalogue: nt-def-schubert-variety-beilinson-drinfeld-general-degree. -/
def bDivLift {A' : Type u} [CommRing A'] [Algebra O A'] {ξ : A} {ξ' : A'}
    (f : BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξ'}))
    (hf : IsUnit (algebraMap _ (BDiv ξ') (f (algebraMap A _ ξ)))) : BDiv ξ →ₐ[O] BDiv ξ' :=
  IsLocalization.Away.liftAlgHom (S := BDiv ξ) (algebraMap A _ ξ)
    (f := (IsScalarTower.toAlgHom O _ (BDiv ξ')).comp f) hf

open Classical in
/-- `Hck_{G,Div^d,≤µ•}` for an unordered `µ• = (µ_j)_{j ∈ J}`, `|J| = d`: at every geometric point
`x` with untilts `ξ_{x,i}`, `i ∈ I` (`f x i : B⁺(S) → B⁺_{x,i}`, `f x i (ξ) = ∏ ξ_{x,i'}`), some
`ψ : I ≃ J` bounds the relative position at `ξ_{x,i}` by `∑ µ_j` over the `j` whose untilt
`ξ_{x,ψ⁻¹ j}` equals it; `Gr_{G,Div^d,≤µ•}` is its preimage. Library sign, as for `d = 1`.
See more: fargues-scholze-geometrization, Definition VI.2.6.
Catalogue: nt-def-schubert-variety-beilinson-drinfeld-general-degree. -/
def schubertVarietyDivFin {J : Type*} [Fintype J] (μ : J → Λ) (ξ : A) {I : Type*} [Fintype I]
    {ξx : ∀ x, I → Ax x} (f : ∀ x i, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x i}))
    (hf : ∀ x i, f x i (algebraMap A _ ξ) = algebraMap (Ax x) _ (∏ i', ξx x i'))
    (hu : ∀ x i, IsUnit (algebraMap (BDivPlus (Ideal.span {ξx x i})) (BDiv (ξx x i))
      (algebraMap (Ax x) _ (∏ i', ξx x i')))) : Set (G.obj (CommAlgCat.of O (BDiv ξ))) :=
  {g | ∀ x, ∃ ψ : I ≃ J, ∀ i,
    (G.map (CommAlgCat.ofHom (bDivLift (f x i) (hf x i ▸ hu x i)))).hom g ∈
    boundedHeckeCell G ι Φ dom (∑ j ∈ Finset.univ.filter fun j =>
      Ideal.span {ξx x (ψ.symm j)} = Ideal.span {ξx x i}, μ j) (ξx x i)}

section GaloisOrbit

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A C : Type u} [CommRing A]
  [CommRing C] [Algebra k A] {θ : A →+* C} {ξ : A}

/-- `Gr_{G,µ̄}` for a `Γ`-orbit `µ̄` of dominant cocharacters, at `U` over `Spd E'` (`E'/E` Galois,
splitting `G`, `Γ = Gal(E'/E)`, `G` base changed to `k = E'`): the coproduct of the subsheaves
`Gr_{G,µ'}` of `Gr_G`, `µ' ∈ Γ • µ`, i.e. the points whose relative position at every point `x` of
`U` is some `µ' ∈ Γ • µ` (library sign). On a disconnected `U` the conjugate `µ'` may change with
`x`. That `x ↦ µ'` is locally constant is not asked: on a perfectoid `U` it follows, since closed
Schubert varieties are closed and conjugates are incomparable (not proved here). Over `Spd E` it is
the subsheaf of `Gr_G` descending this.
See more: fargues-scholze-geometrization, p. 112, prose (§IV.1.2.1).
Catalogue: nt-def-union-of-open-schubert-cells-over-a-galois-orbit-of-dominant. -/
def schubertLocusGaloisOrbit (Γ : Type*) [Group Γ] {Λ : Type*} [MulAction Γ Λ]
    (ι : Λ → (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G))
    (μ : Λ) {X : Type u} {Ax Cx : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, CommRing (Cx x)]
    [∀ x, Algebra k (Ax x)] {θx : ∀ x, Ax x →+* Cx x} {ξx : ∀ x, Ax x}
    (f : ∀ x, BdRPlus θ →ₐ[k] BdRPlus (θx x))
    (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x)) :
    Set (BdRAffineGrassmannian G θ ξ) :=
  {y | ∀ x, ∃ μ' ∈ MulAction.orbit Γ μ,
    y ∈ schubertLocus G (ι μ') (fun _ : PUnit => f x) fun _ => hf x}

end GaloisOrbit

end AlgebraicGroup
