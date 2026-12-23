import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Hecke
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants

universe w u

noncomputable section

open CategoryTheory MonoidalCategory

namespace FDRep

variable {E : Type u} {G : Type*} [Field E] [Group G]

/-- The representation `W^{*,θ}`: the contragredient `W^*` twisted by the automorphism `θ` (a
Chevalley involution of `Ĝ^I`), `g ↦ ρ^*(θ g)`, so `(g · f)(w) = f(ρ(θ(g)⁻¹) w)`.
See more: lafforgue-v-chtoucas, equation (5.2), p. 73.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
def dualTwist (θ : G ≃* G) (W : FDRep E G) : FDRep E G :=
  FDRep.of ((Representation.dual W.ρ).comp θ.toMonoidHom)

end FDRep

namespace AlgebraicGeometry.Chtouca

variable (F : ShriekSheafFormalism.{w} (Type u)) {E LG X I J : Type u} [Field E] [Group LG]

set_option quotPrecheck false in
/-- `W ⊠ U`, a representation of `G₁ × G₂`, for `W` of `G₁` and `U` of `G₂`. -/
local notation:70 W:71 " ⊠ᵣ " U:71 => ((Action.res (FGModuleCat _) (MonoidHom.fst _ _)).obj W ⊗
  (Action.res (FGModuleCat _) (MonoidHom.snd _ _)).obj U)

set_option quotPrecheck false in
/-- `U^{ζ_J}`: `U`, a representation of `LG^J`, restricted to the diagonal `LG`. -/
local notation "ζ*" U:max => (Action.res (FGModuleCat _) (Pi.constMonoidHom _ _)).obj U

set_option quotPrecheck false in
set_option hygiene false in
/-- `A ⊠ L = pr₁^*A ⊗ pr₂^*L` on `(X ∖ N)^I × (X ∖ N)`. -/
local notation:70 A:71 " ⊠ₛ " L:71 =>
  ((F.pull (TypeCat.ofHom (Prod.fst : (I → X) × X → I → X))).obj A ⊗
    (F.pull (TypeCat.ofHom (Prod.snd : (I → X) × X → X))).obj L)

set_option quotPrecheck false in
set_option hygiene false in
/-- The restriction `(X ∖ N)^I × Δ(X ∖ N) → (X ∖ N)^{I∪J}`, `(x, y) ↦ (x, (y)_{j ∈ J})`. -/
local notation "legΔ" =>
  TypeCat.ofHom (fun y : (I → X) × X => (Prod.fst y, fun _ : J => Prod.snd y))

/-- The creation morphism `C♯_x : H_{N,I,W} ⊠ E_{X∖N} ⟶ H_{N,I∪J,W⊠U}|_{(X∖N)^I × Δ(X∖N)}` for
`x : 1 ⟶ U^{ζ_J}`: the coalescence isomorphism `coal₀` (`χ^{ζ_I}_∅`), then
`H_{N,I∪{0}}(Id_W ⊠ x)`, then the inverse of the coalescence isomorphism `coal` (`χ^{ζ_I}_J`).
See more: lafforgue-v-chtoucas, Définition 5.1.
Catalogue: nt-def-creation-morphism. -/
def creationMorphism (H₀ : FDRep E (I → LG) ⥤ F.D (I → X))
    (H₁ : FDRep E ((I → LG) × LG) ⥤ F.D ((I → X) × X))
    (H₂ : FDRep E ((I → LG) × (J → LG)) ⥤ F.D ((I → X) × (J → X)))
    (W : FDRep E (I → LG)) (U : FDRep E (J → LG)) (x : 𝟙_ (FDRep E LG) ⟶ ζ* U)
    (coal₀ : H₀.obj W ⊠ₛ 𝟙_ (F.D X) ≅ H₁.obj (W ⊠ᵣ 𝟙_ (FDRep E LG)))
    (coal : (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) ≅ H₁.obj (W ⊠ᵣ ζ* U)) :
    H₀.obj W ⊠ₛ 𝟙_ (F.D X) ⟶ (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) :=
  coal₀.hom ≫ H₁.map ((Action.res (FGModuleCat E) (MonoidHom.fst (I → LG) LG)).obj W ◁
    (Action.res (FGModuleCat E) (MonoidHom.snd (I → LG) LG)).map x) ≫ coal.inv

/-- The annihilation morphism `C♭_ξ : H_{N,I∪J,W⊠U}|_{(X∖N)^I × Δ(X∖N)} ⟶ H_{N,I,W} ⊠ E_{X∖N}`
for `ξ : U^{ζ_J} ⟶ 1`: the coalescence isomorphism `coal` (`χ^{ζ_I}_J`), then
`H_{N,I∪{0}}(Id_W ⊠ ξ)`, then the inverse of `coal₀` (`χ^{ζ_I}_∅`).
See more: lafforgue-v-chtoucas, Définition 5.2.
Catalogue: nt-def-annihilation-morphism. -/
def annihilationMorphism (H₀ : FDRep E (I → LG) ⥤ F.D (I → X))
    (H₁ : FDRep E ((I → LG) × LG) ⥤ F.D ((I → X) × X))
    (H₂ : FDRep E ((I → LG) × (J → LG)) ⥤ F.D ((I → X) × (J → X)))
    (W : FDRep E (I → LG)) (U : FDRep E (J → LG)) (ξ : ζ* U ⟶ 𝟙_ (FDRep E LG))
    (coal₀ : H₀.obj W ⊠ₛ 𝟙_ (F.D X) ≅ H₁.obj (W ⊠ᵣ 𝟙_ (FDRep E LG)))
    (coal : (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) ≅ H₁.obj (W ⊠ᵣ ζ* U)) :
    (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) ⟶ H₀.obj W ⊠ₛ 𝟙_ (F.D X) :=
  coal.hom ≫ H₁.map ((Action.res (FGModuleCat E) (MonoidHom.fst (I → LG) LG)).obj W ◁
    (Action.res (FGModuleCat E) (MonoidHom.snd (I → LG) LG)).map ξ) ≫ coal₀.inv

set_option quotPrecheck false in
/-- `(U^{ζ_J})^Ĝ`: the `Ĝ`-invariants of `U^{ζ_J}`, a representation of `LG` through `LG ⧸ Ĝ`. -/
local notation "invᵣ[" Ĝ "] " U:max => FDRep.of
  ((Representation.quotientToInvariants (FDRep.ρ (ζ* U)) Ĝ).comp (QuotientGroup.mk' Ĝ))

set_option quotPrecheck false in
/-- `ι : (U^{ζ_J})^Ĝ ⟶ U^{ζ_J}`, the inclusion of the invariants. -/
local notation "inclᵣ[" Ĝ "] " U:max =>
  (⟨FGModuleCat.ofHom (Submodule.subtype _), fun _ => rfl⟩ : invᵣ[Ĝ] U ⟶ ζ* U)

set_option quotPrecheck false in
/-- `(U^{ζ_J})_Ĝ`: the `Ĝ`-coinvariants of `U^{ζ_J}`, a representation of `LG` through `LG ⧸ Ĝ`. -/
local notation "coinvᵣ[" Ĝ "] " U:max => FDRep.of
  ((Representation.quotientToCoinvariants (FDRep.ρ (ζ* U)) Ĝ).comp (QuotientGroup.mk' Ĝ))

set_option quotPrecheck false in
/-- `ν : U^{ζ_J} ⟶ (U^{ζ_J})_Ĝ`, the quotient map to the coinvariants. It is built for a general
representation `M` and applied to `M = U^{ζ_J}`: elaborated at `U^{ζ_J}` directly, the instance
unification through `Action.res` does not terminate. -/
local notation "projᵣ[" Ĝ "] " U:max =>
  ((fun M : FDRep _ _ => (⟨FGModuleCat.ofHom (V := M.V)
      (Representation.Coinvariants.mk ((FDRep.ρ M).comp (Subgroup.subtype Ĝ))), fun _ => rfl⟩ :
    M ⟶ FDRep.of ((Representation.quotientToCoinvariants (FDRep.ρ M) Ĝ).comp
      (QuotientGroup.mk' Ĝ)))) (ζ* U))

/-- The creation morphism (12.18) `H_{N,I,W} ⊠ L ⟶ H_{N,I∪J,W⊠U}|_{(X∖N)^I × Δ(X∖N)}` for a
normal subgroup `Ĝ` of `LG`, `L = (U^{ζ_J})^Ĝ_{X∖N}` the lisse sheaf of the invariants
`V = (U^{ζ_J})^Ĝ` (Mathlib's `Representation.quotientToInvariants`, `LG` acting through `LG ⧸ Ĝ`):
`coal₀ ⊠ L`, then `κ⁻¹ : H_{N,I∪{0},W⊠1} ⊠ L ≅ H_{N,I∪{0},W⊠V}`, then `H_{N,I∪{0}}(Id_W ⊠ ι)` for
the inclusion `ι : V ⟶ U^{ζ_J}`, then `coal⁻¹`.
See more: lafforgue-v-chtoucas, equations (12.18), (12.19), (12.20).
Catalogue: nt-con-creation-and-annihilation-morphisms-for-h-0-e-n-i-w-in-the-g. -/
def creationMorphismOfInvariants (H₀ : FDRep E (I → LG) ⥤ F.D (I → X))
    (H₁ : FDRep E ((I → LG) × LG) ⥤ F.D ((I → X) × X))
    (H₂ : FDRep E ((I → LG) × (J → LG)) ⥤ F.D ((I → X) × (J → X)))
    (W : FDRep E (I → LG)) (U : FDRep E (J → LG)) (L : F.D X) (Ĝ : Subgroup LG) [Ĝ.Normal]
    (coal₀ : (F.pull (TypeCat.ofHom (Prod.fst : (I → X) × X → I → X))).obj (H₀.obj W) ≅
      H₁.obj (W ⊠ᵣ 𝟙_ (FDRep E LG)))
    (κ : H₁.obj (W ⊠ᵣ invᵣ[Ĝ] U) ≅
      H₁.obj (W ⊠ᵣ 𝟙_ (FDRep E LG)) ⊗ (F.pull (TypeCat.ofHom (Prod.snd : (I → X) × X → X))).obj L)
    (coal : (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) ≅ H₁.obj (W ⊠ᵣ ζ* U)) :
    H₀.obj W ⊠ₛ L ⟶ (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) :=
  (coal₀.hom ▷ _) ≫ κ.inv ≫ H₁.map ((Action.res (FGModuleCat E) (MonoidHom.fst (I → LG) LG)).obj W ◁
    (Action.res (FGModuleCat E) (MonoidHom.snd (I → LG) LG)).map (inclᵣ[Ĝ] U)) ≫ coal.inv

/-- The annihilation morphism (12.19) `H_{N,I∪J,W⊠U}|_{(X∖N)^I × Δ(X∖N)} ⟶ H_{N,I,W} ⊠ L` for a
normal subgroup `Ĝ` of `LG`, `L = (U^{ζ_J})_{Ĝ,X∖N}` the lisse sheaf of the coinvariants
`V = (U^{ζ_J})_Ĝ` (Mathlib's `Representation.quotientToCoinvariants`, `LG` acting through
`LG ⧸ Ĝ`): `coal`, then `H_{N,I∪{0}}(Id_W ⊠ ν)` for the quotient map `ν : U^{ζ_J} ⟶ V`, then
`κ : H_{N,I∪{0},W⊠V} ≅ H_{N,I∪{0},W⊠1} ⊠ L`, then `coal₀⁻¹ ⊠ L`.
See more: lafforgue-v-chtoucas, equations (12.18), (12.19), (12.20).
Catalogue: nt-con-creation-and-annihilation-morphisms-for-h-0-e-n-i-w-in-the-g. -/
def annihilationMorphismOfCoinvariants (H₀ : FDRep E (I → LG) ⥤ F.D (I → X))
    (H₁ : FDRep E ((I → LG) × LG) ⥤ F.D ((I → X) × X))
    (H₂ : FDRep E ((I → LG) × (J → LG)) ⥤ F.D ((I → X) × (J → X)))
    (W : FDRep E (I → LG)) (U : FDRep E (J → LG)) (L : F.D X) (Ĝ : Subgroup LG) [Ĝ.Normal]
    (coal₀ : (F.pull (TypeCat.ofHom (Prod.fst : (I → X) × X → I → X))).obj (H₀.obj W) ≅
      H₁.obj (W ⊠ᵣ 𝟙_ (FDRep E LG)))
    (κ : H₁.obj (W ⊠ᵣ coinvᵣ[Ĝ] U) ≅
      H₁.obj (W ⊠ᵣ 𝟙_ (FDRep E LG)) ⊗ (F.pull (TypeCat.ofHom (Prod.snd : (I → X) × X → X))).obj L)
    (coal : (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) ≅ H₁.obj (W ⊠ᵣ ζ* U)) :
    (F.pull legΔ).obj (H₂.obj (W ⊠ᵣ U)) ⟶ H₀.obj W ⊠ₛ L :=
  coal.hom ≫ H₁.map ((Action.res (FGModuleCat E) (MonoidHom.fst (I → LG) LG)).obj W ◁
    (Action.res (FGModuleCat E) (MonoidHom.snd (I → LG) LG)).map (projᵣ[Ĝ] U)) ≫ κ.hom ≫
    (coal₀.inv ▷ _)

variable {Z B Gr : Type u}

/-- The duality pairing `B_{N,I,W} : H_{N,I,W^{*,θ}} ⊗ H_{N,I,W} ⟶ E_{(X∖N)^I}`. It is the cup
product `cup`, then `H` of the evaluation `verdier : F_{W^{*,θ}} ⊗ F_W ⟶ ω` (Remarque 5.4's
`D(F_W) ≅ F_{W^{*,θ}}`, with `ω` the relative dualising complex of `p`), then the trace `H(ω) ⟶ E`.
On `H^0` this gives `H^{0,≤µ}_{N,I,W^{*,θ}} ⊗ H^{0,≤µ}_{N,I,W} ⟶ E`.
See more: lafforgue-v-chtoucas, equation (5.2), p. 73.
Catalogue: nt-con-duality-pairing-on-the-cohomology-sheaf-of-chtoucas. -/
def dualityPairing (S : FDRep E LG ⥤ F.D Gr) (ε : Z → Gr) (p : Z → B) (trunc : Set Z)
    (θ : LG ≃* LG) (W : FDRep E LG) (ω : F.D Z)
    (cup : (cohomologySheafOfRep F S ε p trunc).obj (W.dualTwist θ) ⊗
        (cohomologySheafOfRep F S ε p trunc).obj W ⟶ (cohomologySheaf F p trunc).obj
          ((intersectionComplexOfRep F S ε).obj (W.dualTwist θ) ⊗
            (intersectionComplexOfRep F S ε).obj W))
    (verdier : (intersectionComplexOfRep F S ε).obj (W.dualTwist θ) ⊗
      (intersectionComplexOfRep F S ε).obj W ⟶ ω)
    (trace : (cohomologySheaf F p trunc).obj ω ⟶ 𝟙_ (F.D B)) :
    (cohomologySheafOfRep F S ε p trunc).obj (W.dualTwist θ) ⊗
      (cohomologySheafOfRep F S ε p trunc).obj W ⟶ 𝟙_ (F.D B) :=
  cup ≫ (cohomologySheaf F p trunc).map verdier ≫ trace

end AlgebraicGeometry.Chtouca
