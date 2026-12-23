import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Canon.FurtherTheory.StolzTeichner.TopologicalModularForms
import Mathlib.RingTheory.Localization.AtPrime.Basic

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.EllipticCurve

/-- The étale site of `M_ell(Γ(N))`: objects `(R, E, ℓ)` of `M_ell(Γ(N))` (so `N` is invertible in
`R`) with `(R, E)` étale over `M_ell`, i.e. the affines étale over `M_ell(Γ(N))`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
abbrev LevelEtaleSite (Γ : ℕ → LevelType.{u}) (N : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : WithLevel Γ N => IsEtaleClassified X.toTotal

/-- The étale map `M_ell(Γ(N)) → M_ell` forgetting the level structure, on étale sites.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
def LevelEtaleSite.forget (Γ : ℕ → LevelType.{u}) (N : ℕ) :
    LevelEtaleSite Γ N ⥤ EtaleSite.{u} where
  obj X := ⟨X.obj.toTotal, X.property⟩
  map f := ObjectProperty.homMk f.hom.hom

/-- The étale site of `M_ell[1/n]`: the objects `(R, E)` of `U` with `n` invertible in `R`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
abbrev EtaleSiteAway (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : EtaleSite.{u} => IsUnit (n : X.obj.R)

/-- The étale cover `M_ell(Γ(n)) → M_ell[1/n]` on étale sites; `M(n)` is `Γ = LevelType.gamma`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
def LevelEtaleSite.toAway (Γ : ℕ → LevelType.{u}) (n : ℕ) :
    LevelEtaleSite Γ n ⥤ EtaleSiteAway.{u} n :=
  ObjectProperty.lift _ (forget Γ n) fun X => X.obj.isUnit

/-- The affine schemes étale over `(M_ell)_{ℤ(p)}`, `p` prime: the elliptic curves `(R, E)` over
`ℤ_(p)`-algebras with `R` finitely presented over `ℤ_(p)` such that, for every square-zero
thickening `(B, E_B) → (A, E_A)` of elliptic curves over `ℤ_(p)`-algebras, each map
`(B, E_B) → (R, E)` extends uniquely to `(A, E_A)`. They are not étale over `M_ell` itself, since
`ℤ_(p)` is not finitely presented over `ℤ`.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def EtaleSite.localizedAt (p : ℕ) [Fact p.Prime] : ObjectProperty (LocalizedAt.{u} p) := fun X =>
  (∃ φ : Localization.AtPrime (Ideal.span {(p : ℤ)}) →+* X.obj.R, φ.FinitePresentation) ∧
    ∀ ⦃A B : LocalizedAt.{u} p⦄ (q : B ⟶ A), Function.Surjective q.hom.ring.hom →
      RingHom.ker q.hom.ring.hom ^ 2 = ⊥ → ∀ g : B ⟶ X, ∃! h : A ⟶ X, q ≫ h = g

/-- The affine schemes étale over `(M^ord_ell)_{ℤ(p)}`: those étale over `(M_ell)_{ℤ(p)}` whose
curve lies in the ordinary locus.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def EtaleSite.ordinary (p : ℕ) [Fact p.Prime] : ObjectProperty (LocalizedAt.{u} p) :=
  EtaleSite.localizedAt p ⊓ LocalizedAt.ordinary p

end AlgebraicGeometry.EllipticCurve

namespace AlgebraicGeometry.LevelType

/-- The three families of level structures of the source, `Γ₀(N)`, `Γ₁(N)`, `Γ(N)`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n. -/
inductive Kind
  | gamma0
  | gamma1
  | gamma

/-- The level type of a family: `LevelType.gamma0`, `gamma1`, `gamma`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n. -/
def Kind.toLevelType : Kind → ℕ → LevelType.{u}
  | .gamma0 => LevelType.gamma0
  | .gamma1 => LevelType.gamma1
  | .gamma => LevelType.gamma

end AlgebraicGeometry.LevelType

namespace EInfinityModel

variable (M : EInfinityModel.{u})

/-- The constant diagram `Ho(C) → Ho(Fun(J, C))`; its right adjoint is `holim_J`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
def constLocalizedOn (J : Type*) [Category* J] :
    M.W.Localization ⥤ (M.W.functorCategory J).Localization :=
  Localization.lift (Functor.const J ⋙ (M.W.functorCategory J).Q)
    (fun _ _ f hf => Localization.inverts (M.W.functorCategory J).Q (M.W.functorCategory J)
      ((Functor.const J).map f) fun _ => hf) M.W.Q

/-- Restriction of diagrams `π^* : Ho(Fun(K, C)) → Ho(Fun(J, C))` along `π : J → K`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
def precompLocalized {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K) :
    (M.W.functorCategory K).Localization ⥤ (M.W.functorCategory J).Localization :=
  Localization.lift (W := M.W.functorCategory K)
    ((Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q)
    (fun _ _ f hf => Localization.inverts (M.W.functorCategory J).Q (M.W.functorCategory J)
      (Functor.whiskerLeft π f) fun j => hf (π.obj j))
    (M.W.functorCategory K).Q

/-- `π^*` of a constant diagram is constant: `const_K ⋙ π^* ≅ const_J`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
def constPrecompIso {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K) :
    M.constLocalizedOn K ⋙ M.precompLocalized π ≅ M.constLocalizedOn J :=
  letI : Localization.Lifting M.W.Q M.W (Functor.const K ⋙ (M.W.functorCategory K).Q)
    (M.constLocalizedOn K) := Localization.liftingLift _ _ _
  letI : Localization.Lifting M.W.Q M.W (Functor.const J ⋙ (M.W.functorCategory J).Q)
    (M.constLocalizedOn J) := Localization.liftingLift _ _ _
  letI : Localization.Lifting (M.W.functorCategory K).Q (M.W.functorCategory K)
    ((Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q)
    (M.precompLocalized π) := Localization.liftingLift _ _ _
  Localization.liftNatIso M.W.Q M.W
    ((Functor.const K ⋙ (M.W.functorCategory K).Q) ⋙ M.precompLocalized π)
    (Functor.const J ⋙ (M.W.functorCategory J).Q) _ _
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Localization.Lifting.iso
      (M.W.functorCategory K).Q (M.W.functorCategory K)
      ((Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q)
      (M.precompLocalized π)) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.constCompWhiskeringLeftIso J π) _)

end EInfinityModel

namespace ComplementaryLemmas

variable {M : EInfinityModel.{u}}

/-- The homotopy limit of a diagram of `E_∞`-rings.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose. -/
def homotopyLimit {J : Type*} [Category* J] [(M.constLocalizedOn J).IsLeftAdjoint] (F : J ⥤ M.Obj) :
    M.W.Localization :=
  (M.constLocalizedOn J).rightAdjoint.obj ((M.W.functorCategory J).Q.obj F)

/-- The restriction of homotopy limits along a functor `π : J → K` of index categories: the adjunct
of `π^*` of the counit.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph). -/
def homotopyLimitRes {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K) (F : K ⥤ M.Obj)
    [(M.constLocalizedOn J).IsLeftAdjoint] [(M.constLocalizedOn K).IsLeftAdjoint] :
    homotopyLimit F ⟶ homotopyLimit (π ⋙ F) :=
  letI : Localization.Lifting (M.W.functorCategory K).Q (M.W.functorCategory K)
    ((Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q)
    (M.precompLocalized π) := Localization.liftingLift _ _ _
  (Adjunction.ofIsLeftAdjoint (M.constLocalizedOn J)).homEquiv _ _
    ((M.constPrecompIso π).inv.app _ ≫ (M.precompLocalized π).map
      ((Adjunction.ofIsLeftAdjoint (M.constLocalizedOn K)).counit.app _) ≫
      (Localization.Lifting.iso (M.W.functorCategory K).Q (M.W.functorCategory K)
        ((Functor.whiskeringLeft J K M.Obj).obj π ⋙ (M.W.functorCategory J).Q)
        (M.precompLocalized π)).hom.app F)

end ComplementaryLemmas

/-- `y² + a₁xy + a₃y = x³`: 2-locally every elliptic curve with a `Γ₁(3)`-structure is uniquely
strictly isomorphic to one, the point of order `3` being the flex `(0, 0)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (prose following
Remark 9.20).
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
def WeierstrassCurve.gammaOneThreeNormalForm {R : Type*} [CommRing R] (a₁ a₃ : R) :
    WeierstrassCurve R :=
  ⟨a₁, 0, a₃, 0, 0⟩

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
  {M : EInfinityModel.{u}} (L : O.Lift M)

/-- `O^top(X) = holim_J O^top ∘ σ`, for `σ : J → U^op` presenting the affines étale over `X`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
def Lift.sectionsOver (J : Type*) [Category* J] (σ : J ⥤ EtaleSite.{u}ᵒᵖ)
    [(M.constLocalizedOn J).IsLeftAdjoint] : M.W.Localization :=
  ComplementaryLemmas.homotopyLimit (σ ⋙ L.obj)

/-- `TMF(Γ, N) = O^top(M_ell(Γ(N)))`: `TMF₀(N)`, `TMF₁(N)`, `TMF(N)` for `Γ = LevelType.gamma0,
gamma1, gamma`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n-2. -/
def Lift.periodicTMFWithLevel (Γ : ℕ → LevelType.{u}) (N : ℕ)
    [(M.constLocalizedOn (LevelEtaleSite Γ N)ᵒᵖ).IsLeftAdjoint] : M.W.Localization :=
  L.sectionsOver (LevelEtaleSite Γ N)ᵒᵖ (LevelEtaleSite.forget Γ N).op

/-- The restriction `O^top(X) → O^top(Y)` along `π : J → K`: the adjunct of `π^*` of the counit.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
def Lift.sectionsMap {J K : Type*} [Category* J] [Category* K] (π : J ⥤ K)
    (σ : K ⥤ EtaleSite.{u}ᵒᵖ) [(M.constLocalizedOn J).IsLeftAdjoint]
    [(M.constLocalizedOn K).IsLeftAdjoint] : L.sectionsOver K σ ⟶ L.sectionsOver J (π ⋙ σ) :=
  ComplementaryLemmas.homotopyLimitRes π (σ ⋙ L.obj)

/-- `TMF[1/n] = O^top(M_ell[1/n])`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
def Lift.periodicTMFAway (n : ℕ) [(M.constLocalizedOn (EtaleSiteAway.{u} n)ᵒᵖ).IsLeftAdjoint] :
    M.W.Localization :=
  L.sectionsOver (EtaleSiteAway n)ᵒᵖ (ObjectProperty.ι _).op

/-- The étale extension `TMF[1/n] → TMF(n)`, restriction along the cover `M(n) → M_ell[1/n]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (opening paragraph).
Catalogue: ht-con-tale-cover-m-n-m-ell-classifying-level-n-structures-and-tmf. -/
def Lift.levelCover (n : ℕ) [(M.constLocalizedOn (EtaleSiteAway.{u} n)ᵒᵖ).IsLeftAdjoint]
    [(M.constLocalizedOn (LevelEtaleSite LevelType.gamma.{u} n)ᵒᵖ).IsLeftAdjoint] :
    L.periodicTMFAway n ⟶ L.periodicTMFWithLevel LevelType.gamma n :=
  L.sectionsMap (LevelEtaleSite.toAway LevelType.gamma n).op (ObjectProperty.ι _).op

/-- The canonical map `TMF → TMF(Γ, N)`, restriction along `M_ell(Γ(N)) → M_ell`; at
`Γ = LevelType.gamma1`, `N = 3` it is `TMF → TMF₁(3)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (prose following
Remark 9.20).
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
def Lift.toPeriodicTMFWithLevel (Γ : ℕ → LevelType.{u}) (N : ℕ)
    [h : M.constLocalized.IsLeftAdjoint]
    [(M.constLocalizedOn (LevelEtaleSite Γ N)ᵒᵖ).IsLeftAdjoint] :
    L.periodicTMF ⟶ L.periodicTMFWithLevel Γ N :=
  haveI : (M.constLocalizedOn EtaleSite.{u}ᵒᵖ).IsLeftAdjoint := h
  L.sectionsMap (LevelEtaleSite.forget Γ N).op (𝟭 _)

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.EllipticCurve

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
  {M : EInfinityModel.{u}} (L : O.Lift M)

/-- The inverse image of a presheaf `F` of `E_∞`-rings on a category `ι : U → T` of affine schemes
over a stack, on another such category `τ : J → T`. Its value at `j` is the homotopy colimit of the
values `F(X)` over the maps from `τ j` to objects `X` of `U`; for a limit `τ j` of such objects this
is the colimit of their values. It is given as the homotopy left Kan extension to `Jᵒᵖ` from the
category of all maps `τ j → ι X`.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered. -/
def inverseImage {U T J : Type*} [Category* U] [Category* T] [Category* J] (ι : U ⥤ T)
    (F : Uᵒᵖ ⥤ M.Obj) (τ : J ⥤ T) [(M.precompLocalized (Comma.fst τ ι).op).IsRightAdjoint] :
    (M.W.functorCategory Jᵒᵖ).Localization :=
  (M.precompLocalized (Comma.fst τ ι).op).leftAdjoint.obj
    ((M.W.functorCategory _).Q.obj ((Comma.snd τ ι).op ⋙ F))

/-- The inverse image of `O^top` on a category `τ : J → Total` of elliptic curves, i.e. of affine
schemes over `M_ell` that need not be étale.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def inverseImageSheaf {J : Type*} [Category* J] (τ : J ⥤ Total.{u})
    [(M.precompLocalized (Comma.fst τ IsEtaleClassified.ι).op).IsRightAdjoint] :
    (M.W.functorCategory Jᵒᵖ).Localization :=
  inverseImage IsEtaleClassified.ι L.obj τ

/-- `O^top(X)` for `τ : J → Total` presenting the affine schemes étale over a stack `X` that lies
over `M_ell`: the homotopy limit over `J` of the inverse image of `O^top`.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def inverseImageSections {J : Type*} [Category* J] (τ : J ⥤ Total.{u})
    [(M.constLocalizedOn Jᵒᵖ).IsLeftAdjoint]
    [(M.precompLocalized (Comma.fst τ IsEtaleClassified.ι).op).IsRightAdjoint] :
    M.W.Localization :=
  (M.constLocalizedOn Jᵒᵖ).rightAdjoint.obj (inverseImageSheaf L τ)

end ComplementaryLemmas

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

open ComplementaryLemmas

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
  {M : EInfinityModel.{u}} (L : O.Lift M)

/-- `TMF_(p) = O^top((M_ell)_{ℤ(p)})`, `p` prime: the sections over the affine schemes étale over
`(M_ell)_{ℤ(p)}` of the inverse image of `O^top`.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def Lift.periodicTMFLocalizedAt (p : ℕ) [Fact p.Prime]
    [(M.constLocalizedOn (EtaleSite.localizedAt.{u} p).FullSubcategoryᵒᵖ).IsLeftAdjoint]
    [(M.precompLocalized (Comma.fst ((EtaleSite.localizedAt.{u} p).ι ⋙ ObjectProperty.ι _)
      IsEtaleClassified.ι).op).IsRightAdjoint] : M.W.Localization :=
  inverseImageSections L ((EtaleSite.localizedAt p).ι ⋙ ObjectProperty.ι _)

/-- `TMF^ord_(p) = O^top((M^ord_ell)_{ℤ(p)})`.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def Lift.periodicTMFOrdinary (p : ℕ) [Fact p.Prime]
    [(M.constLocalizedOn (EtaleSite.ordinary.{u} p).FullSubcategoryᵒᵖ).IsLeftAdjoint]
    [(M.precompLocalized (Comma.fst ((EtaleSite.ordinary.{u} p).ι ⋙ ObjectProperty.ι _)
      IsEtaleClassified.ι).op).IsRightAdjoint] : M.W.Localization :=
  inverseImageSections L ((EtaleSite.ordinary p).ι ⋙ ObjectProperty.ι _)

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

namespace ComplementaryLemmas

open Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.EllipticCurve

open scoped MonObj

/-- The object `X` of a category `𝒳` over affine schemes, i.e. a map from an affine scheme `Spec R`
to a stack over `k`, is *étale*: the ring `R` is finitely presented over `k`, and for every
square-zero thickening `B → A` of objects each map `B → X` extends uniquely to `A`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276). -/
def IsEtaleOver (k : Type*) [CommRing k] {𝒳 : Type*} [Category* 𝒳]
    (ring : 𝒳 ⥤ CommRingCat.{u}ᵒᵖ) : ObjectProperty 𝒳 := fun X =>
  (∃ φ : k →+* (ring.obj X).unop, φ.FinitePresentation) ∧
    ∀ ⦃A B : 𝒳⦄ (q : B ⟶ A), Function.Surjective (ring.map q).unop.hom →
      RingHom.ker (ring.map q).unop.hom ^ 2 = ⊥ → ∀ g : B ⟶ X, ∃! h : A ⟶ X, q ≫ h = g

/-- An affine scheme `Spec R` over the compactified moduli stack `M̄_ell`: a generalized elliptic
curve over `R` with irreducible geometric fibres.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8). -/
structure CompactifiedTotal where
  /-- The ring `R`. -/
  R : CommRingCat.{u}
  /-- The curve, as an object of `M̄_ell(R)`. -/
  C : compactifiedModuli R

namespace CompactifiedTotal

/-- The generalized elliptic curve of an affine scheme over `M̄_ell`. -/
abbrev curve (X : CompactifiedTotal.{u}) : Generalized X.R := X.C.of.obj

/-- A map over `M̄_ell` from `Spec R` to `Spec R'`: a ring map `R' → R` and a cartesian map of the
curves over it that restricts to the smooth loci and preserves the zero sections.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8). -/
@[ext]
structure Hom (X Y : CompactifiedTotal.{u}) where
  /-- The ring map `R' → R`. -/
  ring : Y.R ⟶ X.R
  /-- The map of curves. -/
  map : X.curve.curve.left ⟶ Y.curve.curve.left
  /-- The map of smooth loci. -/
  smoothMap : X.curve.smoothLocus.left ⟶ Y.curve.smoothLocus.left
  isPullback : IsPullback map X.curve.curve.hom Y.curve.curve.hom (Spec.map ring)
  incl_comp : X.curve.incl.left ≫ map = smoothMap ≫ Y.curve.incl.left
  one_comp : η[X.curve.smoothLocus].left ≫ smoothMap = Spec.map ring ≫ η[Y.curve.smoothLocus].left

/-- The category of affine schemes over `M̄_ell`. -/
instance : Category CompactifiedTotal.{u} where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, 𝟙 _, by rw [Spec.map_id]; exact IsPullback.id_horiz _,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    by rw [Spec.map_id]; exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp f g := ⟨g.ring ≫ f.ring, f.map ≫ g.map, f.smoothMap ≫ g.smoothMap,
    by rw [Spec.map_comp]; exact f.isPullback.paste_horiz g.isPullback,
    by rw [reassoc_of% f.incl_comp, g.incl_comp, Category.assoc],
    by rw [reassoc_of% f.one_comp, g.one_comp, Spec.map_comp, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The base rings. -/
def ring : CompactifiedTotal.{u} ⥤ CommRingCat.{u}ᵒᵖ where
  obj X := op X.R
  map f := (Hom.ring f).op

/-- The curves `C → Spec R`. -/
def family : CompactifiedTotal.{u} ⥤ Arrow Scheme.{u} where
  obj X := .mk X.curve.curve.hom
  map f := Arrow.homMk (Hom.map f) (Spec.map (Hom.ring f)) (Hom.isPullback f).w
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Spec.map_comp _ _)

/-- An elliptic curve as a generalized elliptic curve, smooth everywhere. -/
def ofElliptic {R : CommRingCat.{u}} (E : EllipticCurve R) : Generalized R :=
  letI := E.grpObj
  have : SmoothOfRelativeDimension 1 E.obj.right.hom := E.property.2.1
  have : Smooth E.obj.right.hom := SmoothOfRelativeDimension.smooth 1 E.obj.right.hom
  { curve := E.obj.right
    smoothLocus := E.obj.right
    incl := 𝟙 _
    isProper := E.property.1
    flat := inferInstance
    locallyOfFinitePresentation := inferInstance
    geometricallyConnected := E.property.2.2.1
    isOpenImmersion := inferInstanceAs (IsOpenImmersion (𝟙 E.obj.right.left))
    smooth := E.property.2.1
    le_opensRange _ _ _ := fun p _ => ⟨p, rfl⟩
    modObj := .regular _
    smul_incl := by
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    fibre _ _ _ _ := .inl fun x => ⟨x, Category.comp_id x⟩ }

/-- The inclusion `M_ell ⊂ M̄_ell`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8). -/
def openInclusion : Total.{u} ⥤ CompactifiedTotal.{u} where
  obj X := ⟨X.R, ⟨⟨ofElliptic X.E, fun K _ _ s => by
    have : IsEmpty {x : Over.mk s ⟶ (ofElliptic X.E).curve //
        ¬∃ y, y ≫ (ofElliptic X.E).incl = x} := ⟨fun x => x.2 ⟨x.1, Category.comp_id x.1⟩⟩
    exact Nat.card_of_isEmpty.trans_le zero_le_one⟩⟩⟩
  map {X Y} f := ⟨f.ring, f.map, f.map, f.isPullback,
    (Category.id_comp _).trans (Category.comp_id _).symm, by
      have hX : (X.E.grpObj).one = X.E.obj.hom := X.E.property.2.2.2.choose_spec
      have hY : (Y.E.grpObj).one = Y.E.obj.hom := Y.E.property.2.2.2.choose_spec
      exact (congrArg (fun e => e.left ≫ f.map) hX).trans
        (f.zero_comp.trans (congrArg (fun e => Spec.map f.ring ≫ e.left) hY).symm)⟩

end CompactifiedTotal

section Level

variable (Γ : ℕ → LevelType.{u}) (N : ℕ)

/-- The base rings of the objects of `M̄_ell(Γ(N))`. -/
def levelRing : DeligneRapoport Γ N ⥤ CommRingCat.{u}ᵒᵖ where
  obj X := op X.R
  map f := (DeligneRapoport.Hom.ring f).op

/-- The curves of the objects of `M̄_ell(Γ(N))`. -/
def levelCurve : DeligneRapoport Γ N ⥤ Arrow Scheme.{u} where
  obj X := .mk X.C.curve.hom
  map f := Arrow.homMk (DeligneRapoport.Hom.map f) (Spec.map (DeligneRapoport.Hom.ring f))
    (DeligneRapoport.Hom.isPullback f).w
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Spec.map_comp _ _)

variable {Γ N}

/-- The map `f` from the curve `C` of an object of `M̄_ell(Γ(N))` to the curve `C'` of an object of
`M̄_ell` contracts the components of the fibres that do not meet the zero section: it lies over an
isomorphism of the bases, preserves the zero sections and is an isomorphism over the smooth locus of
`C'`. The map `M̄_ell(Γ(N)) → M̄_ell` sends `C` to such a curve `C'`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose. -/
def IsContraction (X : DeligneRapoport Γ N) (Y : CompactifiedTotal.{u})
    (f : (levelCurve Γ N).obj X ⟶ CompactifiedTotal.family.obj Y) : Prop :=
  IsIso f.right ∧
  η[X.C.smoothLocus].left ≫ X.C.incl.left ≫ f.left =
    f.right ≫ η[Y.curve.smoothLocus].left ≫ Y.curve.incl.left ∧
  IsIso (pullback.snd f.left Y.curve.incl.left)

/-- The affine schemes over `M̄_ell(Γ(N))` with the property `P`, together with their images in
`M̄_ell` under the map that forgets the level structure, given by contractions of the curves.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose. -/
abbrev CompactifiedChart (P : ObjectProperty (DeligneRapoport Γ N)) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Z : Comma (levelCurve Γ N) CompactifiedTotal.family =>
    P Z.left ∧ IsContraction Z.left Z.right Z.hom

/-- The map `M̄_ell(Γ(N)) → M̄_ell` on affine schemes with the property `P`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose. -/
def forgetLevel (P : ObjectProperty (DeligneRapoport Γ N)) :
    CompactifiedChart P ⥤ CompactifiedTotal.{u} :=
  ObjectProperty.ι _ ⋙ Comma.snd _ _

end Level

/-- The affine schemes over `M̄_ell` on which a Hill–Lawson extension has values: those étale over
`M_ell` or over one of the compactifications of `M_ell(Γ₀(N))`, `M_ell(Γ₁(N))` and `M_ell(Γ(N))`.
They are log-étale over `M̄_ell` with the log structure of the functions that are invertible where
the curve is smooth, and maps over `M̄_ell` respect it. Other log-étale schemes are left out; étale
locally they are of this form, which is not proved here.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose). -/
def IsLogEtale : ObjectProperty CompactifiedTotal.{u} := fun Y =>
  (∃ X : EtaleSite.{u}, Nonempty (CompactifiedTotal.openInclusion.obj X.obj ≅ Y)) ∨
  ∃ (k : LevelType.Kind) (N : ℕ)
    (Z : CompactifiedChart (IsEtaleOver ℤ (levelRing k.toLevelType N))), Nonempty (Z.obj.right ≅ Y)

/-- The log-étale site of `M̄_ell`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose). -/
abbrev LogEtaleSite : Type (u + 1) := IsLogEtale.{u}.FullSubcategory

namespace LogEtaleSite

/-- The covering families of the log-étale site are the surjective ones.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose). -/
def topology : GrothendieckTopology LogEtaleSite.{u} :=
  Precoverage.toGrothendieck
    { coverings Y := {P | ∀ p : Spec Y.obj.R, ∃ (Z : LogEtaleSite.{u}) (f : Z ⟶ Y),
        P f ∧ p ∈ Set.range (Spec.map f.hom.ring)} }

/-- The inclusion of the étale site of `M_ell`. -/
def ofEtale : EtaleSite.{u} ⥤ LogEtaleSite.{u} :=
  ObjectProperty.lift _ (IsEtaleClassified.ι ⋙ CompactifiedTotal.openInclusion)
    fun X => .inl ⟨X, ⟨Iso.refl _⟩⟩

/-- The functor from the affine schemes étale over `M̄_ell(Γ(N))` to the log-étale site. -/
def ofLevel (k : LevelType.Kind) (N : ℕ) :
    CompactifiedChart (IsEtaleOver ℤ (levelRing k.toLevelType.{u} N)) ⥤ LogEtaleSite.{u} :=
  ObjectProperty.lift _ (forgetLevel _) fun Z => .inr ⟨k, N, Z, ⟨Iso.refl _⟩⟩

/-- The log-étale site of `M̄_ell[1/n]`. -/
abbrev Away (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : LogEtaleSite.{u} => IsUnit (n : Y.obj.R)

/-- The map `M̄_ell(Γ(n)) → M̄_ell[1/n]` on affine schemes. -/
def levelToAway (n : ℕ) :
    CompactifiedChart (IsEtaleOver ℤ (levelRing LevelType.Kind.gamma.toLevelType.{u} n)) ⥤
      Away.{u} n :=
  ObjectProperty.lift _ (ofLevel .gamma n) fun Z => by
    let r : Spec Z.obj.left.R ⟶ Spec Z.obj.right.R := Z.obj.hom.right
    have : IsIso r := Z.property.2.1
    have h := Z.obj.left.isUnit.map (Spec.preimage (inv r)).hom
    rwa [map_natCast] at h

end LogEtaleSite

/-- The affine schemes étale over `(M̄_ell)^ord_{ℤ(p)}`, `p` prime: their rings are finitely
presented over `ℤ_(p)`.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered. -/
def IsOrdinaryChart (p : ℕ) [Fact p.Prime] :
    ObjectProperty (DeligneRapoport LevelType.gamma1.{u} 1) := fun X =>
  ∃ h : DeligneRapoport.ordinaryLocus p X, IsEtaleOver (Localization.AtPrime (Ideal.span {(p : ℤ)}))
    ((DeligneRapoport.ordinaryLocus p).ι ⋙ levelRing LevelType.gamma1 1) ⟨X, h⟩

section Sheaf

open FurtherTheory FurtherTheory.TopologicalModularForms FurtherNotions

/-- The commutative ring spectrum `A` is the cohomology theory of the group scheme `G` over `R`: its
homotopy groups vanish in odd degrees, it is weakly periodic, the isomorphism `i` identifies `R`
with `π₀A`, and the maps `x : Spec A⁰(ℂPᵐ) → G` identify the formal group `Spf A⁰(ℂP^∞)` with the
formal completion of `G`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276). -/
def IsCohomologyOfGroup {R : CommRingCat.{0}} (G : Over (Spec R)) [GrpObj G]
    (A : CommutativeRingSpectrum) (i : R ≅ (cohomologyRing.obj A).obj (op (.of PUnit)))
    (x : ∀ m, Over.mk (Spec.map (i.hom ≫ (cohomologyRing.obj A).map (CompHausLike.ofHom _
      (.const (ProjectiveSpace m) PUnit.unit)).op)) ⟶ G) : Prop :=
  (∀ k : ℤ, Odd k → Subsingleton ((underlyingSpectrum.obj A).homotopyGroup k)) ∧
  IsWeaklyPeriodic A ∧
  IsFormalGroup (cohomologyAlgebra A i.hom) (formalCompletion (algebraPoints (R := R) G)) x

/-- The presheaf `F` of commutative ring spectra is a structure sheaf for the log-étale topology of
`M̄_ell`: its value on a generalized elliptic curve `C → Spec R` is the cohomology theory of the
group `C^sm`, by identifications that are natural in the curve, and it is a homotopy sheaf.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose). -/
def IsLogStructureSheaf (F : LogEtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum) : Prop :=
  (∃ (i : (IsLogEtale.ι ⋙ CompactifiedTotal.ring).leftOp ≅
      F ⋙ cohomologyRing ⋙ (evaluation _ _).obj (op (.of PUnit)))
    (x : ∀ (Y : LogEtaleSite.{0}) (m : ℕ), Over.mk (Spec.map ((i.app (op Y)).hom ≫
      (cohomologyRing.obj (F.obj (op Y))).map (CompHausLike.ofHom _
        (.const (ProjectiveSpace m) PUnit.unit)).op)) ⟶ Y.obj.curve.smoothLocus),
    (∀ Y, IsCohomologyOfGroup (R := Y.obj.R) Y.obj.curve.smoothLocus (F.obj (op Y))
      (i.app (op Y)) (x Y)) ∧
    ∀ (Y Z : LogEtaleSite.{0}) (f : Y ⟶ Z) (m : ℕ),
      Spec.map ((cohomologyRing.map (F.map f.op)).app (op (.of (ProjectiveSpace m)))) ≫
        (x Z m).left = (x Y m).left ≫ f.hom.smoothMap) ∧
  IsHomotopySheaf stableEquivalences LogEtaleSite.topology F

/-- The commutative ring spectrum of an `E_∞`-ring. -/
def commutativeRingSpectrum (M : EInfinityModel.{u}) : M.Obj ⥤ CommutativeRingSpectrum :=
  M.ring ⋙ { obj A := A.spectrum, map φ := RepresentedTheory.Hom.spectrum φ }

end Sheaf

end ComplementaryLemmas

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

open ComplementaryLemmas

variable {P : TopCat.{0}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
  {M : EInfinityModel.{0}} {L : O.Lift M}

variable (L) in
/-- A Hill–Lawson extension of the sheaf `O^top` of `E_∞`-rings from `M_ell` to `M̄_ell`: a sheaf of
`E_∞`-rings on the log-étale site of `M̄_ell` whose values are the cohomology theories of the
generalized elliptic curves there, with an equivalence to `O^top` on the étale site of `M_ell`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose).
Catalogue: ht-con-hill-lawson-compactified-level-structure-sheaf-m-n-and-tmf-1.

See more: bruner-rognes-ass-tmf p.20
Convention: of the affine log-étale schemes over `M̄_ell` the site keeps those étale over `M_ell` or over one of the compactified stacks of level structures `Γ₀(N)`, `Γ₁(N)`, `Γ(N)`; a sheaf on all log-étale schemes restricts to it. -/
structure Lift.HillLawsonExtension where
  /-- The presheaf of `E_∞`-rings. -/
  obj : LogEtaleSite.{0}ᵒᵖ ⥤ M.Obj
  /-- It is a homotopy sheaf of elliptic cohomology theories. -/
  isLogStructureSheaf : IsLogStructureSheaf (obj ⋙ commutativeRingSpectrum M)
  /-- On `M_ell` it is `O^top`. -/
  restrict : (M.W.functorCategory _).Q.obj (LogEtaleSite.ofEtale.op ⋙ obj) ≅
    (M.W.functorCategory _).Q.obj L.obj

namespace Lift.HillLawsonExtension

variable (H : L.HillLawsonExtension)

/-- `Tmf[1/n] = O^top(M̄_ell[1/n])` for a Hill–Lawson extension, the homotopy limit of its values
over the log-étale site of `M̄_ell[1/n]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose).
Catalogue: ht-con-hill-lawson-compactified-level-structure-sheaf-m-n-and-tmf-1. -/
def tmfAway (n : ℕ) [(M.constLocalizedOn (LogEtaleSite.Away.{0} n)ᵒᵖ).IsLeftAdjoint] :
    M.W.Localization :=
  homotopyLimit ((ObjectProperty.ι _ : LogEtaleSite.Away.{0} n ⥤ _).op ⋙ H.obj)

/-- `Tmf(Γ, N) = O^top(M̄_ell(Γ(N)))`: `Tmf₀(N)`, `Tmf₁(N)`, `Tmf(N)` (non-connective) for
`k = gamma0, gamma1, gamma`. It is the homotopy limit of the values of a Hill–Lawson extension over
the affine schemes étale over `M̄_ell(Γ(N))`.
See more: Behrens, Topological modular and automorphic forms, p. 14, prose.
Catalogue: ht-def-tmf0-n-tmf1-n-tmf-n. -/
def tmfWithLevel (k : LevelType.Kind) (N : ℕ) [(M.constLocalizedOn
    (CompactifiedChart (IsEtaleOver ℤ (levelRing k.toLevelType.{0} N)))ᵒᵖ).IsLeftAdjoint] :
    M.W.Localization :=
  homotopyLimit ((LogEtaleSite.ofLevel k N).op ⋙ H.obj)

/-- `Tmf[1/n] → Tmf(n)`, restriction along the log-étale map `M̄(n) → M̄_ell[1/n]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.2, unnumbered (prose).
Catalogue: ht-con-hill-lawson-compactified-level-structure-sheaf-m-n-and-tmf-1. -/
def awayToLevel (n : ℕ) [(M.constLocalizedOn (LogEtaleSite.Away.{0} n)ᵒᵖ).IsLeftAdjoint]
    [(M.constLocalizedOn (CompactifiedChart (IsEtaleOver ℤ
      (levelRing LevelType.Kind.gamma.toLevelType.{0} n)))ᵒᵖ).IsLeftAdjoint] :
    H.tmfAway n ⟶ H.tmfWithLevel LevelType.Kind.gamma n :=
  homotopyLimitRes (LogEtaleSite.levelToAway n).op _

/-- `tmf₁(3)`: a connective cover of `Tmf₁(3)` (with `π_* = ℤ[1/3][a₁, a₃]`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (prose following
Remark 9.20).
Catalogue: ht-con-moduli-stack-of-elliptic-curves-with-gamma-1-3-level-structu. -/
abbrev ConnectiveTMFOneThree [(M.constLocalizedOn (CompactifiedChart (IsEtaleOver ℤ
    (levelRing LevelType.Kind.gamma1.toLevelType.{0} 3)))ᵒᵖ).IsLeftAdjoint] : Type _ :=
  M.ConnectiveCover (H.tmfWithLevel LevelType.Kind.gamma1 3)

/-- `Tmf^ord_(p) = O^top((M̄_ell)^ord_{ℤ(p)})`: the sections over the affine schemes étale over
`(M̄_ell)^ord_{ℤ(p)}` of the inverse image of a Hill–Lawson extension.
See more: Behrens, Topological modular and automorphic forms, p. 23, unnumbered.
Catalogue: ht-con-the-spectra-tmf-p-tmf-ord-p-tmf-ord-p. -/
def tmfOrdinary (p : ℕ) [Fact p.Prime]
    [(M.constLocalizedOn (CompactifiedChart (IsOrdinaryChart.{0} p))ᵒᵖ).IsLeftAdjoint]
    [(M.precompLocalized
      (Comma.fst (forgetLevel (IsOrdinaryChart.{0} p)) IsLogEtale.ι).op).IsRightAdjoint] :
    M.W.Localization :=
  (M.constLocalizedOn _).rightAdjoint.obj
    (inverseImage IsLogEtale.ι H.obj (forgetLevel (IsOrdinaryChart p)))

end Lift.HillLawsonExtension

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf
