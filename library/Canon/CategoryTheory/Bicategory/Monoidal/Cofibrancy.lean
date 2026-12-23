import Canon.CategoryTheory.Bicategory.Monoidal.Presentation

universe w v w' v' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

local notation "BW" => FreeMonoidalCategory
local notation "BS" => BinarySentence

/-- The square of inverse equivalences, `v ≫ e'⁻¹ ≅ e⁻¹ ≫ u`, mate of a square
`u ≫ e' ≅ e ≫ v` (the value of `ψ̃` on `r_u` and on the formal inverses `x*`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def Equivalence.invSquare {B : Type*} [Bicategory B] {X Y X' Y' : B} (e : X ≌ Y) (e' : X' ≌ Y')
    {u : X ⟶ X'} {v : Y ⟶ Y'} (n : u ≫ e'.hom ≅ e.hom ≫ v) : v ≫ e'.inv ≅ e.inv ≫ u :=
  (λ_ _).symm ≪≫ whiskerRightIso e.counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso e.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u e'.unit.symm ≪≫ ρ_ u)

namespace SymmetricMonoidalBicat

variable (N : SymmetricMonoidalBicat.{u, u, u}) {G₀ : Type u} {G₁ : BW G₀ → BW G₀ → Type u}
  {o o' o'' : G₀ → N.carrier}

/-- The extension `ψ̃ : BW(G₀) → M₁` of components `ψ(a) : φ₀(a) ⟶ φ₁(a)` by evaluation in `M`:
`ψ̃(1) = 𝟙_I`, `ψ̃(u ⊗ v) = ψ̃(u) ⊗ ψ̃(v)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def wordApp (ψ : ∀ x, o x ⟶ o' x) : (a : BW G₀) → (N.evalObj o a ⟶ N.evalObj o' a)
  | .of x => ψ x
  | .unit => 𝟙 _
  | .tensor a b => N.tensor.tensorHom (wordApp ψ a) (wordApp ψ b)

/-- The extension of 2-morphism data `m(a) : ψ(a) ⟶ θ(a)` to binary words: `1 ↦ id`, `⊗ ↦ ⊗`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def wordApp₂ {ψ θ : ∀ x, o x ⟶ o' x} (m : ∀ x, ψ x ⟶ θ x) :
    (a : BW G₀) → (N.wordApp ψ a ⟶ N.wordApp θ a)
  | .of x => m x
  | .unit => 𝟙 _
  | .tensor a b => N.tensor.tensor.map₂ (wordApp₂ m a ×ₘ wordApp₂ m b)

/-- `ψ̃` on a Table 2.4 symbol: the structure 2-morphism realising it as a transformation,
`(rᶜ)⁻¹ ∘ ℓ` on `I_u`, the naturality cells of `α`, `ℓ`, `β`, and on `r_u` (valued `r•`) the mate
of that of `r`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def symbolNat (ψ : ∀ x, o x ⟶ o' x) : {a b : BW G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (N.wordApp ψ a ≫ (N.evalSymbol₁ o' x).hom ≅ (N.evalSymbol₁ o x).hom ≫ N.wordApp ψ b)
  | _, _, .id a => idNat (N.wordApp ψ a)
  | _, _, .assoc a b c => N.tensor.assocNat (N.wordApp ψ a) (N.wordApp ψ b) (N.wordApp ψ c)
  | _, _, .leftUnitor a => N.unit.lNat (N.wordApp ψ a)
  | _, _, .rightUnitor a => Equivalence.invSquare (N.unit.rightUnitor.appEquivalence
      (N.evalObj o a)) (N.unit.rightUnitor.appEquivalence (N.evalObj o' a))
      (N.unit.rNat (N.wordApp ψ a))
  | _, _, .braid a b => N.str.braiding.bNat (N.wordApp ψ a) (N.wordApp ψ b)

/-- The extension `ψ̃ : BS(G₁) → M₂` of the squares `ψ(f) : ψ̃(a) ≫ φ₁(f) ⇒ φ₀(f) ≫ ψ̃(b)`:
`symbolNat` on symbols, its mate on formal inverses, tensorators on `f ⊗ f'`, pasting on `f ∘ g`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def sentenceNat {m : ∀ {a b : BW G₀}, G₁ a b → (N.evalObj o a ⟶ N.evalObj o b)}
    {m' : ∀ {a b : BW G₀}, G₁ a b → (N.evalObj o' a ⟶ N.evalObj o' b)} (ψ : ∀ x, o x ⟶ o' x)
    (n : ∀ {a b : BW G₀} (f : G₁ a b), N.wordApp ψ a ≫ m' f ≅ m f ≫ N.wordApp ψ b) :
    {a b : BW G₀} → (s : BS G₁ a b) → (N.wordApp ψ a ≫ N.evalSentence o' (.canonical N o') m' s ≅
      N.evalSentence o (.canonical N o) m s ≫ N.wordApp ψ b)
  | _, _, .word (.gen f) => n f
  | _, _, .word (.sym x) => N.symbolNat ψ x
  | _, _, .word (.symInv x) =>
    Equivalence.invSquare (N.evalSymbol₁ o x) (N.evalSymbol₁ o' x) (N.symbolNat ψ x)
  | _, _, .comp f g => pasteNat (sentenceNat ψ n g) (sentenceNat ψ n f)
  | _, _, .tensor f g => N.tensor.tensorNat (sentenceNat ψ n f) (sentenceNat ψ n g)

/-- The comparison `(ψ ≫ ψ')~(a) ≅ ψ̃(a) ≫ ψ̃'(a)` on binary words (Def. A.9 composition).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def wordAppComp (ψ : ∀ x, o x ⟶ o' x) (ψ' : ∀ x, o' x ⟶ o'' x) :
    (a : BW G₀) → (N.wordApp (fun x => ψ x ≫ ψ' x) a ≅ N.wordApp ψ a ≫ N.wordApp ψ' a)
  | .of _ => Iso.refl _
  | .unit => (λ_ _).symm
  | .tensor a b => N.tensor.tensorHomIso (wordAppComp ψ ψ' a) (wordAppComp ψ ψ' b) ≪≫
    N.tensor.tensor.mapComp (N.wordApp ψ a ×ₘ N.wordApp ψ b) (N.wordApp ψ' a ×ₘ N.wordApp ψ' b)

/-- The comparison `(𝟙)~(a) ≅ 𝟙` on binary words for identity components.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def wordAppId (o : G₀ → N.carrier) :
    (a : BW G₀) → (N.wordApp (fun x => 𝟙 (o x)) a ≅ 𝟙 (N.evalObj o a))
  | .of _ => Iso.refl _
  | .unit => Iso.refl _
  | .tensor a b => N.tensor.tensorHomIso (wordAppId o a) (wordAppId o b) ≪≫
    N.tensor.tensorIdIso (N.evalObj o a) (N.evalObj o b)

/-- The squares of the composite `ψ ≫ ψ'` of 1-morphisms of G(M): the vertical pasting of
`ψ(f)` and `ψ'(f)`, conjugated by `wordAppComp`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
def compNat {m : ∀ {a b : BW G₀}, G₁ a b → (N.evalObj o a ⟶ N.evalObj o b)}
    {m' : ∀ {a b : BW G₀}, G₁ a b → (N.evalObj o' a ⟶ N.evalObj o' b)}
    {m'' : ∀ {a b : BW G₀}, G₁ a b → (N.evalObj o'' a ⟶ N.evalObj o'' b)}
    (ψ : ∀ x, o x ⟶ o' x) (ψ' : ∀ x, o' x ⟶ o'' x)
    (n : ∀ {a b : BW G₀} (f : G₁ a b), N.wordApp ψ a ≫ m' f ≅ m f ≫ N.wordApp ψ b)
    (n' : ∀ {a b : BW G₀} (f : G₁ a b), N.wordApp ψ' a ≫ m'' f ≅ m' f ≫ N.wordApp ψ' b)
    {a b : BW G₀} (f : G₁ a b) : N.wordApp (fun x => ψ x ≫ ψ' x) a ≫ m'' f ≅
      m f ≫ N.wordApp (fun x => ψ x ≫ ψ' x) b :=
  whiskerRightIso (N.wordAppComp ψ ψ' a) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (n' f) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (n f) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (N.wordAppComp ψ ψ' b).symm

end SymmetricMonoidalBicat

namespace SymmetricMonoidalComputad

variable (G : SymmetricMonoidalComputad.{u}) (N : SymmetricMonoidalBicat.{u, u, u})

/-- An object of G(M) (G-shaped data): `φ : (G₀, G₁, G₂) → (M₀, M₁, M₂)` with the sources and
targets of `φ(f)`, `φ(ε)` the values `φ̃` of those of `f`, `ε`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
structure Shape where
  /-- `φ` on generating objects. -/
  obj : G.gen₀ → N.carrier
  /-- `φ` on generating 1-morphisms. -/
  hom {a b : BW G.gen₀} : G.gen₁ a b → (N.evalObj obj a ⟶ N.evalObj obj b)
  /-- `φ` on generating 2-morphisms. -/
  hom₂ {a b : BW G.gen₀} {f g : BS G.gen₁ a b} : G.gen₂ f g →
    (N.evalSentence obj (.canonical N obj) hom f ⟶ N.evalSentence obj (.canonical N obj) hom g)

variable {G N}

/-- A 1-morphism `ψ : φ₀ ⟶ φ₁` of G(M): `ψ(a) : φ₀(a) ⟶ φ₁(a)` and invertible
`ψ(f) : ψ̃(a) ≫ φ₁(f) ⇒ φ₀(f) ≫ ψ̃(b)`, with the naturality square at every `ε ∈ G₂`.
Invertibility of `ψ(f)` (the `≅` in `nat`) is the library's choice.
Def. 2.76 (pdf pp. 177–179), Def. A.6, Theorem 2.78.
Not claimed: the lax reading with non-invertible squares `ψ(f)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
structure Shape.Hom (φ₀ φ₁ : G.Shape N) where
  /-- The components `ψ(a)`. -/
  app (x : G.gen₀) : φ₀.obj x ⟶ φ₁.obj x
  /-- The squares `ψ(f)`. -/
  nat {a b : BW G.gen₀} (f : G.gen₁ a b) : N.wordApp app a ≫ φ₁.hom f ≅ φ₀.hom f ≫ N.wordApp app b
  /-- The naturality square at `ε : f ⇒ g`. -/
  naturality₂ {a b : BW G.gen₀} {f g : BS G.gen₁ a b} (e : G.gen₂ f g) :
    N.wordApp app a ◁ φ₁.hom₂ e ≫ (N.sentenceNat app nat g).hom =
      (N.sentenceNat app nat f).hom ≫ φ₀.hom₂ e ▷ N.wordApp app b

/-- A 2-morphism `m : ψ ⟶ θ` of G(M): `m(a) : ψ(a) ⟶ θ(a)`, natural for every `f ∈ G₁`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
structure Shape.Hom₂ {φ₀ φ₁ : G.Shape N} (ψ θ : φ₀.Hom φ₁) where
  /-- The components `m(a)`. -/
  app (x : G.gen₀) : ψ.app x ⟶ θ.app x
  /-- The naturality square at `f`. -/
  naturality {a b : BW G.gen₀} (f : G.gen₁ a b) :
    N.wordApp₂ app a ▷ φ₁.hom f ≫ (θ.nat f).hom = (ψ.nat f).hom ≫ φ₀.hom f ◁ N.wordApp₂ app b

variable (G N) in
/-- The bicategory G(M): a bicategory on shapes whose 1- and 2-morphisms are `Shape.Hom`,
`Shape.Hom₂`; composites of 1-morphisms as transformations (Def. A.9), 2-morphisms composed and
whiskered pointwise, associators and unitors those of `M`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.76.
Catalogue: qt-def-the-bicategory-g-m-of-g-shaped-data-in-a-symmetric-monoidal. -/
structure ShapeBicategory [Bicategory.{w, v} (G.Shape N)] where
  /-- The 1-morphisms are the `Shape.Hom`. -/
  homEquiv (φ₀ φ₁ : G.Shape N) : (φ₀ ⟶ φ₁) ≃ φ₀.Hom φ₁
  /-- The 2-morphisms are the `Shape.Hom₂`. -/
  hom₂Equiv {φ₀ φ₁ : G.Shape N} (ψ θ : φ₀ ⟶ φ₁) :
    (ψ ⟶ θ) ≃ Shape.Hom₂ (homEquiv φ₀ φ₁ ψ) (homEquiv φ₀ φ₁ θ)
  /-- The identity has identity components. -/
  app_id (φ : G.Shape N) : (homEquiv φ φ (𝟙 φ)).app = fun x => 𝟙 (φ.obj x)
  /-- The identity has the squares `ℓ ∘ (rᶜ)⁻¹`, up to `wordAppId`. -/
  nat_id (φ : G.Shape N) {a b : BW G.gen₀} (f : G.gen₁ a b) : (homEquiv φ φ (𝟙 φ)).nat f ≍
    (whiskerRightIso (N.wordAppId φ.obj a) (φ.hom f) ≪≫ λ_ (φ.hom f) ≪≫ (ρ_ (φ.hom f)).symm ≪≫
      whiskerLeftIso (φ.hom f) (N.wordAppId φ.obj b).symm)
  /-- A composite has the composite components. -/
  app_comp {φ₀ φ₁ φ₂ : G.Shape N} (ψ : φ₀ ⟶ φ₁) (ψ' : φ₁ ⟶ φ₂) :
    (homEquiv φ₀ φ₂ (ψ ≫ ψ')).app = fun x => (homEquiv φ₀ φ₁ ψ).app x ≫ (homEquiv φ₁ φ₂ ψ').app x
  /-- A composite has the pasted squares (`compNat`). -/
  nat_comp {φ₀ φ₁ φ₂ : G.Shape N} (ψ : φ₀ ⟶ φ₁) (ψ' : φ₁ ⟶ φ₂) {a b : BW G.gen₀}
    (f : G.gen₁ a b) : (homEquiv φ₀ φ₂ (ψ ≫ ψ')).nat f ≍
      N.compNat _ _ (homEquiv φ₀ φ₁ ψ).nat (homEquiv φ₁ φ₂ ψ').nat f
  /-- Identity 2-morphisms are pointwise. -/
  app₂_id {φ₀ φ₁ : G.Shape N} (ψ : φ₀ ⟶ φ₁) (x : G.gen₀) : (hom₂Equiv ψ ψ (𝟙 ψ)).app x = 𝟙 _
  /-- Vertical composition is pointwise. -/
  app₂_comp {φ₀ φ₁ : G.Shape N} {ψ θ χ : φ₀ ⟶ φ₁} (η : ψ ⟶ θ) (η' : θ ⟶ χ) (x : G.gen₀) :
    (hom₂Equiv ψ χ (η ≫ η')).app x = (hom₂Equiv ψ θ η).app x ≫ (hom₂Equiv θ χ η').app x
  /-- Left whiskering is pointwise. -/
  app₂_whiskerLeft {φ₀ φ₁ φ₂ : G.Shape N} (ψ : φ₀ ⟶ φ₁) {θ χ : φ₁ ⟶ φ₂} (η : θ ⟶ χ)
    (x : G.gen₀) : (hom₂Equiv _ _ (ψ ◁ η)).app x ≍
      (homEquiv φ₀ φ₁ ψ).app x ◁ (hom₂Equiv θ χ η).app x
  /-- Right whiskering is pointwise. -/
  app₂_whiskerRight {φ₀ φ₁ φ₂ : G.Shape N} {ψ θ : φ₀ ⟶ φ₁} (η : ψ ⟶ θ) (χ : φ₁ ⟶ φ₂)
    (x : G.gen₀) : (hom₂Equiv _ _ (η ▷ χ)).app x ≍
      (hom₂Equiv ψ θ η).app x ▷ (homEquiv φ₁ φ₂ χ).app x
  /-- The associator is that of `M`. -/
  app₂_associator {φ₀ φ₁ φ₂ φ₃ : G.Shape N} (ψ : φ₀ ⟶ φ₁) (ψ' : φ₁ ⟶ φ₂) (ψ'' : φ₂ ⟶ φ₃)
    (x : G.gen₀) : (hom₂Equiv _ _ (α_ ψ ψ' ψ'').hom).app x ≍ (α_ ((homEquiv _ _ ψ).app x)
      ((homEquiv _ _ ψ').app x) ((homEquiv _ _ ψ'').app x)).hom
  /-- The left unitor is that of `M`. -/
  app₂_leftUnitor {φ₀ φ₁ : G.Shape N} (ψ : φ₀ ⟶ φ₁) (x : G.gen₀) :
    (hom₂Equiv _ _ (λ_ ψ).hom).app x ≍ (λ_ ((homEquiv _ _ ψ).app x)).hom
  /-- The right unitor is that of `M`. -/
  app₂_rightUnitor {φ₀ φ₁ : G.Shape N} (ψ : φ₀ ⟶ φ₁) (x : G.gen₀) :
    (hom₂Equiv _ _ (ρ_ ψ).hom).app x ≍ (ρ_ ((homEquiv _ _ ψ).app x)).hom

end SymmetricMonoidalComputad

/-- `κ` exhibits `F` as the free symmetric monoidal bicategory F(G) (strictly): bijective on
objects (binary words) and 1-morphisms (binary sentences), surjective on 2-morphisms with kernel
exactly F(G)'s identification `~`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.11,
unnumbered (just before Proposition 2.77).
Catalogue: qt-con-canonical-strict-homomorphism-from-g-m-to-the-homomorphism-b. -/
def SymmetricMonoidalBicat.Interpretation.IsFree {G : SymmetricMonoidalComputad.{u}}
    {F : SymmetricMonoidalBicat.{u, u, u}} (κ : F.Interpretation G.gen₂) : Prop :=
  Function.Bijective (F.evalObj κ.obj) ∧
    (∀ a b : BW G.gen₀,
      Function.Bijective fun s : BS G.gen₁ a b => F.evalSentence κ.obj κ.inverses κ.hom s) ∧
    ∀ {a b : BW G.gen₀} (f g : BS G.gen₁ a b),
      Function.Surjective (fun p : Paragraph G.gen₂ f g => κ.evalParagraph p) ∧
      ∀ p q : Paragraph G.gen₂ f g, κ.evalParagraph p = κ.evalParagraph q ↔ G.FreeRel p q

end CategoryTheory.Bicategory
