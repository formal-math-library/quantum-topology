/-
Values of sentences and paragraphs with the formal inverses of identities and braidings
normalised.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.CounitUnique
import Canon.Lemmas.Bicategory.DualityFull

/-!
# Normalised values of binary sentences

In the value of a binary sentence the formal inverse `I_u*` of an identity is a chosen 1-cell
isomorphic to the identity, and the formal inverse `β_{a,b}*` of a braiding is the adjoint
inverse of the braiding. Replacing the first by the identity and the second, through the
syllepsis, by the opposite braiding gives the normalised value of a sentence, isomorphic to its
value. Every structure symbol of Table 2.5 has a normalised value, and conjugation with these
isomorphisms takes the value of a symbol to its normalised value.

## Main definitions

* `SymMonBicat.normHom`, `SymMonBicat.normIso`: the normalised value of a sentence and the
  isomorphism from its value.
* `SymMonBicat.normSymbol`: the normalised value of a structure symbol.

## Main results

* `SymMonBicat.evalSymbol₂_norm`: the value of a symbol is conjugate to its normalised value.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

/-- The unit of an adjoint equivalence is determined by its counit. -/
theorem unit_eq_of_leftZigzag_eq {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (i : f ≫ g ≅ 𝟙 a) {η η' : 𝟙 a ⟶ f ≫ g} (ε : g ≫ f ≅ 𝟙 b)
    (h : leftZigzag η ε.hom = (λ_ f).hom ≫ (ρ_ f).inv)
    (h' : leftZigzag η' ε.hom = (λ_ f).hom ≫ (ρ_ f).inv) : η = η' := by
  have e := h.trans h'.symm
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] at e
  rw [← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at e
  exact eq_of_whiskerRight_eq i e

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)

/-- The normalised value of the formal inverse of a structure symbol: the identity for an
identity, the opposite braiding for a braiding, the adjoint inverse otherwise. -/
def normSymbolInv : {a b : FreeMonoidalCategory G₀} → BinaryWord₁.Symbol G₀ a b →
    (N.evalWord o b ⟶ N.evalWord o a)
  | _, _, .id _ => 𝟙 _
  | _, _, .assoc a b c =>
    N.monoidal.assocInvApp (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.leftUnitor.inv.app (N.evalWord o a)
  | _, _, .rightUnitor a => N.monoidal.tensorUnit.rApp (N.evalWord o a)
  | _, _, .braid a b => N.symmetric.braiding.bApp (N.evalWord o b) (N.evalWord o a)

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The normalised value of a binary sentence. -/
def normHom : {a b : FreeMonoidalCategory G₀} → BinarySentence G₁ a b →
    (N.evalWord o a ⟶ N.evalWord o b)
  | _, _, .word (.gen f) => m f
  | _, _, .word (.sym x) => N.evalSymbolHom o x
  | _, _, .word (.symInv x) => N.normSymbolInv o x
  | _, _, .comp f g => normHom g ≫ normHom f
  | _, _, .tensor f g => N.monoidal.tensorHom (normHom f) (normHom g)

/-- The isomorphism from the value of a formal inverse to its normalised value: the given one
for an identity, the syllepsis for a braiding. -/
def normSymbolInvIso : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (N.evalSymbolInv o j x ≅ N.normSymbolInv o x)
  | _, _, .id a => (θ a).symm
  | _, _, .assoc _ _ _ => Iso.refl _
  | _, _, .leftUnitor _ => Iso.refl _
  | _, _, .rightUnitor _ => Iso.refl _
  | _, _, .braid a b =>
    (N.symmetric.syllepsis.app (N.evalWord o b) (N.evalWord o a)).symm

/-- The isomorphism from the value of a binary sentence to its normalised value. -/
def normIso : {a b : FreeMonoidalCategory G₀} → (f : BinarySentence G₁ a b) →
    (N.evalSentenceWith o j m f ≅ N.normHom o m f)
  | _, _, .word (.gen _) => Iso.refl _
  | _, _, .word (.sym _) => Iso.refl _
  | _, _, .word (.symInv x) => N.normSymbolInvIso o j θ x
  | _, _, .comp f g =>
    whiskerRightIso (normIso g) _ ≪≫ whiskerLeftIso _ (normIso f)
  | _, _, .tensor f g => N.monoidal.tensorHomIso (normIso f) (normIso g)

/-- The normalised value of the unit `η_x` of a structure symbol. -/
def normUnit : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (𝟙 (N.evalWord o a) ≅ N.evalSymbolHom o x ≫ N.normSymbolInv o x)
  | _, _, .id _ => (λ_ _).symm
  | _, _, .assoc a b c =>
    N.monoidal.associator.unitAppIso ((N.evalWord o a, N.evalWord o b), N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.leftUnitor.unitAppIso (N.evalWord o a)
  | _, _, .rightUnitor a => (N.monoidal.tensorUnit.rightUnitor.counitAppIso (N.evalWord o a)).symm
  | _, _, .braid a b =>
    (N.symmetric.syllepsis.fullTwistIso (N.evalWord o a) (N.evalWord o b)).symm

/-- The normalised value of the counit `ε_x` of a structure symbol. -/
def normCounit : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (N.normSymbolInv o x ≫ N.evalSymbolHom o x ≅ 𝟙 (N.evalWord o b))
  | _, _, .id _ => λ_ _
  | _, _, .assoc a b c =>
    N.monoidal.associator.counitAppIso ((N.evalWord o a, N.evalWord o b), N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.leftUnitor.counitAppIso (N.evalWord o a)
  | _, _, .rightUnitor a => (N.monoidal.tensorUnit.rightUnitor.unitAppIso (N.evalWord o a)).symm
  | _, _, .braid a b =>
    N.symmetric.syllepsis.fullTwistIso (N.evalWord o b) (N.evalWord o a)

/-- The normalised value of a structure symbol of Table 2.5. -/
def normSymbol : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    BinaryWord₂.Symbol G₁ f g → (N.normHom o m f ≅ N.normHom o m g)
  | _, _, _, _, .id _ => Iso.refl _
  | _, _, _, _, .assocComp f f' f'' =>
    (α_ (N.normHom o m f'') (N.normHom o m f') (N.normHom o m f)).symm
  | _, _, _, _, .rightUnitComp f => λ_ (N.normHom o m f)
  | _, _, _, _, .leftUnitComp f => ρ_ (N.normHom o m f)
  | _, _, _, _, .unit x => N.normUnit o x
  | _, _, _, _, .counit x => N.normCounit o x
  | _, _, _, _, .tensorator f g f' g' =>
    tensorator N.monoidal.tensor (N.normHom o m f') (N.normHom o m f)
      (N.normHom o m g') (N.normHom o m g)
  | _, _, _, _, .tensorUnit a a' => (N.monoidal.tensorIdIso (N.evalWord o a) (N.evalWord o a')).symm
  | _, _, _, _, .assocNat f g h =>
    (N.monoidal.assocNat (N.normHom o m f) (N.normHom o m g) (N.normHom o m h)).symm
  | _, _, _, _, .leftUnitNat f => (N.monoidal.tensorUnit.lNat (N.normHom o m f)).symm
  | _, _, _, _, .rightUnitNat f =>
    (N.monoidal.tensorUnit.rightUnitor.inv.naturality (N.normHom o m f)).symm
  | _, _, _, _, .braidNat f g =>
    (N.symmetric.braiding.bNat (N.normHom o m f) (N.normHom o m g)).symm
  | _, _, _, _, .pentagonator a b c d =>
    N.monoidal.pentagonator.app (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
      (N.evalWord o d)
  | _, _, _, _, .middleUnitor a b => N.middleUnitorIso (N.evalWord o a) (N.evalWord o b)
  | _, _, _, _, .leftUnitor₂ a b =>
    (N.monoidal.twoUnitors.leftApp (N.evalWord o a) (N.evalWord o b)).symm
  | _, _, _, _, .rightUnitor₂ a b => N.rightUnitorIso₂ (N.evalWord o a) (N.evalWord o b)
  | _, _, _, _, .hexR a b c =>
    N.symmetric.hexagonators.hexR (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, _, _, .hexS a b c =>
    N.symmetric.hexagonators.hexS (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, _, _, .syllepsis a b =>
    (N.symmetric.syllepsis.fullTwistIso (N.evalWord o a) (N.evalWord o b)).symm

/-- Moving an isomorphism of the inverse from the unit to the counit keeps the zigzag. -/
theorem leftZigzag_transport {B : Type*} [Bicategory B] {a b : B} {p : a ⟶ b} {q q' : b ⟶ a}
    (η : 𝟙 a ⟶ p ≫ q) (s : q' ≅ q) (ε : q ≫ p ⟶ 𝟙 b) :
    leftZigzag (η ≫ p ◁ s.inv) (s.hom ▷ p ≫ ε) = leftZigzag η ε := by
  simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, ← whiskerLeft_comp_assoc]

/-- The normalised unit of a braiding is the unit of its adjoint inverse followed by the
syllepsis. -/
theorem unitAppIso_whiskerLeft_syllepsis (A B : N.carrier) :
    (N.symmetric.braiding.unitAppIso (A, B)).hom ≫
        N.symmetric.braiding.bApp A B ◁ (N.symmetric.syllepsis.app B A).inv =
      (N.symmetric.syllepsis.fullTwistIso A B).inv := by
  refine unit_eq_of_leftZigzag_eq (N.symmetric.syllepsis.fullTwistIso A B)
    (N.symmetric.syllepsis.fullTwistIso B A) ?_ (N.symmetric.symmetric A B)
  have h := (N.symmetric.braiding.bAdjunction A B).left_triangle
  exact (leftZigzag_transport _ (N.symmetric.syllepsis.app B A) _).trans h

/-- The tensor product of two identity isomorphisms is an identity. -/
theorem tensorHomIso_refl {a b a' b' : N.carrier} (f : a ⟶ b) (g : a' ⟶ b') :
    N.monoidal.tensorHomIso (Iso.refl f) (Iso.refl g) = Iso.refl _ := by
  ext
  exact N.monoidal.tensor.map₂_id _

/-- An identity whiskered on both sides is an identity. -/
theorem whiskerIso_refl {B : Type*} [Bicategory B] {a b c : B} (p : a ⟶ b) (q : b ⟶ c) :
    whiskerRightIso (Iso.refl p) q ≪≫ whiskerLeftIso p (Iso.refl q) = Iso.refl (p ≫ q) := by
  ext
  simp

/-- A 2-cell into a composite, followed by an isomorphism of the second factor. -/
theorem comp_whiskerIso_left {B : Type*} [Bicategory B] {a b c : B} {r : a ⟶ c} {p : a ⟶ b}
    {q q' : b ⟶ c} (e : r ⟶ p ≫ q) (s : q ≅ q') {t : r ⟶ p ≫ q'} (h : e ≫ p ◁ s.hom = t) :
    e ≫ (whiskerRightIso (Iso.refl p) q ≪≫ whiskerLeftIso p s).hom = 𝟙 r ≫ t := by
  simp [h]

/-- A 2-cell out of a composite, preceded by an isomorphism of the first factor and its
inverse. -/
theorem whiskerIso_right_comp {B : Type*} [Bicategory B] {a b c : B} {r : a ⟶ c} {p p' : a ⟶ b}
    {q : b ⟶ c} (s : p' ≅ p) (e : p ≫ q ⟶ r) :
    e ≫ 𝟙 r = (whiskerRightIso s.symm q ≪≫ whiskerLeftIso p' (Iso.refl q)).hom ≫
      (whiskerRightIso s q).hom ≫ e := by
  simp [← comp_whiskerRight_assoc]

/-- An invertible square is natural in isomorphisms of two opposite sides if its underlying
2-cell is. -/
theorem square_inv_naturality {B : Type*} [Bicategory B] {a a' b b' : B} {u : a ⟶ b}
    {v : a' ⟶ b'} {F F' : a ⟶ a'} {G G' : b ⟶ b'} (n : F ≫ v ≅ u ≫ G) (n' : F' ≫ v ≅ u ≫ G')
    (α : F ≅ F') (β : G ≅ G') (h : α.hom ▷ v ≫ n'.hom = n.hom ≫ u ◁ β.hom) :
    n.inv ≫ (whiskerRightIso α v ≪≫ whiskerLeftIso F' (Iso.refl v)).hom =
      (whiskerRightIso (Iso.refl u) G ≪≫ whiskerLeftIso u β).hom ≫ n'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp [h]

/-- The tensorator is natural in isomorphisms. -/
theorem tensorator_hom_naturality {a b c a' b' c' : N.carrier} {f f₁ : b ⟶ c} {g g₁ : b' ⟶ c'}
    {f' f'₁ : a ⟶ b} {g' g'₁ : a' ⟶ b'} (α : f ≅ f₁) (β : g ≅ g₁) (α' : f' ≅ f'₁)
    (β' : g' ≅ g'₁) :
    (tensorator N.monoidal.tensor f' f g' g).hom ≫
        (N.monoidal.tensorHomIso (whiskerRightIso α' f ≪≫ whiskerLeftIso f'₁ α)
          (whiskerRightIso β' g ≪≫ whiskerLeftIso g'₁ β)).hom =
      ((N.monoidal.tensorHomIso α' β').hom ▷ N.monoidal.tensorHom f g ≫
          N.monoidal.tensorHom f'₁ g'₁ ◁ (N.monoidal.tensorHomIso α β).hom) ≫
        (tensorator N.monoidal.tensor f'₁ f₁ g'₁ g₁).hom := by
  simp only [tensorator, TensorAssociator.tensorHomIso, Iso.symm_hom]
  rw [Iso.inv_comp_eq]
  let p : (f' ×ₘ g' : (a, a') ⟶ (b, b')) ⟶ f'₁ ×ₘ g'₁ := α'.hom ×ₘ β'.hom
  let q : (f ×ₘ g : (b, b') ⟶ (c, c')) ⟶ f₁ ×ₘ g₁ := α.hom ×ₘ β.hom
  have h := N.monoidal.tensor.map₂_comp (p ▷ (f ×ₘ g)) ((f'₁ ×ₘ g'₁) ◁ q)
  rw [N.monoidal.tensor.map₂_whisker_right, N.monoidal.tensor.map₂_whisker_left] at h
  refine h.trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The value of a structure symbol is conjugate to its normalised value by the isomorphisms to
the normalised values of its source and target. -/
theorem evalSymbol₂_norm {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    (N.evalSymbol₂With o j θ m x).hom ≫ (N.normIso o j θ m g).hom =
      (N.normIso o j θ m f).hom ≫ (N.normSymbol o m x).hom := by
  cases x with
  | id f => simp [evalSymbol₂With, normSymbol]
  | assocComp f f' f'' =>
    simp [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom]
  | rightUnitComp f => simp [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
  | leftUnitComp f => simp [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
  | unit x =>
    cases x
    case id => simp [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom,
      normUnit, evalSymbolUnit, normSymbolInvIso, normSymbolInv, evalSymbolInv]
    case braid a b =>
      exact comp_whiskerIso_left _ _ (N.unitAppIso_whiskerLeft_syllepsis _ _)
    all_goals
      simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom, normUnit,
        evalSymbolUnit, normSymbolInvIso, normSymbolInv, evalSymbolInv]
      erw [whiskerIso_refl]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  | counit x =>
    cases x
    case id => simp [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom,
      normCounit, evalSymbolCounit, normSymbolInvIso, normSymbolInv, evalSymbolInv]
    case braid a b =>
      exact whiskerIso_right_comp _ _
    all_goals
      simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom,
        normCounit, evalSymbolCounit, normSymbolInvIso, normSymbolInv, evalSymbolInv]
      erw [whiskerIso_refl]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  | tensorator f g f' g' =>
    exact N.tensorator_hom_naturality (N.normIso o j θ m f) (N.normIso o j θ m g)
      (N.normIso o j θ m f') (N.normIso o j θ m g')
  | tensorUnit a a' =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | assocNat f g h =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    exact square_inv_naturality _ _
      (N.monoidal.tensorHomIso
        (N.monoidal.tensorHomIso (N.normIso o j θ m f) (N.normIso o j θ m g))
        (N.normIso o j θ m h))
      (N.monoidal.tensorHomIso (N.normIso o j θ m f)
        (N.monoidal.tensorHomIso (N.normIso o j θ m g) (N.normIso o j θ m h)))
      (N.monoidal.associator.hom.naturality_naturality
        (a := ((_, _), _)) (b := ((_, _), _))
        (f := (N.evalSentenceWith o j m f ×ₘ N.evalSentenceWith o j m g) ×ₘ N.evalSentenceWith o j m h)
        (g := (N.normHom o m f ×ₘ N.normHom o m g) ×ₘ N.normHom o m h)
        (((N.normIso o j θ m f).hom ×ₘ (N.normIso o j θ m g).hom) ×ₘ (N.normIso o j θ m h).hom))
  | leftUnitNat f =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    exact square_inv_naturality _ _
      (N.monoidal.tensorHomIso (Iso.refl _) (N.normIso o j θ m f)) (N.normIso o j θ m f)
      (N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality (N.normIso o j θ m f).hom)
  | rightUnitNat f =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    exact square_inv_naturality _ _ (N.normIso o j θ m f)
      (N.monoidal.tensorHomIso (N.normIso o j θ m f) (Iso.refl _))
      (N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality (N.normIso o j θ m f).hom)
  | braidNat f g =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    exact square_inv_naturality _ _
      (N.monoidal.tensorHomIso (N.normIso o j θ m f) (N.normIso o j θ m g))
      (N.monoidal.tensorHomIso (N.normIso o j θ m g) (N.normIso o j θ m f))
      (N.symmetric.braiding.hom.naturality_naturality
        (a := (_, _)) (b := (_, _))
        (f := N.evalSentenceWith o j m f ×ₘ N.evalSentenceWith o j m g)
        (g := N.normHom o m f ×ₘ N.normHom o m g)
        ((N.normIso o j θ m f).hom ×ₘ (N.normIso o j θ m g).hom))
  | pentagonator a b c d =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | middleUnitor a b =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | leftUnitor₂ a b =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | rightUnitor₂ a b =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | hexR a b c =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | hexS a b c =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom,
      normSymbolInvIso, normSymbolInv, evalSymbolInv]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | syllepsis a b =>
    simp only [evalSymbol₂With, normSymbol, normIso, evalSentenceWith, normHom, evalSymbolHom]
    repeat (first | erw [tensorHomIso_refl] | erw [whiskerIso_refl])
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

/-- The normalised value of a 2-cell between values of sentences: its conjugate by the
isomorphisms to the normalised values. -/
def normCell {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g) :
    N.normHom o m f ⟶ N.normHom o m g :=
  (N.normIso o j θ m f).inv ≫ x ≫ (N.normIso o j θ m g).hom

/-- The normalised value of a paragraph. -/
def normParagraph {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) : N.normHom o m f ⟶ N.normHom o m g :=
  N.normCell o j θ m (N.evalParagraphWith o j θ m t p)

/-- Two cells with equal normalised values are equal. -/
theorem normCell_inj {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {x y : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g}
    (h : N.normCell o j θ m x = N.normCell o j θ m y) : x = y := by
  simpa [normCell] using h

/-- Normalisation respects vertical composition. -/
theorem normCell_comp {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (x : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)
    (y : N.evalSentenceWith o j m g ⟶ N.evalSentenceWith o j m h) :
    N.normCell o j θ m (x ≫ y) = N.normCell o j θ m x ≫ N.normCell o j θ m y := by
  simp [normCell]

/-- The normalised value of a concatenation. -/
theorem normParagraph_cons {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (x : Paragraph.Atom G₂ g h) (p : Paragraph G₂ f g) :
    N.normParagraph o j θ m t (.cons x p) =
      N.normParagraph o j θ m t p ≫ N.normCell o j θ m (N.evalAtomWith o j θ m t x) := by
  rw [normParagraph, evalParagraphWith, evalParagraphOf, normCell_comp]
  rfl

/-- The normalised value of a structure symbol. -/
theorem normCell_sym {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    N.normCell o j θ m (N.evalSymbol₂With o j θ m x).hom = (N.normSymbol o m x).hom := by
  simp [normCell, N.evalSymbol₂_norm o j θ m x]

/-- The normalised value of the formal inverse of a structure symbol. -/
theorem normCell_symInv {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    N.normCell o j θ m (N.evalSymbol₂With o j θ m x).inv = (N.normSymbol o m x).inv := by
  rw [normCell, Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    N.evalSymbol₂_norm o j θ m x]

/-- Conjugation respects horizontal composition. -/
theorem conj_hcomp {B : Type*} [Bicategory B] {a b c : B} {p₀ p₁ q₀ q₁ : a ⟶ b}
    {r₀ r₁ s₀ s₁ : b ⟶ c} (e₀ : p₀ ≅ q₀) (e₁ : p₁ ≅ q₁) (d₀ : r₀ ≅ s₀) (d₁ : r₁ ≅ s₁)
    (x : p₀ ⟶ p₁) (y : r₀ ⟶ r₁) :
    (whiskerRightIso e₀ r₀ ≪≫ whiskerLeftIso q₀ d₀).inv ≫ (x ▷ r₀ ≫ p₁ ◁ y) ≫
        (whiskerRightIso e₁ r₁ ≪≫ whiskerLeftIso q₁ d₁).hom =
      (e₀.inv ≫ x ≫ e₁.hom) ▷ s₀ ≫ q₁ ◁ (d₀.inv ≫ y ≫ d₁.hom) := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc e₁.hom y, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp, whisker_exchange_assoc, ← whiskerLeft_comp]
  simp only [Category.assoc]

/-- Normalisation respects horizontal composition. -/
theorem normCell_hcomp {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b}
    (x : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)
    (x' : N.evalSentenceWith o j m f' ⟶ N.evalSentenceWith o j m g') :
    N.normCell o j θ m (f := f.comp f') (g := g.comp g')
        (x' ▷ N.evalSentenceWith o j m f ≫ N.evalSentenceWith o j m g' ◁ x) =
      N.normCell o j θ m x' ▷ N.normHom o m f ≫ N.normHom o m g' ◁ N.normCell o j θ m x := by
  exact conj_hcomp (N.normIso o j θ m f') (N.normIso o j θ m g') (N.normIso o j θ m f)
    (N.normIso o j θ m g) x' x

/-- Normalisation respects the tensor product. -/
theorem normCell_tensor {a b a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {f' g' : BinarySentence G₁ a' b'}
    (x : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)
    (x' : N.evalSentenceWith o j m f' ⟶ N.evalSentenceWith o j m g') :
    N.normCell o j θ m (f := f.tensor f') (g := g.tensor g')
        (tensorMap₂ N.monoidal.tensor x x') =
      tensorMap₂ N.monoidal.tensor (N.normCell o j θ m x) (N.normCell o j θ m x') := by
  simp only [normCell, normIso]
  exact (congrArg _ (N.monoidal.tensor.map₂_comp _ _).symm).trans
    (N.monoidal.tensor.map₂_comp _ _).symm

end SymMonBicat

end CategoryTheory.Bicategory
