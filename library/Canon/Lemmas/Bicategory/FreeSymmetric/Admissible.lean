/-
Admissible congruences on the paragraphs of a symmetric monoidal 2-computad: those whose classes
form a symmetric monoidal bicategory under the formal operations.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Laws
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalComputad

variable (G : SymmetricMonoidalComputad.{u})

/-- A relation on the paragraphs with given source and target, for all sources and targets. -/
abbrev ParRel : Type u :=
  ∀ ⦃a b : FreeMonoidalCategory G.gen₀⦄ ⦃f g : BinarySentence G.gen₁ a b⦄,
    Paragraph G.gen₂ f g → Paragraph G.gen₂ f g → Prop

variable {G}

/-- A relation on paragraphs is a *congruence* if it is an equivalence relation on each set of
parallel paragraphs, compatible with concatenation `∘`, with `∗` and with `⊗`. -/
def IsCongruence (r : ParRel G) : Prop :=
  (∀ ⦃a b : FreeMonoidalCategory G.gen₀⦄ ⦃f g : BinarySentence G.gen₁ a b⦄,
    _root_.Equivalence (@r a b f g)) ∧
  (∀ ⦃a b : FreeMonoidalCategory G.gen₀⦄ ⦃f g h : BinarySentence G.gen₁ a b⦄
    ⦃p p' : Paragraph G.gen₂ g h⦄ ⦃q q' : Paragraph G.gen₂ f g⦄,
    r p p' → r q q' → r (p.append q) (p'.append q')) ∧
  (∀ ⦃a b c : FreeMonoidalCategory G.gen₀⦄ ⦃f g : BinarySentence G.gen₁ b c⦄
    ⦃f' g' : BinarySentence G.gen₁ a b⦄ ⦃p p' : Paragraph G.gen₂ f g⦄
    ⦃q q' : Paragraph G.gen₂ f' g'⦄, r p p' → r q q' →
      r (.single (.hcomp p q)) (.single (.hcomp p' q'))) ∧
  ∀ ⦃a b a' b' : FreeMonoidalCategory G.gen₀⦄ ⦃f g : BinarySentence G.gen₁ a b⦄
    ⦃f' g' : BinarySentence G.gen₁ a' b'⦄ ⦃p p' : Paragraph G.gen₂ f g⦄
    ⦃q q' : Paragraph G.gen₂ f' g'⦄, r p p' → r q q' →
      r (.single (.tensor p q)) (.single (.tensor p' q'))

/-- The classes of the paragraphs from `f` to `g` under `r`. -/
def Hom₂ (r : ParRel G) {a b : FreeMonoidalCategory G.gen₀} (f g : BinarySentence G.gen₁ a b) :
    Type u :=
  Quot (@r a b f g)

variable {r : ParRel G}

/-- The class of a symbol `x` of Table 2.5. -/
def Hom₂.sym (r : ParRel G) {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    (x : BinaryWord₂.Symbol G.gen₁ f g) : Hom₂ r f g :=
  Quot.mk _ (.single (.word (.sym x)))

/-- The class of the formal inverse `x⁻¹` of a symbol of Table 2.5. -/
def Hom₂.symInv (r : ParRel G) {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (x : BinaryWord₂.Symbol G.gen₁ f g) : Hom₂ r g f :=
  Quot.mk _ (.single (.word (.symInv x)))

/-- Vertical composition of classes, first `η` then `θ`: the class of the concatenation. -/
def Hom₂.vcomp (hc : IsCongruence r) {a b : FreeMonoidalCategory G.gen₀}
    {f g h : BinarySentence G.gen₁ a b} (η : Hom₂ r f g) (θ : Hom₂ r g h) : Hom₂ r f h :=
  Quot.map₂ (fun p q => q.append p) (fun p _ _ hq => hc.2.1 hq (hc.1.refl p))
    (fun _ _ q hp => hc.2.1 (hc.1.refl q) hp) η θ

/-- Horizontal composition `η ∗ η'` of classes. -/
def Hom₂.hcomp (hc : IsCongruence r) {a b c : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ b c} {f' g' : BinarySentence G.gen₁ a b} (η : Hom₂ r f g)
    (η' : Hom₂ r f' g') : Hom₂ r (f.comp f') (g.comp g') :=
  Quot.map₂ (fun p q => .single (.hcomp p q)) (fun p _ _ hq => hc.2.2.1 (hc.1.refl p) hq)
    (fun _ _ q hp => hc.2.2.1 hp (hc.1.refl q)) η η'

/-- The tensor `η ⊗ η'` of classes. -/
def Hom₂.tensor (hc : IsCongruence r) {a b a' b' : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} {f' g' : BinarySentence G.gen₁ a' b'} (η : Hom₂ r f g)
    (η' : Hom₂ r f' g') : Hom₂ r (f.tensor f') (g.tensor g') :=
  Quot.map₂ (fun p q => .single (.tensor p q)) (fun p _ _ hq => hc.2.2.2 (hc.1.refl p) hq)
    (fun _ _ q hp => hc.2.2.2 hp (hc.1.refl q)) η η'

/-- The binary words in `G₀`, with the binary sentences in `G₁` as 1-cells and the classes of
paragraphs under the congruence `r` as 2-cells. -/
def Cells (r : ParRel G) (_hc : IsCongruence r) : Type u := FreeMonoidalCategory G.gen₀

instance (r : ParRel G) (hc : IsCongruence r) : CategoryStruct.{u} (Cells r hc) where
  Hom a b := BinarySentence G.gen₁ a b
  id a := .word (.sym (.id a))
  comp f g := .comp g f

instance (r : ParRel G) (hc : IsCongruence r) (a b : Cells r hc) : CategoryStruct.{u} (a ⟶ b) where
  Hom f g := Hom₂ r f g
  id f := Hom₂.sym r (.id f)
  comp := Hom₂.vcomp hc

/-- Left whiskering `f ◁ η` of classes: `η ∗ id_f`. -/
def Cells.whiskerLeft (hc : IsCongruence r) ⦃a b c : Cells r hc⦄ (f : a ⟶ b) ⦃g h : b ⟶ c⦄
    (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  Hom₂.hcomp hc η (𝟙 f)

/-- Right whiskering `η ▷ h` of classes: `id_h ∗ η`. -/
def Cells.whiskerRight (hc : IsCongruence r) ⦃a b c : Cells r hc⦄ ⦃f g : a ⟶ b⦄ (η : f ⟶ g)
    (h : b ⟶ c) : f ≫ h ⟶ g ≫ h :=
  Hom₂.hcomp hc (𝟙 h) η

/-- The first layer of laws: `r` is a congruence whose classes form a bicategory, with binary
words as objects, binary sentences as 1-morphisms composed by `∘`, vertical composition by
concatenation, whiskerings `η ∗ id_f` and `id_h ∗ η`, identities `id_f`, and the classes of
`aᶜ`, `rᶜ`, `ℓᶜ` as associator and unitors; moreover the class of each symbol `x` of Table 2.5
has the class of `x⁻¹` as inverse, and `η ∗ η'` is the composite of `id ∗ η'` and `η ∗ id`. -/
def Laws₁ (r : ParRel G) : Prop :=
  ∃ hc : IsCongruence r,
    BicategoryLaws (Cells r hc) (Cells.whiskerLeft hc) (Cells.whiskerRight hc)
      (fun _ _ _ _ f g h => Hom₂.symInv r (.assocComp h g f))
      (fun _ _ _ _ f g h => Hom₂.sym r (.assocComp h g f))
      (fun _ _ f => Hom₂.sym r (.rightUnitComp f)) (fun _ _ f => Hom₂.symInv r (.rightUnitComp f))
      (fun _ _ f => Hom₂.sym r (.leftUnitComp f)) (fun _ _ f => Hom₂.symInv r (.leftUnitComp f)) ∧
    (∀ ⦃a b : Cells r hc⦄ ⦃f g : a ⟶ b⦄ (x : BinaryWord₂.Symbol G.gen₁ f g),
      Hom₂.sym r x ≫ Hom₂.symInv r x = 𝟙 f ∧ Hom₂.symInv r x ≫ Hom₂.sym r x = 𝟙 g) ∧
    ∀ ⦃a b c : Cells r hc⦄ ⦃f g : b ⟶ c⦄ ⦃f' g' : a ⟶ b⦄ (η : f ⟶ g) (η' : f' ⟶ g'),
      Cells.whiskerRight hc η' f ≫ Cells.whiskerLeft hc g' η = Hom₂.hcomp hc η η'

/-- The binary words in `G₀`, as the objects of the bicategory of classes under `r`. -/
def Carrier (r : ParRel G) (_h : Laws₁ r) : Type u := FreeMonoidalCategory G.gen₀

/-- The bicategory of classes of paragraphs under a congruence `r` with `Laws₁ r`: the objects
are the binary words in `G₀`, the 1-morphisms the binary sentences in `G₁`, composed by `∘`, with
identities `I_a`, and the 2-morphisms the classes of paragraphs in `G₂` under `r`, composed
vertically by concatenation, with identities the classes of `id_f`; whiskerings are `η ∗ id_f`
and `id_h ∗ η`, and the associator and the unitors are the classes of `aᶜ`, `rᶜ`, `ℓᶜ`. -/
instance Carrier.bicategory (r : ParRel G) (h : Laws₁ r) : Bicategory.{u, u} (Carrier r h) :=
  ofLaws (B := Cells r h.fst) h.snd.1

instance (r : ParRel G) (h : Laws₁ r) (a b : FreeMonoidalCategory G.gen₀) :
    Category.{u} (@Quiver.Hom (Carrier r h) _ a b) :=
  Bicategory.homCategory (B := Carrier r h) a b

/-- The invertible 2-morphism of the bicategory of classes given by a symbol of Table 2.5. -/
def symIso (h : Laws₁ r) {a b : Carrier r h} {f g : a ⟶ b}
    (x : BinaryWord₂.Symbol G.gen₁ f g) : f ≅ g :=
  ⟨Hom₂.sym r x, Hom₂.symInv r x, (h.snd.2.1 x).1, (h.snd.2.1 x).2⟩

section Tensor

variable (h₁ : Laws₁ r)

/-- The tensor `⊗` on binary words, binary sentences and classes of paragraphs. -/
def tensorStruct : PrelaxFunctorStruct (Carrier r h₁ × Carrier r h₁) (Carrier r h₁) where
  obj X := FreeMonoidalCategory.tensor X.1 X.2
  map f := f.1.tensor f.2
  map₂ η := Hom₂.tensor h₁.fst η.1 η.2

/-- The comparison `I_a ⊗ I_a' ≅ I_{a ⊗ a'}`, the inverse of the class of `φ⊗_{a,a'}`. -/
def tensorMapId (X : Carrier r h₁ × Carrier r h₁) :
    (tensorStruct h₁).map (𝟙 X) ≅ 𝟙 ((tensorStruct h₁).obj X) :=
  Iso.symm (symIso h₁ (.tensorUnit X.1 X.2))

/-- The comparison `(g ∘ f) ⊗ (g' ∘ f') ≅ (g ⊗ g') ∘ (f ⊗ f')`, the inverse of the class of
`φ⊗_{(g,g'),(f,f')}`. -/
def tensorMapComp ⦃X Y Z : Carrier r h₁ × Carrier r h₁⦄ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorStruct h₁).map (f ≫ g) ≅ (tensorStruct h₁).map f ≫ (tensorStruct h₁).map g :=
  Iso.symm (symIso h₁ (.tensorator g.1 g.2 f.1 f.2))

/-- The second layer of laws: `⊗` on binary words, binary sentences and classes of paragraphs is
a homomorphism from the product of the bicategory of classes with itself to it, with the inverses
of the classes of `φ⊗_{a,a'}` and `φ⊗_{(f,g),(f',g')}` as its comparison cells; this includes the
naturality of both families. -/
def Laws₂ : Prop :=
  PseudofunctorLaws (tensorStruct h₁) (tensorMapId h₁) (tensorMapComp h₁)

variable {h₁}

/-- The tensor homomorphism `⊗` of the bicategory of classes: the formal `⊗` on binary words,
on binary sentences and on classes of paragraphs, with the inverses of the classes of the symbols
`φ⊗` as comparison cells. -/
def tensor (h₂ : Laws₂ h₁) : Carrier r h₁ × Carrier r h₁ ⥤ᵖ Carrier r h₁ where
  toPrelaxFunctorStruct := tensorStruct h₁
  map₂_id := @h₂.1
  map₂_comp := @h₂.2.1
  mapId := tensorMapId h₁
  mapComp := @tensorMapComp _ _ h₁
  map₂_whisker_left := @h₂.2.2.1
  map₂_whisker_right := @h₂.2.2.2.1
  map₂_associator := @h₂.2.2.2.2.1
  map₂_left_unitor := @h₂.2.2.2.2.2.1
  map₂_right_unitor := @h₂.2.2.2.2.2.2

end Tensor

section Equivalences

variable {h₁ : Laws₁ r} {D : Type*} [Bicategory D] {F K : D ⥤ᵖ Carrier r h₁}

/-- The laws making a family `x` of symbols of Table 2.4, with the formal inverses `x*`, the
units `η_x`, the counits `ε_x` and naturality cells `nat`, an adjoint equivalence `F ≌ K`; the
naturality cells of the inverses are the mates. -/
def SymbolEquivLaws (x : ∀ X : D, BinaryWord₁.Symbol G.gen₀ (F.obj X) (K.obj X))
    (nat : ∀ ⦃X Y : D⦄ (f : X ⟶ Y),
      F.map f ≫ (BinarySentence.word (.sym (x Y)) : F.obj Y ⟶ K.obj Y) ≅
        (BinarySentence.word (.sym (x X)) : F.obj X ⟶ K.obj X) ≫ K.map f) : Prop :=
  AdjointEquivalenceLaws (F := F) (G := K) (fun X => BinarySentence.word (.sym (x X))) nat
    (fun X => BinarySentence.word (.symInv (x X)))
    (mateNat nat (fun X => symIso h₁ (.unit (x X))) fun X => symIso h₁ (.counit (x X)))
    (fun X => symIso h₁ (.unit (x X))) fun X => symIso h₁ (.counit (x X))

/-- The adjoint equivalence `F ≌ K` of homomorphisms into the bicategory of classes given by a
family `x` of symbols of Table 2.4: its components are the words `x`, those of its inverse the
formal inverses `x*`, its unit and counit have the classes of `η_x` and `ε_x` as components, its
naturality cells are the given ones and those of its inverse are their mates. -/
def symbolEquiv (x : ∀ X : D, BinaryWord₁.Symbol G.gen₀ (F.obj X) (K.obj X))
    (nat : ∀ ⦃X Y : D⦄ (f : X ⟶ Y),
      F.map f ≫ (BinarySentence.word (.sym (x Y)) : F.obj Y ⟶ K.obj Y) ≅
        (BinarySentence.word (.sym (x X)) : F.obj X ⟶ K.obj X) ≫ K.map f)
    (h : SymbolEquivLaws x nat) : F ≌ K :=
  Equivalence.ofLaws h

end Equivalences

section Structure

variable {h₁ : Laws₁ r} {h₂ : Laws₂ h₁}

/-- The third layer of laws: the classes of the symbols `α`, `ℓ`, `r`, `β` of Table 2.4, with
their formal inverses, units `η`, counits `ε` and the cells `α_{f,g,h}`, `ℓ_f`, `r_f`, `β_{f,g}`,
are adjoint equivalences in the bicategories of homomorphisms; and the formal inverse `I_a*` of
each identity symbol, with `η` and `ε`, is an adjoint inverse of `I_a`. -/
def Laws₃ (h₂ : Laws₂ h₁) : Prop :=
  SymbolEquivLaws (F := tensorLeftAssoc (tensor h₂)) (K := tensorRightAssoc (tensor h₂))
    (fun X => BinaryWord₁.Symbol.assoc X.1.1 X.1.2 X.2)
    (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.assocNat f.1.1 f.1.2 f.2))) ∧
  SymbolEquivLaws
    (F := (Prod.sectR (B := Carrier r h₁) .unit (Carrier r h₁)).toPseudofunctor.comp (tensor h₂))
    (K := Pseudofunctor.id (Carrier r h₁)) (fun a => BinaryWord₁.Symbol.leftUnitor a)
    (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.leftUnitNat f))) ∧
  SymbolEquivLaws (F := Pseudofunctor.id (Carrier r h₁))
    (K := (Prod.sectL (Carrier r h₁) (C := Carrier r h₁) .unit).toPseudofunctor.comp (tensor h₂))
    (fun a => BinaryWord₁.Symbol.rightUnitor a)
    (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.rightUnitNat f))) ∧
  SymbolEquivLaws (F := tensor h₂)
    (K := (Prod.swap (Carrier r h₁) (Carrier r h₁)).toPseudofunctor.comp (tensor h₂))
    (fun X => BinaryWord₁.Symbol.braid X.1 X.2)
    (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.braidNat f.1 f.2))) ∧
  ∀ a : Carrier r h₁, leftZigzagIso (symIso h₁ (.unit (.id a))) (symIso h₁ (.counit (.id a))) =
    λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm

/-- The tensor homomorphism with the associator `α`. -/
def tensorAssociator (h₃ : Laws₃ h₂) : TensorAssociator (Carrier r h₁) :=
  ⟨tensor h₂, symbolEquiv _ _ h₃.1⟩

/-- The unit `1` with the unitors `ℓ` and `r*`. -/
def tensorUnit (h₃ : Laws₃ h₂) : TensorUnit (tensorAssociator h₃) :=
  ⟨.unit, symbolEquiv _ _ h₃.2.1, (symbolEquiv _ _ h₃.2.2.1).reverse⟩

/-- The braiding `β`. -/
def braiding (h₃ : Laws₃ h₂) : Braiding (tensorAssociator h₃) :=
  symbolEquiv _ _ h₃.2.2.2.1

/-! The objects and 1-morphisms of this structure are the formal ones, whatever the relation `r`.
Rewriting with these equations makes statements for two relations agree. -/

section Formal

variable (h₃ : Laws₃ h₂)

theorem tensorAssociator_tensor_obj (X : Carrier r h₁ × Carrier r h₁) :
    (tensorAssociator h₃).tensor.obj X = FreeMonoidalCategory.tensor X.1 X.2 := rfl

theorem tensorAssociator_tensor_map {X Y : Carrier r h₁ × Carrier r h₁} (f : X ⟶ Y) :
    (tensorAssociator h₃).tensor.map f = BinarySentence.tensor f.1 f.2 := rfl

theorem tensorAssociator_assocApp (a b c : Carrier r h₁) :
    (tensorAssociator h₃).assocApp a b c = BinarySentence.word (.sym (.assoc a b c)) := rfl

theorem tensorAssociator_assocInvApp (a b c : Carrier r h₁) :
    (tensorAssociator h₃).assocInvApp a b c = BinarySentence.word (.symInv (.assoc a b c)) := rfl

theorem tensorUnit_unit : (tensorUnit h₃).unit = FreeMonoidalCategory.unit := rfl

theorem tensorUnit_lApp (a : Carrier r h₁) :
    (tensorUnit h₃).lApp a = BinarySentence.word (.sym (.leftUnitor a)) := rfl

theorem tensorUnit_rApp (a : Carrier r h₁) :
    (tensorUnit h₃).rApp a = BinarySentence.word (.symInv (.rightUnitor a)) := rfl

theorem braiding_bApp (a b : Carrier r h₁) :
    (braiding h₃).bApp a b = BinarySentence.word (.sym (.braid a b)) := rfl

theorem braiding_bInvApp (a b : Carrier r h₁) :
    (braiding h₃).bInvApp a b = BinarySentence.word (.symInv (.braid a b)) := rfl

end Formal

variable {h₃ : Laws₃ h₂}

/-- The component `μ_{a,b}`: the mate of the class of the symbol `μ` along `r ⊗ I`. -/
def middleApp (h₃ : Laws₃ h₂) (a b : Carrier r h₁) :
    (tensorAssociator h₃).assocApp a (tensorUnit h₃).unit b ≫
        (tensorAssociator h₃).tensorHom (𝟙 a) ((tensorUnit h₃).lApp b) ≅
      (tensorAssociator h₃).tensorHom ((tensorUnit h₃).rApp a) (𝟙 b) :=
  isoOfLeftInverse (symIso h₁ (.middleUnitor a b))
    ((tensorAssociator h₃).whiskerTensorRight (Iso.symm (symIso h₁ (.counit (.rightUnitor a)))) b)

/-- The component `ρ_{a,b}`: the mate of the class of the symbol `ρ` along `r`. -/
def rightApp (h₃ : Laws₃ h₂) (a b : Carrier r h₁) :
    (tensorAssociator h₃).assocApp a b (tensorUnit h₃).unit ≫
        (tensorAssociator h₃).tensorHom (𝟙 a) ((tensorUnit h₃).rApp b) ≅
      (tensorUnit h₃).rApp ((tensorAssociator h₃).tensorObj a b) :=
  isoOfLeftInverse
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (Iso.symm (symIso h₁ (.rightUnitor₂ a b))) _ ≪≫
      ((tensorAssociator h₃).whiskerTensorLeft a (symIso h₁ (.unit (.rightUnitor b)))).symm)
    (Iso.symm (symIso h₁ (.counit (.rightUnitor (FreeMonoidalCategory.tensor a b)))))

/-- The component `σ_{a,b} : β_{a,b} ≅ β*_{b,a}`: the mate of the class of the symbol `σ`. -/
def syllepsisApp (h₃ : Laws₃ h₂) (a b : Carrier r h₁) :
    (braiding h₃).bApp a b ≅ (braiding h₃).bInvApp b a :=
  isoOfRightInverse (Iso.symm (symIso h₁ (.syllepsis a b))) (symIso h₁ (.unit (.braid b a)))

/-- The fourth layer of laws: the classes of the symbols `π`, `λ`, `μ`, `ρ`, `R`, `S`, `σ` of
Table 2.5 are the components of modifications (for `μ`, `ρ`, `σ`: their mates are). -/
def Laws₄ (h₃ : Laws₃ h₂) : Prop :=
  (∃ π : Pentagonator (tensorAssociator h₃),
    π.app = fun a b c d => symIso h₁ (.pentagonator a b c d)) ∧
  (∃ ν : TwoUnitors (tensorUnit h₃),
    ν.leftApp = (fun a b => Iso.symm (symIso h₁ (.leftUnitor₂ a b))) ∧
    ν.middleApp = middleApp h₃ ∧ ν.rightApp = rightApp h₃) ∧
  (∃ H : Hexagonators (braiding h₃), H.hexR = (fun a b c => symIso h₁ (.hexR a b c)) ∧
    H.hexS = fun a b c => symIso h₁ (.hexS a b c)) ∧
  ∃ σ : Syllepsis (braiding h₃), σ.app = syllepsisApp h₃

/-- The pentagonator `π`. -/
def pentagonator (h₄ : Laws₄ h₃) : Pentagonator (tensorAssociator h₃) where
  app a b c d := symIso h₁ (.pentagonator a b c d)
  naturality := by obtain ⟨⟨_, n⟩, e⟩ := h₄.1; dsimp only at e; subst e; exact @n

/-- The 2-unitors `λ`, `μ`, `ρ`. -/
def twoUnitors (h₄ : Laws₄ h₃) : TwoUnitors (tensorUnit h₃) :=
  TwoUnitors.ofInverse
    (leftApp := fun a b => Iso.symm (symIso h₁ (.leftUnitor₂ a b)))
    (left_naturality := by
      obtain ⟨ν, e, -⟩ := h₄.2.1
      intro A B A' B' f g
      have n := ν.left_naturality f g
      rw [e] at n
      exact n)
    (middleApp := middleApp h₃)
    (middle_naturality := by
      obtain ⟨ν, -, e, -⟩ := h₄.2.1
      intro A B A' B' f g
      have n := ν.middle_naturality f g
      rw [e] at n
      exact n)
    (rightApp := rightApp h₃)
    (right_naturality := by
      obtain ⟨ν, -, -, e⟩ := h₄.2.1
      intro A B A' B' f g
      have n := ν.right_naturality f g
      rw [e] at n
      exact n)

/-- The hexagonators `R`, `S`. -/
def hexagonators (h₄ : Laws₄ h₃) : Hexagonators (braiding h₃) where
  hexR a b c := symIso h₁ (.hexR a b c)
  hexR_naturality := by
    obtain ⟨⟨_, n, _, _⟩, e, -⟩ := h₄.2.2.1; dsimp only at e; subst e; exact @n
  hexS a b c := symIso h₁ (.hexS a b c)
  hexS_naturality := by
    obtain ⟨⟨_, _, _, n⟩, -, e⟩ := h₄.2.2.1; dsimp only at e; subst e; exact @n

/-- The syllepsis `σ`. -/
def syllepsis (h₄ : Laws₄ h₃) : Syllepsis (braiding h₃) where
  app := syllepsisApp h₃
  naturality := by obtain ⟨⟨_, n⟩, e⟩ := h₄.2.2.2; dsimp only at e; subst e; exact @n

/-- The fifth layer of laws: the axioms of a symmetric monoidal bicategory. -/
def Laws₅ (h₄ : Laws₄ h₃) : Prop :=
  (pentagonator h₄).Associahedron ∧ (twoUnitors h₄).UnitPrism₂ (pentagonator h₄) ∧
  (twoUnitors h₄).UnitPrism₃ (pentagonator h₄) ∧
  (hexagonators h₄).ShuffleOneThree (pentagonator h₄) ∧
  (hexagonators h₄).ShuffleThreeOne (pentagonator h₄) ∧
  (hexagonators h₄).ShuffleTwoTwo (pentagonator h₄) ∧ (hexagonators h₄).BreenPolytope ∧
  (syllepsis h₄).CompatR (hexagonators h₄) ∧ (syllepsis h₄).CompatS (hexagonators h₄) ∧
  (syllepsis h₄).Symmetric

end Structure

/-- A relation on the paragraphs of `G` is *admissible* if it is a congruence for `∘`, `∗` and
`⊗` and the classes of paragraphs, with the formal operations and the classes of the symbols of
Table 2.5 as structure cells, form a symmetric monoidal bicategory. -/
def IsAdmissible (r : ParRel G) : Prop :=
  ∃ (h₁ : Laws₁ r) (h₂ : Laws₂ h₁) (h₃ : Laws₃ h₂) (h₄ : Laws₄ h₃), Laws₅ h₄

/-- The symmetric monoidal bicategory of classes of paragraphs under an admissible relation. -/
def quotient (r : ParRel G) (h : IsAdmissible r) : SymMonBicat.{u, u, u} where
  carrier := Carrier r h.fst
  monoidal :=
    { toTensorAssociator := tensorAssociator h.snd.snd.fst
      pentagonator := pentagonator h.snd.snd.snd.fst
      associahedron := h.snd.snd.snd.snd.1
      tensorUnit := tensorUnit h.snd.snd.fst
      twoUnitors := twoUnitors h.snd.snd.snd.fst
      unitPrism₂ := h.snd.snd.snd.snd.2.1
      unitPrism₃ := h.snd.snd.snd.snd.2.2.1 }
  sylleptic :=
    { unitLaws := ⟨rfl, h.snd.snd.snd.snd.2.1, h.snd.snd.snd.snd.2.2.1⟩
      braiding := braiding h.snd.snd.fst
      hexagonators := hexagonators h.snd.snd.snd.fst
      shuffleOneThree := h.snd.snd.snd.snd.2.2.2.1
      shuffleThreeOne := h.snd.snd.snd.snd.2.2.2.2.1
      shuffleTwoTwo := h.snd.snd.snd.snd.2.2.2.2.2.1
      breenPolytope := h.snd.snd.snd.snd.2.2.2.2.2.2.1
      syllepsis := syllepsis h.snd.snd.snd.fst
      compatR := h.snd.snd.snd.snd.2.2.2.2.2.2.2.1
      compatS := h.snd.snd.snd.snd.2.2.2.2.2.2.2.2.1 }
  isSymmetric := h.snd.snd.snd.snd.2.2.2.2.2.2.2.2.2

end SymmetricMonoidalComputad

end CategoryTheory.Bicategory
