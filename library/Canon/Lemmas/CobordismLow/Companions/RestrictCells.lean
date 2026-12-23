import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat

/-!
# Fewer 1-morphisms and coarser 2-morphisms

In a symmetric monoidal bicategory, a class of 1-morphisms that is closed under composition and
tensor product and contains the structural 1-morphisms, and a relation on 2-morphisms that is kept
by composition, whiskering and tensor product, give a symmetric monoidal bicategory on the same
objects: its 1-morphisms are those in the class and its 2-morphisms are the classes of 2-morphisms
under the relation. Its laws are the images of the laws of the original one.

## Main definitions

* `CategoryTheory.Bicategory.SymMonBicat.CellRestriction M`: the class and the relation.
* `CategoryTheory.Bicategory.SymMonBicat.CellRestriction.symMonBicat`: the bicategory they give.
* `CategoryTheory.Bicategory.SymMonBicat.CellRestriction.generated`: all 1-morphisms, with the
  congruence on 2-morphisms that a relation generates.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory.SymMonBicat

variable (M : SymMonBicat.{w, v, u})

/-- A pair of 2-morphisms, as a 2-morphism of the product. -/
abbrev cellPair {B C : Type*} [Bicategory B] [Bicategory C] {a a' : B} {b b' : C}
    {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g') :
    (show (a, b) ⟶ (a', b') from f ×ₘ g) ⟶ f' ×ₘ g' :=
  (η, θ)

/-- Two 1-morphisms, as a 1-morphism of the square of `M`. -/
abbrev homPair {a b a' b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') : (a, b) ⟶ (a', b') :=
  f ×ₘ g

/-- Three 1-morphisms, as a 1-morphism of the cube of `M`. -/
abbrev homTriple {a b c a' b' c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ((a, b), c) ⟶ ((a', b'), c') :=
  (f ×ₘ g) ×ₘ h

/-- The tensor product of two 2-morphisms. -/
abbrev tensorCell {a b a' b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') : M.monoidal.tensorHom f g ⟶ M.monoidal.tensorHom f' g' :=
  M.monoidal.tensor.map₂ (cellPair η θ)

/-- A class of 1-morphisms and a relation on 2-morphisms along which the structure of `M`
restricts. -/
structure CellRestriction where
  /-- The 1-morphisms that stay. -/
  mem {a b : M.carrier} : (a ⟶ b) → Prop
  /-- The 2-morphisms that are identified. -/
  rel {a b : M.carrier} {f g : a ⟶ b} : (f ⟶ g) → (f ⟶ g) → Prop
  mem_id (a : M.carrier) : mem (𝟙 a)
  mem_comp {a b c : M.carrier} {f : a ⟶ b} {g : b ⟶ c} : mem f → mem g → mem (f ≫ g)
  mem_tensor {a b a' b' : M.carrier} {f : a ⟶ a'} {g : b ⟶ b'} :
    mem f → mem g → mem (M.monoidal.tensorHom f g)
  mem_associator (X : (M.carrier × M.carrier) × M.carrier) :
    mem (M.monoidal.associator.hom.app X) ∧ mem (M.monoidal.associator.inv.app X)
  mem_leftUnitor (X : M.carrier) :
    mem (M.monoidal.tensorUnit.leftUnitor.hom.app X) ∧
      mem (M.monoidal.tensorUnit.leftUnitor.inv.app X)
  mem_rightUnitor (X : M.carrier) :
    mem (M.monoidal.tensorUnit.rightUnitor.hom.app X) ∧
      mem (M.monoidal.tensorUnit.rightUnitor.inv.app X)
  mem_braiding (X : M.carrier × M.carrier) :
    mem (M.sylleptic.braiding.hom.app X) ∧ mem (M.sylleptic.braiding.inv.app X)
  rel_comp_left {a b : M.carrier} {f g h : a ⟶ b} (η : f ⟶ g) {θ θ' : g ⟶ h} :
    rel θ θ' → rel (η ≫ θ) (η ≫ θ')
  rel_comp_right {a b : M.carrier} {f g h : a ⟶ b} {η η' : f ⟶ g} (θ : g ⟶ h) :
    rel η η' → rel (η ≫ θ) (η' ≫ θ)
  rel_whiskerLeft {a b c : M.carrier} (f : a ⟶ b) {g h : b ⟶ c} {η η' : g ⟶ h} :
    rel η η' → rel (f ◁ η) (f ◁ η')
  rel_whiskerRight {a b c : M.carrier} {f g : a ⟶ b} {η η' : f ⟶ g} (h : b ⟶ c) :
    rel η η' → rel (η ▷ h) (η' ▷ h)
  rel_tensor_left {a b a' b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    {θ θ' : g ⟶ g'} : rel θ θ' → rel (M.tensorCell η θ) (M.tensorCell η θ')
  rel_tensor_right {a b a' b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η η' : f ⟶ f'}
    (θ : g ⟶ g') : rel η η' → rel (M.tensorCell η θ) (M.tensorCell η' θ)

/-- The least relation on 2-morphisms that contains `r` and is kept by composition, whiskering and
tensor product. -/
inductive CellClosure (r : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop) :
    ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop
  | of {a b : M.carrier} {f g : a ⟶ b} {η θ : f ⟶ g} : r η θ → CellClosure r η θ
  | compLeft {a b : M.carrier} {f g h : a ⟶ b} (η : f ⟶ g) {θ θ' : g ⟶ h} :
      CellClosure r θ θ' → CellClosure r (η ≫ θ) (η ≫ θ')
  | compRight {a b : M.carrier} {f g h : a ⟶ b} {η η' : f ⟶ g} (θ : g ⟶ h) :
      CellClosure r η η' → CellClosure r (η ≫ θ) (η' ≫ θ)
  | whiskLeft {a b c : M.carrier} (f : a ⟶ b) {g h : b ⟶ c} {η η' : g ⟶ h} :
      CellClosure r η η' → CellClosure r (f ◁ η) (f ◁ η')
  | whiskRight {a b c : M.carrier} {f g : a ⟶ b} {η η' : f ⟶ g} (h : b ⟶ c) :
      CellClosure r η η' → CellClosure r (η ▷ h) (η' ▷ h)
  | tensorLeft {a b a' b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
      {θ θ' : g ⟶ g'} : CellClosure r θ θ' →
        CellClosure r (M.tensorCell η θ) (M.tensorCell η θ')
  | tensorRight {a b a' b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η η' : f ⟶ f'}
      (θ : g ⟶ g') : CellClosure r η η' → CellClosure r (M.tensorCell η θ) (M.tensorCell η' θ)

namespace CellRestriction

variable {M} (R : M.CellRestriction)

/-- The objects of `M`, to carry the restricted bicategory. -/
@[nolint unusedArguments]
def Obj (_R : M.CellRestriction) : Type u := M.carrier

/-- The 1-morphisms that stay. -/
abbrev Hom (a b : M.carrier) : Type v := {f : a ⟶ b // R.mem f}

@[instance_reducible] def homCat (a b : M.carrier) : Category.{w} (R.Hom a b) where
  Hom f g := Quot (R.rel (f := f.1) (g := g.1))
  id f := Quot.mk _ (𝟙 f.1)
  comp η θ := Quot.map₂ (· ≫ ·) (fun x _ _ h ↦ R.rel_comp_left x h)
    (fun _ _ y h ↦ R.rel_comp_right y h) η θ
  id_comp := by rintro _ _ ⟨η⟩; exact congrArg (Quot.mk _) (Category.id_comp η)
  comp_id := by rintro _ _ ⟨η⟩; exact congrArg (Quot.mk _) (Category.comp_id η)
  assoc := by
    rintro _ _ _ _ ⟨η⟩ ⟨θ⟩ ⟨ι⟩
    exact congrArg (Quot.mk _) (Category.assoc η θ ι)

attribute [local instance] homCat

/-- The class of an invertible 2-morphism of `M`. -/
@[simps]
def isoMk {a b : M.carrier} {f g : R.Hom a b} (e : f.1 ≅ g.1) : f ≅ g where
  hom := Quot.mk _ e.hom
  inv := Quot.mk _ e.inv
  hom_inv_id := congrArg (Quot.mk _) e.hom_inv_id
  inv_hom_id := congrArg (Quot.mk _) e.inv_hom_id

instance : Bicategory.{w, v} R.Obj where
  Hom a b := R.Hom a b
  id a := ⟨𝟙 (show M.carrier from a), R.mem_id _⟩
  comp f g := ⟨f.1 ≫ g.1, R.mem_comp f.2 g.2⟩
  homCategory a b := R.homCat a b
  whiskerLeft f _ _ η := Quot.map (f.1 ◁ ·) (fun _ _ h ↦ R.rel_whiskerLeft f.1 h) η
  whiskerRight η h := Quot.map (· ▷ h.1) (fun _ _ e ↦ R.rel_whiskerRight h.1 e) η
  associator f g h := R.isoMk (α_ f.1 g.1 h.1)
  leftUnitor f := R.isoMk (λ_ f.1)
  rightUnitor f := R.isoMk (ρ_ f.1)
  whiskerLeft_id f g := congrArg (Quot.mk _) (whiskerLeft_id f.1 g.1)
  whiskerLeft_comp f := by
    rintro _ _ _ ⟨η⟩ ⟨θ⟩; exact congrArg (Quot.mk _) (whiskerLeft_comp f.1 η θ)
  id_whiskerLeft := by rintro _ _ _ _ ⟨η⟩; exact congrArg (Quot.mk _) (id_whiskerLeft η)
  comp_whiskerLeft f g := by
    rintro _ _ ⟨η⟩; exact congrArg (Quot.mk _) (comp_whiskerLeft f.1 g.1 η)
  id_whiskerRight f g := congrArg (Quot.mk _) (id_whiskerRight f.1 g.1)
  comp_whiskerRight := by
    rintro _ _ _ _ _ _ ⟨η⟩ ⟨θ⟩ i; exact congrArg (Quot.mk _) (comp_whiskerRight η θ i.1)
  whiskerRight_id := by rintro _ _ _ _ ⟨η⟩; exact congrArg (Quot.mk _) (whiskerRight_id η)
  whiskerRight_comp := by
    rintro _ _ _ _ _ _ ⟨η⟩ g h; exact congrArg (Quot.mk _) (whiskerRight_comp η g.1 h.1)
  whisker_assoc f := by
    rintro _ _ ⟨η⟩ h; exact congrArg (Quot.mk _) (whisker_assoc f.1 η h.1)
  whisker_exchange := by
    rintro _ _ _ _ _ _ _ ⟨η⟩ ⟨θ⟩; exact congrArg (Quot.mk _) (whisker_exchange η θ)
  pentagon f g h i := congrArg (Quot.mk _) (Bicategory.pentagon f.1 g.1 h.1 i.1)
  triangle f g := congrArg (Quot.mk _) (Bicategory.triangle f.1 g.1)

/-- The restricted tensor product. -/
def tensor : R.Obj × R.Obj ⥤ᵖ R.Obj where
  obj X := M.monoidal.tensor.obj X
  map f := ⟨M.monoidal.tensor.map (M.homPair f.1.1 f.2.1), R.mem_tensor f.1.2 f.2.2⟩
  map₂ η := Quot.map₂ (fun x y ↦ M.tensorCell x y)
    (fun x _ _ h ↦ R.rel_tensor_left x h) (fun _ _ y h ↦ R.rel_tensor_right y h) η.1 η.2
  map₂_id f := congrArg (Quot.mk _) (M.monoidal.tensor.map₂_id (M.homPair f.1.1 f.2.1))
  map₂_comp := by
    rintro _ _ _ _ _ ⟨⟨η⟩, ⟨η'⟩⟩ ⟨⟨θ⟩, ⟨θ'⟩⟩
    exact congrArg (Quot.mk _) (M.monoidal.tensor.map₂_comp (cellPair η η') (cellPair θ θ'))
  mapId X := R.isoMk (M.monoidal.tensor.mapId X)
  mapComp f g := R.isoMk (M.monoidal.tensor.mapComp (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1))
  map₂_whisker_left := by
    rintro _ _ _ f g h ⟨⟨η⟩, ⟨η'⟩⟩
    exact congrArg (Quot.mk _)
      (M.monoidal.tensor.map₂_whisker_left (M.homPair f.1.1 f.2.1) (cellPair η η'))
  map₂_whisker_right := by
    rintro _ _ _ f g ⟨⟨η⟩, ⟨η'⟩⟩ h
    exact congrArg (Quot.mk _)
      (M.monoidal.tensor.map₂_whisker_right (cellPair η η') (M.homPair h.1.1 h.2.1))
  map₂_associator f g h := congrArg (Quot.mk _)
    (M.monoidal.tensor.map₂_associator (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1) (M.homPair h.1.1 h.2.1))
  map₂_left_unitor f :=
    congrArg (Quot.mk _) (M.monoidal.tensor.map₂_left_unitor (M.homPair f.1.1 f.2.1))
  map₂_right_unitor f :=
    congrArg (Quot.mk _) (M.monoidal.tensor.map₂_right_unitor (M.homPair f.1.1 f.2.1))

/-- The restricted associator. -/
def associatorEquiv :
    Bicategory.Equivalence (tensorLeftAssoc R.tensor) (tensorRightAssoc R.tensor) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.associator.hom.app X, (R.mem_associator X).1⟩
      naturality := fun f ↦ R.isoMk
        (M.monoidal.associator.hom.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
      naturality_naturality := by
        rintro _ _ _ _ ⟨⟨⟨η⟩, ⟨θ⟩⟩, ⟨ι⟩⟩
        exact congrArg (Quot.mk _)
          (M.monoidal.associator.hom.naturality_naturality (cellPair (cellPair η θ) ι))
      naturality_id := fun X ↦
        congrArg (Quot.mk _) (M.monoidal.associator.hom.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.monoidal.associator.hom.naturality_comp (M.homTriple f.1.1.1 f.1.2.1 f.2.1)
          (M.homTriple g.1.1.1 g.1.2.1 g.2.1)) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.associator.inv.app X, (R.mem_associator X).2⟩
      naturality := fun f ↦ R.isoMk
        (M.monoidal.associator.inv.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
      naturality_naturality := by
        rintro _ _ _ _ ⟨⟨⟨η⟩, ⟨θ⟩⟩, ⟨ι⟩⟩
        exact congrArg (Quot.mk _)
          (M.monoidal.associator.inv.naturality_naturality (cellPair (cellPair η θ) ι))
      naturality_id := fun X ↦
        congrArg (Quot.mk _) (M.monoidal.associator.inv.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.monoidal.associator.inv.naturality_comp (M.homTriple f.1.1.1 f.1.2.1 f.2.1)
          (M.homTriple g.1.1.1 g.1.2.1 g.2.1)) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (M.monoidal.toTensorAssociator.assocUnitIso X.1.1 X.1.2 X.2))
    fun f ↦ congrArg (Quot.mk _)
      (M.monoidal.associator.unit.hom.as.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (M.monoidal.toTensorAssociator.assocCounitIso X.1.1 X.1.2 X.2))
    fun f ↦ congrArg (Quot.mk _)
      (M.monoidal.associator.counit.hom.as.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    congrArg (Quot.mk _) (M.monoidal.toTensorAssociator.assocAdjunction X.1.1 X.1.2 X.2).left_triangle)

/-- The restricted tensor product with its associator. -/
abbrev tensorAssociator : TensorAssociator R.Obj := ⟨R.tensor, R.associatorEquiv⟩

/-- The restricted left unitor. -/
def leftUnitorEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectR (show R.Obj from M.monoidal.tensorUnit.unit) R.Obj).toPseudofunctor.comp
      R.tensor) (Pseudofunctor.id R.Obj) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.leftUnitor.hom.app X, (R.mem_leftUnitor X).1⟩
      naturality := fun f ↦ R.isoMk (M.monoidal.tensorUnit.leftUnitor.hom.naturality f.1)
      naturality_naturality := by
        rintro _ _ _ _ ⟨η⟩
        exact congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality η)
      naturality_id := fun X ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.hom.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.monoidal.tensorUnit.leftUnitor.hom.naturality_comp f.1 g.1) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.leftUnitor.inv.app X, (R.mem_leftUnitor X).2⟩
      naturality := fun f ↦ R.isoMk (M.monoidal.tensorUnit.leftUnitor.inv.naturality f.1)
      naturality_naturality := by
        rintro _ _ _ _ ⟨η⟩
        exact congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.inv.naturality_naturality η)
      naturality_id := fun X ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.inv.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.monoidal.tensorUnit.leftUnitor.inv.naturality_comp f.1 g.1) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (Bicategory.Equivalence.unitAppIso M.monoidal.tensorUnit.leftUnitor X))
    fun f ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.unit.hom.as.naturality f.1)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (Bicategory.Equivalence.counitAppIso M.monoidal.tensorUnit.leftUnitor X))
    fun f ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.counit.hom.as.naturality f.1)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    congrArg (Quot.mk _) (M.monoidal.tensorUnit.leftUnitor.appAdjunction X).left_triangle)

/-- The restricted right unitor. -/
def rightUnitorEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectL R.Obj (show R.Obj from M.monoidal.tensorUnit.unit)).toPseudofunctor.comp
      R.tensor) (Pseudofunctor.id R.Obj) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.rightUnitor.hom.app X, (R.mem_rightUnitor X).1⟩
      naturality := fun f ↦ R.isoMk (M.monoidal.tensorUnit.rightUnitor.hom.naturality f.1)
      naturality_naturality := by
        rintro _ _ _ _ ⟨η⟩
        exact congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality η)
      naturality_id := fun X ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.hom.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.monoidal.tensorUnit.rightUnitor.hom.naturality_comp f.1 g.1) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.rightUnitor.inv.app X, (R.mem_rightUnitor X).2⟩
      naturality := fun f ↦ R.isoMk (M.monoidal.tensorUnit.rightUnitor.inv.naturality f.1)
      naturality_naturality := by
        rintro _ _ _ _ ⟨η⟩
        exact congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality η)
      naturality_id := fun X ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.inv.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.monoidal.tensorUnit.rightUnitor.inv.naturality_comp f.1 g.1) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (Bicategory.Equivalence.unitAppIso M.monoidal.tensorUnit.rightUnitor X))
    fun f ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.unit.hom.as.naturality f.1)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (Bicategory.Equivalence.counitAppIso M.monoidal.tensorUnit.rightUnitor X))
    fun f ↦ congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.counit.hom.as.naturality f.1)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    congrArg (Quot.mk _) (M.monoidal.tensorUnit.rightUnitor.appAdjunction X).left_triangle)

/-- The restricted unit with its unitors. -/
abbrev tensorUnit : TensorUnit R.tensorAssociator :=
  ⟨M.monoidal.tensorUnit.unit, R.leftUnitorEquiv, R.rightUnitorEquiv⟩

/-- The restricted braiding. -/
def braidingEquiv :
    Bicategory.Equivalence R.tensor ((Bicategory.Prod.swap R.Obj R.Obj).toPseudofunctor.comp
      R.tensor) where
  hom :=
    { app := fun X ↦ ⟨M.sylleptic.braiding.hom.app X, (R.mem_braiding X).1⟩
      naturality := fun f ↦ R.isoMk (M.sylleptic.braiding.hom.naturality (M.homPair f.1.1 f.2.1))
      naturality_naturality := by
        rintro _ _ _ _ ⟨⟨η⟩, ⟨θ⟩⟩
        exact congrArg (Quot.mk _) (M.sylleptic.braiding.hom.naturality_naturality (cellPair η θ))
      naturality_id := fun X ↦ congrArg (Quot.mk _) (M.sylleptic.braiding.hom.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.sylleptic.braiding.hom.naturality_comp (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1)) }
  inv :=
    { app := fun X ↦ ⟨M.sylleptic.braiding.inv.app X, (R.mem_braiding X).2⟩
      naturality := fun f ↦ R.isoMk (M.sylleptic.braiding.inv.naturality (M.homPair f.1.1 f.2.1))
      naturality_naturality := by
        rintro _ _ _ _ ⟨⟨η⟩, ⟨θ⟩⟩
        exact congrArg (Quot.mk _) (M.sylleptic.braiding.inv.naturality_naturality (cellPair η θ))
      naturality_id := fun X ↦ congrArg (Quot.mk _) (M.sylleptic.braiding.inv.naturality_id X)
      naturality_comp := fun f g ↦ congrArg (Quot.mk _)
        (M.sylleptic.braiding.inv.naturality_comp (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1)) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (Bicategory.Equivalence.unitAppIso M.sylleptic.braiding X))
    fun f ↦ congrArg (Quot.mk _) (M.sylleptic.braiding.unit.hom.as.naturality (M.homPair f.1.1 f.2.1))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ R.isoMk (Bicategory.Equivalence.counitAppIso M.sylleptic.braiding X))
    fun f ↦ congrArg (Quot.mk _) (M.sylleptic.braiding.counit.hom.as.naturality (M.homPair f.1.1 f.2.1))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    congrArg (Quot.mk _) (M.sylleptic.braiding.appAdjunction X).left_triangle)

/-- The restricted monoidal structure. -/
def monoidal : MonoidalBicategory R.Obj where
  toTensorAssociator := R.tensorAssociator
  pentagonator :=
    { app := fun A B C D ↦ R.isoMk (M.monoidal.pentagonator.app A B C D)
      naturality := fun f g h k ↦
        congrArg (Quot.mk _) (M.monoidal.pentagonator.naturality f.1 g.1 h.1 k.1) }
  associahedron A B C D E := congrArg (Quot.mk _) (M.monoidal.associahedron A B C D E)
  tensorUnit := R.tensorUnit
  twoUnitors :=
    { lambda := fun A B ↦ R.isoMk (M.monoidal.twoUnitors.lambda A B)
      lambda_naturality := fun f g ↦
        congrArg (Quot.mk _) (M.monoidal.twoUnitors.lambda_naturality f.1 g.1)
      mu := fun A B ↦ R.isoMk (M.monoidal.twoUnitors.mu A B)
      mu_naturality := fun f g ↦
        congrArg (Quot.mk _) (M.monoidal.twoUnitors.mu_naturality f.1 g.1)
      rho := fun A B ↦ R.isoMk (M.monoidal.twoUnitors.rho A B)
      rho_naturality := fun f g ↦
        congrArg (Quot.mk _) (M.monoidal.twoUnitors.rho_naturality f.1 g.1) }
  unitPrism₂ A C D := congrArg (Quot.mk _) (M.monoidal.unitPrism₂ A C D)
  unitPrism₃ A C D := congrArg (Quot.mk _) (M.monoidal.unitPrism₃ A C D)

-- The laws are compared with those of the original bicategory by unfolding them.
set_option maxHeartbeats 1600000 in
/-- The restricted braiding and syllepsis. -/
def sylleptic : SyllepticMonoidalBicategory R.monoidal.toTensorAssociator R.monoidal.pentagonator
    R.monoidal.associahedron R.monoidal.tensorUnit R.monoidal.twoUnitors where
  braiding := R.braidingEquiv
  hexagonators :=
    { hexR := fun A B C ↦ R.isoMk (M.sylleptic.hexagonators.hexR A B C)
      hexR_naturality := fun f g h ↦
        congrArg (Quot.mk _) (M.sylleptic.hexagonators.hexR_naturality f.1 g.1 h.1)
      hexS := fun A B C ↦ R.isoMk (M.sylleptic.hexagonators.hexS A B C)
      hexS_naturality := fun f g h ↦
        congrArg (Quot.mk _) (M.sylleptic.hexagonators.hexS_naturality f.1 g.1 h.1) }
  shuffleOneThree A B C D := congrArg (Quot.mk _) (M.sylleptic.shuffleOneThree A B C D)
  shuffleThreeOne A B C D := congrArg (Quot.mk _) (M.sylleptic.shuffleThreeOne A B C D)
  shuffleTwoTwo A B C D := congrArg (Quot.mk _) (M.sylleptic.shuffleTwoTwo A B C D)
  breenPolytope A B C := congrArg (Quot.mk _) (M.sylleptic.breenPolytope A B C)
  syllepsis :=
    { app := fun A B ↦ R.isoMk (M.sylleptic.syllepsis.app A B)
      naturality := fun f g ↦
        congrArg (Quot.mk _) (M.sylleptic.syllepsis.naturality f.1 g.1) }
  compatR A B C := congrArg (Quot.mk _) (M.sylleptic.compatR A B C)
  compatS A B C := congrArg (Quot.mk _) (M.sylleptic.compatS A B C)

/-- The symmetric monoidal bicategory with the 1-morphisms of the class and the 2-morphisms up to
the relation. -/
def symMonBicat : SymMonBicat.{w, v, u} where
  carrier := R.Obj
  monoidal := R.monoidal
  sylleptic := R.sylleptic
  isSymmetric A B := congrArg (Quot.mk _) (M.isSymmetric A B)

/-- All 1-morphisms, with the congruence on 2-morphisms generated by a relation. -/
def generated (M : SymMonBicat.{w, v, u})
    (r : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop) : M.CellRestriction where
  mem _ := True
  rel := M.CellClosure r
  mem_id _ := trivial
  mem_comp _ _ := trivial
  mem_tensor _ _ := trivial
  mem_associator _ := ⟨trivial, trivial⟩
  mem_leftUnitor _ := ⟨trivial, trivial⟩
  mem_rightUnitor _ := ⟨trivial, trivial⟩
  mem_braiding _ := ⟨trivial, trivial⟩
  rel_comp_left η := CellClosure.compLeft η
  rel_comp_right θ := CellClosure.compRight θ
  rel_whiskerLeft f := CellClosure.whiskLeft f
  rel_whiskerRight h := CellClosure.whiskRight h
  rel_tensor_left η := CellClosure.tensorLeft η
  rel_tensor_right θ := CellClosure.tensorRight θ

end CellRestriction

end CategoryTheory.Bicategory.SymMonBicat
