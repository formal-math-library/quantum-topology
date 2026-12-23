/-
Sub-bicategories of symmetric monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.CobordismLow.Companions.RestrictCells

/-!
# Sub-bicategories of symmetric monoidal bicategories

A class of objects and a class of 1-morphisms of a symmetric monoidal bicategory which contain the
structural ones and are closed under composition and tensor products give a symmetric monoidal
bicategory, with all 2-morphisms between the 1-morphisms in the class.  Its structure is that of the
original one, so a homomorphism into it is one into the original bicategory.

## Main definitions

* `CategoryTheory.Bicategory.SymMonBicat.SubBicategory M`: such classes of objects and 1-morphisms.
* `CategoryTheory.Bicategory.SymMonBicat.SubBicategory.symMonBicat`: the bicategory they give.
* `CategoryTheory.Bicategory.SymMonBicat.SubBicategory.extend`: a homomorphism into it as one into
  the original bicategory.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory.SymMonBicat

variable (M : SymMonBicat.{w, v, u})

/-- A locally full sub-bicategory: a class of objects and a class of 1-morphisms which are closed
under the operations of `M`. -/
structure SubBicategory where
  /-- The objects in the class. -/
  mem : M.carrier → Prop
  /-- The 1-morphisms in the class. -/
  hom {a b : M.carrier} : (a ⟶ b) → Prop
  mem_unit : mem M.monoidal.tensorUnit.unit
  mem_tensor {a b : M.carrier} : mem a → mem b → mem (M.monoidal.tensorObj a b)
  hom_id {a : M.carrier} : mem a → hom (𝟙 a)
  hom_comp {a b c : M.carrier} {f : a ⟶ b} {g : b ⟶ c} : hom f → hom g → hom (f ≫ g)
  hom_tensor {a b a' b' : M.carrier} {f : a ⟶ a'} {g : b ⟶ b'} :
    hom f → hom g → hom (M.monoidal.tensorHom f g)
  hom_associator {a b c : M.carrier} : mem a → mem b → mem c →
    hom (M.monoidal.associator.hom.app ((a, b), c)) ∧
      hom (M.monoidal.associator.inv.app ((a, b), c))
  hom_leftUnitor {a : M.carrier} : mem a →
    hom (M.monoidal.tensorUnit.leftUnitor.hom.app a) ∧
      hom (M.monoidal.tensorUnit.leftUnitor.inv.app a)
  hom_rightUnitor {a : M.carrier} : mem a →
    hom (M.monoidal.tensorUnit.rightUnitor.hom.app a) ∧
      hom (M.monoidal.tensorUnit.rightUnitor.inv.app a)
  hom_braiding {a b : M.carrier} : mem a → mem b →
    hom (M.sylleptic.braiding.hom.app (a, b)) ∧ hom (M.sylleptic.braiding.inv.app (a, b))

namespace SubBicategory

variable {M} (R : M.SubBicategory)

/-- The objects in the class. -/
def Obj : Type u := {a : M.carrier // R.mem a}

/-- The 1-morphisms in the class. -/
abbrev Hom (a b : M.carrier) : Type v := {f : a ⟶ b // R.hom f}

/-- All 2-morphisms between the 1-morphisms in the class. -/
@[ext]
structure Cell {a b : M.carrier} (f g : R.Hom a b) : Type w where
  /-- The 2-morphism of `M`. -/
  cell : f.1 ⟶ g.1

@[instance_reducible] def homCat (a b : M.carrier) : Category.{w} (R.Hom a b) where
  Hom f g := R.Cell f g
  id f := ⟨𝟙 f.1⟩
  comp η θ := ⟨η.cell ≫ θ.cell⟩

attribute [local instance] homCat

variable {R} in
/-- An invertible 2-morphism of `M` between 1-morphisms in the class. -/
@[simps]
def isoMk {a b : M.carrier} {f g : R.Hom a b} (e : f.1 ≅ g.1) : f ≅ g where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Cell.ext e.hom_inv_id
  inv_hom_id := Cell.ext e.inv_hom_id

instance : Bicategory.{w, v} R.Obj where
  Hom a b := R.Hom a.1 b.1
  id a := ⟨𝟙 a.1, R.hom_id a.2⟩
  comp f g := ⟨f.1 ≫ g.1, R.hom_comp f.2 g.2⟩
  homCategory a b := R.homCat a.1 b.1
  whiskerLeft f _ _ η := ⟨f.1 ◁ η.cell⟩
  whiskerRight η h := ⟨η.cell ▷ h.1⟩
  associator f g h := isoMk (α_ f.1 g.1 h.1)
  leftUnitor f := isoMk (λ_ f.1)
  rightUnitor f := isoMk (ρ_ f.1)
  whiskerLeft_id f g := Cell.ext (whiskerLeft_id f.1 g.1)
  whiskerLeft_comp f _ _ _ η θ := Cell.ext (whiskerLeft_comp f.1 η.cell θ.cell)
  id_whiskerLeft η := Cell.ext (id_whiskerLeft η.cell)
  comp_whiskerLeft f g _ _ η := Cell.ext (comp_whiskerLeft f.1 g.1 η.cell)
  id_whiskerRight f g := Cell.ext (id_whiskerRight f.1 g.1)
  comp_whiskerRight η θ i := Cell.ext (comp_whiskerRight η.cell θ.cell i.1)
  whiskerRight_id η := Cell.ext (whiskerRight_id η.cell)
  whiskerRight_comp η g h := Cell.ext (whiskerRight_comp η.cell g.1 h.1)
  whisker_assoc f _ _ η h := Cell.ext (whisker_assoc f.1 η.cell h.1)
  whisker_exchange η θ := Cell.ext (whisker_exchange η.cell θ.cell)
  pentagon f g h i := Cell.ext (Bicategory.pentagon f.1 g.1 h.1 i.1)
  triangle f g := Cell.ext (Bicategory.triangle f.1 g.1)

/-- The tensor product of objects in the class. -/
def tensor : R.Obj × R.Obj ⥤ᵖ R.Obj where
  obj X := ⟨M.monoidal.tensor.obj (X.1.1, X.2.1), R.mem_tensor X.1.2 X.2.2⟩
  map f := ⟨M.monoidal.tensor.map (M.homPair f.1.1 f.2.1), R.hom_tensor f.1.2 f.2.2⟩
  map₂ η := ⟨M.tensorCell η.1.cell η.2.cell⟩
  map₂_id f := Cell.ext (M.monoidal.tensor.map₂_id (M.homPair f.1.1 f.2.1))
  map₂_comp η θ := Cell.ext
    (M.monoidal.tensor.map₂_comp (cellPair η.1.cell η.2.cell) (cellPair θ.1.cell θ.2.cell))
  mapId X := isoMk (M.monoidal.tensor.mapId (X.1.1, X.2.1))
  mapComp f g := isoMk
    (M.monoidal.tensor.mapComp (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1))
  map₂_whisker_left f _ _ η := Cell.ext
    (M.monoidal.tensor.map₂_whisker_left (M.homPair f.1.1 f.2.1) (cellPair η.1.cell η.2.cell))
  map₂_whisker_right η h := Cell.ext
    (M.monoidal.tensor.map₂_whisker_right (cellPair η.1.cell η.2.cell) (M.homPair h.1.1 h.2.1))
  map₂_associator f g h := Cell.ext (M.monoidal.tensor.map₂_associator
    (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1) (M.homPair h.1.1 h.2.1))
  map₂_left_unitor f := Cell.ext (M.monoidal.tensor.map₂_left_unitor (M.homPair f.1.1 f.2.1))
  map₂_right_unitor f := Cell.ext (M.monoidal.tensor.map₂_right_unitor (M.homPair f.1.1 f.2.1))

/-- The associator of objects in the class. -/
def associatorEquiv :
    Bicategory.Equivalence (tensorLeftAssoc R.tensor) (tensorRightAssoc R.tensor) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.associator.hom.app ((X.1.1.1, X.1.2.1), X.2.1),
        (R.hom_associator X.1.1.2 X.1.2.2 X.2.2).1⟩
      naturality := fun f ↦ isoMk
        (M.monoidal.associator.hom.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
      naturality_naturality := fun η ↦ Cell.ext
        (M.monoidal.associator.hom.naturality_naturality
          (cellPair (cellPair η.1.1.cell η.1.2.cell) η.2.cell))
      naturality_id := fun X ↦ Cell.ext
        (M.monoidal.associator.hom.naturality_id ((X.1.1.1, X.1.2.1), X.2.1))
      naturality_comp := fun f g ↦ Cell.ext (M.monoidal.associator.hom.naturality_comp
        (M.homTriple f.1.1.1 f.1.2.1 f.2.1) (M.homTriple g.1.1.1 g.1.2.1 g.2.1)) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.associator.inv.app ((X.1.1.1, X.1.2.1), X.2.1),
        (R.hom_associator X.1.1.2 X.1.2.2 X.2.2).2⟩
      naturality := fun f ↦ isoMk
        (M.monoidal.associator.inv.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
      naturality_naturality := fun η ↦ Cell.ext
        (M.monoidal.associator.inv.naturality_naturality
          (cellPair (cellPair η.1.1.cell η.1.2.cell) η.2.cell))
      naturality_id := fun X ↦ Cell.ext
        (M.monoidal.associator.inv.naturality_id ((X.1.1.1, X.1.2.1), X.2.1))
      naturality_comp := fun f g ↦ Cell.ext (M.monoidal.associator.inv.naturality_comp
        (M.homTriple f.1.1.1 f.1.2.1 f.2.1) (M.homTriple g.1.1.1 g.1.2.1 g.2.1)) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (M.monoidal.toTensorAssociator.assocUnitIso X.1.1.1 X.1.2.1 X.2.1))
    fun f ↦ Cell.ext
      (M.monoidal.associator.unit.hom.as.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (M.monoidal.toTensorAssociator.assocCounitIso X.1.1.1 X.1.2.1 X.2.1))
    fun f ↦ Cell.ext
      (M.monoidal.associator.counit.hom.as.naturality (M.homTriple f.1.1.1 f.1.2.1 f.2.1))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    Cell.ext (M.monoidal.toTensorAssociator.assocAdjunction X.1.1.1 X.1.2.1 X.2.1).left_triangle)

/-- The tensor product of objects in the class, with its associator. -/
abbrev tensorAssociator : TensorAssociator R.Obj := ⟨R.tensor, R.associatorEquiv⟩

/-- The unit, which is in the class. -/
abbrev unit : R.Obj := ⟨M.monoidal.tensorUnit.unit, R.mem_unit⟩

/-- The left unitor of objects in the class. -/
def leftUnitorEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectR R.unit R.Obj).toPseudofunctor.comp R.tensor)
      (Pseudofunctor.id R.Obj) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.leftUnitor.hom.app X.1, (R.hom_leftUnitor X.2).1⟩
      naturality := fun f ↦ isoMk (M.monoidal.tensorUnit.leftUnitor.hom.naturality f.1)
      naturality_naturality := fun η ↦ Cell.ext
        (M.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality η.cell)
      naturality_id := fun X ↦ Cell.ext (M.monoidal.tensorUnit.leftUnitor.hom.naturality_id X.1)
      naturality_comp := fun f g ↦ Cell.ext
        (M.monoidal.tensorUnit.leftUnitor.hom.naturality_comp f.1 g.1) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.leftUnitor.inv.app X.1, (R.hom_leftUnitor X.2).2⟩
      naturality := fun f ↦ isoMk (M.monoidal.tensorUnit.leftUnitor.inv.naturality f.1)
      naturality_naturality := fun η ↦ Cell.ext
        (M.monoidal.tensorUnit.leftUnitor.inv.naturality_naturality η.cell)
      naturality_id := fun X ↦ Cell.ext (M.monoidal.tensorUnit.leftUnitor.inv.naturality_id X.1)
      naturality_comp := fun f g ↦ Cell.ext
        (M.monoidal.tensorUnit.leftUnitor.inv.naturality_comp f.1 g.1) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (Bicategory.Equivalence.unitAppIso M.monoidal.tensorUnit.leftUnitor X.1))
    fun f ↦ Cell.ext (M.monoidal.tensorUnit.leftUnitor.unit.hom.as.naturality f.1)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (Bicategory.Equivalence.counitAppIso M.monoidal.tensorUnit.leftUnitor X.1))
    fun f ↦ Cell.ext (M.monoidal.tensorUnit.leftUnitor.counit.hom.as.naturality f.1)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    Cell.ext (M.monoidal.tensorUnit.leftUnitor.appAdjunction X.1).left_triangle)

/-- The right unitor of objects in the class. -/
def rightUnitorEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectL R.Obj R.unit).toPseudofunctor.comp R.tensor)
      (Pseudofunctor.id R.Obj) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.rightUnitor.hom.app X.1, (R.hom_rightUnitor X.2).1⟩
      naturality := fun f ↦ isoMk (M.monoidal.tensorUnit.rightUnitor.hom.naturality f.1)
      naturality_naturality := fun η ↦ Cell.ext
        (M.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality η.cell)
      naturality_id := fun X ↦ Cell.ext (M.monoidal.tensorUnit.rightUnitor.hom.naturality_id X.1)
      naturality_comp := fun f g ↦ Cell.ext
        (M.monoidal.tensorUnit.rightUnitor.hom.naturality_comp f.1 g.1) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.rightUnitor.inv.app X.1, (R.hom_rightUnitor X.2).2⟩
      naturality := fun f ↦ isoMk (M.monoidal.tensorUnit.rightUnitor.inv.naturality f.1)
      naturality_naturality := fun η ↦ Cell.ext
        (M.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality η.cell)
      naturality_id := fun X ↦ Cell.ext (M.monoidal.tensorUnit.rightUnitor.inv.naturality_id X.1)
      naturality_comp := fun f g ↦ Cell.ext
        (M.monoidal.tensorUnit.rightUnitor.inv.naturality_comp f.1 g.1) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (Bicategory.Equivalence.unitAppIso M.monoidal.tensorUnit.rightUnitor X.1))
    fun f ↦ Cell.ext (M.monoidal.tensorUnit.rightUnitor.unit.hom.as.naturality f.1)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (Bicategory.Equivalence.counitAppIso M.monoidal.tensorUnit.rightUnitor X.1))
    fun f ↦ Cell.ext (M.monoidal.tensorUnit.rightUnitor.counit.hom.as.naturality f.1)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    Cell.ext (M.monoidal.tensorUnit.rightUnitor.appAdjunction X.1).left_triangle)

/-- The unit with its unitors. -/
abbrev tensorUnit : TensorUnit R.tensorAssociator := ⟨R.unit, R.leftUnitorEquiv, R.rightUnitorEquiv⟩

/-- The braiding of objects in the class. -/
def braidingEquiv :
    Bicategory.Equivalence R.tensor
      ((Bicategory.Prod.swap R.Obj R.Obj).toPseudofunctor.comp R.tensor) where
  hom :=
    { app := fun X ↦ ⟨M.sylleptic.braiding.hom.app (X.1.1, X.2.1), (R.hom_braiding X.1.2 X.2.2).1⟩
      naturality := fun f ↦ isoMk (M.sylleptic.braiding.hom.naturality (M.homPair f.1.1 f.2.1))
      naturality_naturality := fun η ↦ Cell.ext
        (M.sylleptic.braiding.hom.naturality_naturality (cellPair η.1.cell η.2.cell))
      naturality_id := fun X ↦ Cell.ext (M.sylleptic.braiding.hom.naturality_id (X.1.1, X.2.1))
      naturality_comp := fun f g ↦ Cell.ext (M.sylleptic.braiding.hom.naturality_comp
        (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1)) }
  inv :=
    { app := fun X ↦ ⟨M.sylleptic.braiding.inv.app (X.1.1, X.2.1), (R.hom_braiding X.1.2 X.2.2).2⟩
      naturality := fun f ↦ isoMk (M.sylleptic.braiding.inv.naturality (M.homPair f.1.1 f.2.1))
      naturality_naturality := fun η ↦ Cell.ext
        (M.sylleptic.braiding.inv.naturality_naturality (cellPair η.1.cell η.2.cell))
      naturality_id := fun X ↦ Cell.ext (M.sylleptic.braiding.inv.naturality_id (X.1.1, X.2.1))
      naturality_comp := fun f g ↦ Cell.ext (M.sylleptic.braiding.inv.naturality_comp
        (M.homPair f.1.1 f.2.1) (M.homPair g.1.1 g.2.1)) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (Bicategory.Equivalence.unitAppIso M.sylleptic.braiding (X.1.1, X.2.1)))
    fun f ↦ Cell.ext (M.sylleptic.braiding.unit.hom.as.naturality (M.homPair f.1.1 f.2.1))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ isoMk (Bicategory.Equivalence.counitAppIso M.sylleptic.braiding (X.1.1, X.2.1)))
    fun f ↦ Cell.ext (M.sylleptic.braiding.counit.hom.as.naturality (M.homPair f.1.1 f.2.1))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    Cell.ext (M.sylleptic.braiding.appAdjunction (X.1.1, X.2.1)).left_triangle)

/-- The monoidal structure on the objects in the class. -/
def monoidal : MonoidalBicategory R.Obj where
  toTensorAssociator := R.tensorAssociator
  pentagonator :=
    { app := fun A B C D ↦ isoMk (M.monoidal.pentagonator.app A.1 B.1 C.1 D.1)
      naturality := fun f g h k ↦ Cell.ext (M.monoidal.pentagonator.naturality f.1 g.1 h.1 k.1) }
  associahedron A B C D E := Cell.ext (M.monoidal.associahedron A.1 B.1 C.1 D.1 E.1)
  tensorUnit := R.tensorUnit
  twoUnitors :=
    { lambda := fun A B ↦ isoMk (M.monoidal.twoUnitors.lambda A.1 B.1)
      lambda_naturality := fun f g ↦ Cell.ext (M.monoidal.twoUnitors.lambda_naturality f.1 g.1)
      mu := fun A B ↦ isoMk (M.monoidal.twoUnitors.mu A.1 B.1)
      mu_naturality := fun f g ↦ Cell.ext (M.monoidal.twoUnitors.mu_naturality f.1 g.1)
      rho := fun A B ↦ isoMk (M.monoidal.twoUnitors.rho A.1 B.1)
      rho_naturality := fun f g ↦ Cell.ext (M.monoidal.twoUnitors.rho_naturality f.1 g.1) }
  unitPrism₂ A C D := Cell.ext (M.monoidal.unitPrism₂ A.1 C.1 D.1)
  unitPrism₃ A C D := Cell.ext (M.monoidal.unitPrism₃ A.1 C.1 D.1)

-- The laws are compared with those of the original bicategory by unfolding them.
set_option maxHeartbeats 1600000 in
/-- The braiding and the syllepsis of objects in the class. -/
def sylleptic : SyllepticMonoidalBicategory R.monoidal.toTensorAssociator R.monoidal.pentagonator
    R.monoidal.associahedron R.monoidal.tensorUnit R.monoidal.twoUnitors where
  braiding := R.braidingEquiv
  hexagonators :=
    { hexR := fun A B C ↦ isoMk (M.sylleptic.hexagonators.hexR A.1 B.1 C.1)
      hexR_naturality := fun f g h ↦ Cell.ext (M.sylleptic.hexagonators.hexR_naturality f.1 g.1 h.1)
      hexS := fun A B C ↦ isoMk (M.sylleptic.hexagonators.hexS A.1 B.1 C.1)
      hexS_naturality := fun f g h ↦
        Cell.ext (M.sylleptic.hexagonators.hexS_naturality f.1 g.1 h.1) }
  shuffleOneThree A B C D := Cell.ext (M.sylleptic.shuffleOneThree A.1 B.1 C.1 D.1)
  shuffleThreeOne A B C D := Cell.ext (M.sylleptic.shuffleThreeOne A.1 B.1 C.1 D.1)
  shuffleTwoTwo A B C D := Cell.ext (M.sylleptic.shuffleTwoTwo A.1 B.1 C.1 D.1)
  breenPolytope A B C := Cell.ext (M.sylleptic.breenPolytope A.1 B.1 C.1)
  syllepsis :=
    { app := fun A B ↦ isoMk (M.sylleptic.syllepsis.app A.1 B.1)
      naturality := fun f g ↦ Cell.ext (M.sylleptic.syllepsis.naturality f.1 g.1) }
  compatR A B C := Cell.ext (M.sylleptic.compatR A.1 B.1 C.1)
  compatS A B C := Cell.ext (M.sylleptic.compatS A.1 B.1 C.1)

/-- The sub-bicategory of the objects and 1-morphisms in the class. -/
def symMonBicat : SymMonBicat.{w, v, u} where
  carrier := R.Obj
  monoidal := R.monoidal
  sylleptic := R.sylleptic
  isSymmetric A B := Cell.ext (M.isSymmetric A.1 B.1)

variable {R}

/-- An invertible 2-morphism between 1-morphisms in the class, in the original bicategory. -/
@[simps]
def homIso {a b : R.Obj} {f g : a ⟶ b} (e : f ≅ g) : f.1 ≅ g.1 where
  hom := e.hom.cell
  inv := e.inv.cell
  hom_inv_id := congrArg Cell.cell e.hom_inv_id
  inv_hom_id := congrArg Cell.cell e.inv_hom_id

variable {N : SymMonBicat.{w', v', u'}} (E : SymmetricMonoidalHomomorphism N R.symMonBicat)

/-- The pseudofunctor of a homomorphism into the sub-bicategory, in the original one. -/
def extendPseudofunctor : N.carrier ⥤ᵖ M.carrier where
  obj X := (E.obj X).1
  map f := (E.map f).1
  map₂ η := (E.map₂ η).cell
  map₂_id f := congrArg Cell.cell (E.map₂_id f)
  map₂_comp η θ := congrArg Cell.cell (E.map₂_comp η θ)
  mapId X := homIso (E.mapId X)
  mapComp f g := homIso (E.mapComp f g)
  map₂_whisker_left f _ _ η := congrArg Cell.cell (E.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg Cell.cell (E.map₂_whisker_right η h)
  map₂_associator f g h := congrArg Cell.cell (E.map₂_associator f g h)
  map₂_left_unitor f := congrArg Cell.cell (E.map₂_left_unitor f)
  map₂_right_unitor f := congrArg Cell.cell (E.map₂_right_unitor f)

/-- The tensor comparison of a homomorphism into the sub-bicategory, in the original one. -/
def extendTensor : Bicategory.Equivalence
    (((extendPseudofunctor E).prod (extendPseudofunctor E)).comp M.monoidal.tensor)
    (N.monoidal.tensor.comp (extendPseudofunctor E)) where
  hom :=
    { app := fun X ↦ (E.χ.hom.app X).1
      naturality := fun f ↦ homIso (E.χ.hom.naturality f)
      naturality_naturality := fun η ↦ congrArg Cell.cell (E.χ.hom.naturality_naturality η)
      naturality_id := fun X ↦ congrArg Cell.cell (E.χ.hom.naturality_id X)
      naturality_comp := fun f g ↦ congrArg Cell.cell (E.χ.hom.naturality_comp f g) }
  inv :=
    { app := fun X ↦ (E.χ.inv.app X).1
      naturality := fun f ↦ homIso (E.χ.inv.naturality f)
      naturality_naturality := fun η ↦ congrArg Cell.cell (E.χ.inv.naturality_naturality η)
      naturality_id := fun X ↦ congrArg Cell.cell (E.χ.inv.naturality_id X)
      naturality_comp := fun f g ↦ congrArg Cell.cell (E.χ.inv.naturality_comp f g) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ homIso (Bicategory.Equivalence.unitAppIso E.χ X))
    fun f ↦ (congrArg Cell.cell (E.χ.unit.hom.as.naturality f) :)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ homIso (Bicategory.Equivalence.counitAppIso E.χ X))
    fun f ↦ (congrArg Cell.cell (E.χ.counit.hom.as.naturality f) :)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦
    congrArg Cell.cell (E.χ.appAdjunction X).left_triangle)

-- The laws are compared with those of the given homomorphism by unfolding them.
set_option maxHeartbeats 1600000 in
/-- A homomorphism into the sub-bicategory as one into the original bicategory. -/
def extend : SymmetricMonoidalHomomorphism N M where
  toPseudofunctor := extendPseudofunctor E
  χ := extendTensor E
  ι :=
    { hom := E.ι.hom.1
      inv := E.ι.inv.1
      unit := homIso E.ι.unit
      counit := homIso E.ι.counit
      left_triangle := Iso.ext (congrArg Cell.cell (congrArg Iso.hom E.ι.left_triangle)) }
  ω A B C := homIso (E.ω A B C)
  ω_naturality f g h := congrArg Cell.cell (E.ω_naturality f g h)
  γ A := homIso (E.γ A)
  γ_naturality f := congrArg Cell.cell (E.γ_naturality f)
  δ A := homIso (E.δ A)
  δ_naturality f := congrArg Cell.cell (E.δ_naturality f)
  u A B := homIso (E.u A B)
  u_naturality f g := congrArg Cell.cell (E.u_naturality f g)
  sha1 A B := congrArg Cell.cell (E.sha1 A B)
  hta1 A B C D := congrArg Cell.cell (E.hta1 A B C D)
  hta2 A B := congrArg Cell.cell (E.hta2 A B)
  bha1 A B C := congrArg Cell.cell (E.bha1 A B C)
  bha2 A B C := congrArg Cell.cell (E.bha2 A B C)

end SubBicategory

end CategoryTheory.Bicategory.SymMonBicat
