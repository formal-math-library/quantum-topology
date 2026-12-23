import Canon.Lemmas.CobordismLow.Companions.RestrictCells
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid

/-!
# Only the invertible 2-morphisms

The objects, the 1-morphisms and the invertible 2-morphisms of a symmetric monoidal bicategory form
one again: its laws are those of the original one.

## Main definitions

* `CategoryTheory.Bicategory.SymMonBicat.pith M`: the symmetric monoidal bicategory that they form.
-/

universe w v u

open CategoryTheory Bicategory
open Bicategory.Pith (hom₂_ext)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory.SymMonBicat

variable (M : SymMonBicat.{w, v, u})

/-- The tensor product of two invertible 2-morphisms. -/
def tensorIso {a b a' b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ≅ f') (θ : g ≅ g') :
    M.monoidal.tensorHom f g ≅ M.monoidal.tensorHom f' g' where
  hom := M.tensorCell η.hom θ.hom
  inv := M.tensorCell η.inv θ.inv
  hom_inv_id :=
    (M.monoidal.tensor.map₂_comp (cellPair η.hom θ.hom) (cellPair η.inv θ.inv)).symm.trans
      ((congrArg M.monoidal.tensor.map₂ (Prod.ext η.hom_inv_id θ.hom_inv_id)).trans
        (M.monoidal.tensor.map₂_id (M.homPair f g)))
  inv_hom_id :=
    (M.monoidal.tensor.map₂_comp (cellPair η.inv θ.inv) (cellPair η.hom θ.hom)).symm.trans
      ((congrArg M.monoidal.tensor.map₂ (Prod.ext η.inv_hom_id θ.inv_hom_id)).trans
        (M.monoidal.tensor.map₂_id (M.homPair f' g')))

namespace Pith

/-- Two objects, as an object of the square of `M`. -/
abbrev pair (X : Pith M.carrier × Pith M.carrier) : M.carrier × M.carrier :=
  (X.1.as, X.2.as)

/-- Three objects, as an object of the cube of `M`. -/
abbrev triple (X : (Pith M.carrier × Pith M.carrier) × Pith M.carrier) :
    (M.carrier × M.carrier) × M.carrier :=
  (pair M X.1, X.2.as)

/-- The tensor product. -/
def tensor : Pith M.carrier × Pith M.carrier ⥤ᵖ Pith M.carrier where
  obj X := ⟨M.monoidal.tensor.obj (pair M X)⟩
  map f := ⟨M.monoidal.tensor.map (M.homPair f.1.of f.2.of)⟩
  map₂ η := ⟨M.tensorIso η.1.iso η.2.iso⟩
  map₂_id f := hom₂_ext _ (M.monoidal.tensor.map₂_id (M.homPair f.1.of f.2.of))
  map₂_comp η θ := hom₂_ext _ (M.monoidal.tensor.map₂_comp
    (cellPair η.1.iso.hom η.2.iso.hom) (cellPair θ.1.iso.hom θ.2.iso.hom))
  mapId X := Core.isoMk (M.monoidal.tensor.mapId (pair M X))
  mapComp f g := Core.isoMk
    (M.monoidal.tensor.mapComp (M.homPair f.1.of f.2.of) (M.homPair g.1.of g.2.of))
  map₂_whisker_left f _ _ η := hom₂_ext _ (M.monoidal.tensor.map₂_whisker_left
    (M.homPair f.1.of f.2.of) (cellPair η.1.iso.hom η.2.iso.hom))
  map₂_whisker_right η h := hom₂_ext _ (M.monoidal.tensor.map₂_whisker_right
    (cellPair η.1.iso.hom η.2.iso.hom) (M.homPair h.1.of h.2.of))
  map₂_associator f g h := hom₂_ext _ (M.monoidal.tensor.map₂_associator
    (M.homPair f.1.of f.2.of) (M.homPair g.1.of g.2.of) (M.homPair h.1.of h.2.of))
  map₂_left_unitor f := hom₂_ext _ (M.monoidal.tensor.map₂_left_unitor (M.homPair f.1.of f.2.of))
  map₂_right_unitor f := hom₂_ext _ (M.monoidal.tensor.map₂_right_unitor (M.homPair f.1.of f.2.of))

/-- The associator. -/
def associatorEquiv :
    Bicategory.Equivalence (tensorLeftAssoc (tensor M)) (tensorRightAssoc (tensor M)) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.associator.hom.app (triple M X)⟩
      naturality := fun f ↦ Core.isoMk
        (M.monoidal.associator.hom.naturality (M.homTriple f.1.1.of f.1.2.of f.2.of))
      naturality_naturality := fun η ↦ hom₂_ext _ (M.monoidal.associator.hom.naturality_naturality
        (cellPair (cellPair η.1.1.iso.hom η.1.2.iso.hom) η.2.iso.hom))
      naturality_id := fun X ↦ hom₂_ext _ (M.monoidal.associator.hom.naturality_id (triple M X))
      naturality_comp := fun f g ↦ hom₂_ext _ (M.monoidal.associator.hom.naturality_comp
        (M.homTriple f.1.1.of f.1.2.of f.2.of) (M.homTriple g.1.1.of g.1.2.of g.2.of)) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.associator.inv.app (triple M X)⟩
      naturality := fun f ↦ Core.isoMk
        (M.monoidal.associator.inv.naturality (M.homTriple f.1.1.of f.1.2.of f.2.of))
      naturality_naturality := fun η ↦ hom₂_ext _ (M.monoidal.associator.inv.naturality_naturality
        (cellPair (cellPair η.1.1.iso.hom η.1.2.iso.hom) η.2.iso.hom))
      naturality_id := fun X ↦ hom₂_ext _ (M.monoidal.associator.inv.naturality_id (triple M X))
      naturality_comp := fun f g ↦ hom₂_ext _ (M.monoidal.associator.inv.naturality_comp
        (M.homTriple f.1.1.of f.1.2.of f.2.of) (M.homTriple g.1.1.of g.1.2.of g.2.of)) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk
      (M.monoidal.toTensorAssociator.assocUnitIso X.1.1.as X.1.2.as X.2.as))
    fun f ↦ hom₂_ext _
      (M.monoidal.associator.unit.hom.as.naturality (M.homTriple f.1.1.of f.1.2.of f.2.of))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk
      (M.monoidal.toTensorAssociator.assocCounitIso X.1.1.as X.1.2.as X.2.as))
    fun f ↦ hom₂_ext _
      (M.monoidal.associator.counit.hom.as.naturality (M.homTriple f.1.1.of f.1.2.of f.2.of))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦ hom₂_ext _
    (M.monoidal.toTensorAssociator.assocAdjunction X.1.1.as X.1.2.as X.2.as).left_triangle)

/-- The tensor product with its associator. -/
abbrev tensorAssociator : TensorAssociator (Pith M.carrier) := ⟨tensor M, associatorEquiv M⟩

/-- The left unitor. -/
def leftUnitorEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectR (Pith.mk M.monoidal.tensorUnit.unit)
      (Pith M.carrier)).toPseudofunctor.comp (tensor M)) (Pseudofunctor.id (Pith M.carrier)) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.leftUnitor.hom.app X.as⟩
      naturality := fun f ↦ Core.isoMk (M.monoidal.tensorUnit.leftUnitor.hom.naturality f.of)
      naturality_naturality := fun η ↦ hom₂_ext _
        (M.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality η.iso.hom)
      naturality_id := fun X ↦ hom₂_ext _ (M.monoidal.tensorUnit.leftUnitor.hom.naturality_id X.as)
      naturality_comp := fun f g ↦ hom₂_ext _
        (M.monoidal.tensorUnit.leftUnitor.hom.naturality_comp f.of g.of) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.leftUnitor.inv.app X.as⟩
      naturality := fun f ↦ Core.isoMk (M.monoidal.tensorUnit.leftUnitor.inv.naturality f.of)
      naturality_naturality := fun η ↦ hom₂_ext _
        (M.monoidal.tensorUnit.leftUnitor.inv.naturality_naturality η.iso.hom)
      naturality_id := fun X ↦ hom₂_ext _ (M.monoidal.tensorUnit.leftUnitor.inv.naturality_id X.as)
      naturality_comp := fun f g ↦ hom₂_ext _
        (M.monoidal.tensorUnit.leftUnitor.inv.naturality_comp f.of g.of) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk (Bicategory.Equivalence.unitAppIso M.monoidal.tensorUnit.leftUnitor X.as))
    fun f ↦ hom₂_ext _ (M.monoidal.tensorUnit.leftUnitor.unit.hom.as.naturality f.of)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk (Bicategory.Equivalence.counitAppIso M.monoidal.tensorUnit.leftUnitor X.as))
    fun f ↦ hom₂_ext _ (M.monoidal.tensorUnit.leftUnitor.counit.hom.as.naturality f.of)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦ hom₂_ext _
    (M.monoidal.tensorUnit.leftUnitor.appAdjunction X.as).left_triangle)

/-- The right unitor. -/
def rightUnitorEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectL (Pith M.carrier)
      (Pith.mk M.monoidal.tensorUnit.unit)).toPseudofunctor.comp (tensor M))
        (Pseudofunctor.id (Pith M.carrier)) where
  hom :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.rightUnitor.hom.app X.as⟩
      naturality := fun f ↦ Core.isoMk (M.monoidal.tensorUnit.rightUnitor.hom.naturality f.of)
      naturality_naturality := fun η ↦ hom₂_ext _
        (M.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality η.iso.hom)
      naturality_id := fun X ↦ hom₂_ext _ (M.monoidal.tensorUnit.rightUnitor.hom.naturality_id X.as)
      naturality_comp := fun f g ↦ hom₂_ext _
        (M.monoidal.tensorUnit.rightUnitor.hom.naturality_comp f.of g.of) }
  inv :=
    { app := fun X ↦ ⟨M.monoidal.tensorUnit.rightUnitor.inv.app X.as⟩
      naturality := fun f ↦ Core.isoMk (M.monoidal.tensorUnit.rightUnitor.inv.naturality f.of)
      naturality_naturality := fun η ↦ hom₂_ext _
        (M.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality η.iso.hom)
      naturality_id := fun X ↦ hom₂_ext _ (M.monoidal.tensorUnit.rightUnitor.inv.naturality_id X.as)
      naturality_comp := fun f g ↦ hom₂_ext _
        (M.monoidal.tensorUnit.rightUnitor.inv.naturality_comp f.of g.of) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk (Bicategory.Equivalence.unitAppIso M.monoidal.tensorUnit.rightUnitor X.as))
    fun f ↦ hom₂_ext _ (M.monoidal.tensorUnit.rightUnitor.unit.hom.as.naturality f.of)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk
      (Bicategory.Equivalence.counitAppIso M.monoidal.tensorUnit.rightUnitor X.as))
    fun f ↦ hom₂_ext _ (M.monoidal.tensorUnit.rightUnitor.counit.hom.as.naturality f.of)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦ hom₂_ext _
    (M.monoidal.tensorUnit.rightUnitor.appAdjunction X.as).left_triangle)

/-- The unit with its unitors. -/
abbrev tensorUnit : TensorUnit (tensorAssociator M) :=
  ⟨⟨M.monoidal.tensorUnit.unit⟩, leftUnitorEquiv M, rightUnitorEquiv M⟩

/-- The braiding. -/
def braidingEquiv :
    Bicategory.Equivalence (tensor M) ((Bicategory.Prod.swap (Pith M.carrier)
      (Pith M.carrier)).toPseudofunctor.comp (tensor M)) where
  hom :=
    { app := fun X ↦ ⟨M.sylleptic.braiding.hom.app (pair M X)⟩
      naturality := fun f ↦ Core.isoMk
        (M.sylleptic.braiding.hom.naturality (M.homPair f.1.of f.2.of))
      naturality_naturality := fun η ↦ hom₂_ext _ (M.sylleptic.braiding.hom.naturality_naturality
        (cellPair η.1.iso.hom η.2.iso.hom))
      naturality_id := fun X ↦ hom₂_ext _ (M.sylleptic.braiding.hom.naturality_id (pair M X))
      naturality_comp := fun f g ↦ hom₂_ext _ (M.sylleptic.braiding.hom.naturality_comp
        (M.homPair f.1.of f.2.of) (M.homPair g.1.of g.2.of)) }
  inv :=
    { app := fun X ↦ ⟨M.sylleptic.braiding.inv.app (pair M X)⟩
      naturality := fun f ↦ Core.isoMk
        (M.sylleptic.braiding.inv.naturality (M.homPair f.1.of f.2.of))
      naturality_naturality := fun η ↦ hom₂_ext _ (M.sylleptic.braiding.inv.naturality_naturality
        (cellPair η.1.iso.hom η.2.iso.hom))
      naturality_id := fun X ↦ hom₂_ext _ (M.sylleptic.braiding.inv.naturality_id (pair M X))
      naturality_comp := fun f g ↦ hom₂_ext _ (M.sylleptic.braiding.inv.naturality_comp
        (M.homPair f.1.of f.2.of) (M.homPair g.1.of g.2.of)) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk (Bicategory.Equivalence.unitAppIso M.sylleptic.braiding (pair M X)))
    fun f ↦ hom₂_ext _ (M.sylleptic.braiding.unit.hom.as.naturality (M.homPair f.1.of f.2.of))
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Core.isoMk (Bicategory.Equivalence.counitAppIso M.sylleptic.braiding (pair M X)))
    fun f ↦ hom₂_ext _ (M.sylleptic.braiding.counit.hom.as.naturality (M.homPair f.1.of f.2.of))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X ↦ hom₂_ext _
    (M.sylleptic.braiding.appAdjunction (pair M X)).left_triangle)

/-- The monoidal structure. -/
def monoidal : MonoidalBicategory (Pith M.carrier) where
  toTensorAssociator := tensorAssociator M
  pentagonator :=
    { app := fun A B C D ↦ Core.isoMk (M.monoidal.pentagonator.app A.as B.as C.as D.as)
      naturality := fun f g h k ↦
        hom₂_ext _ (M.monoidal.pentagonator.naturality f.of g.of h.of k.of) }
  associahedron A B C D E :=
    hom₂_ext _ (M.monoidal.associahedron A.as B.as C.as D.as E.as)
  tensorUnit := tensorUnit M
  twoUnitors :=
    { lambda := fun A B ↦ Core.isoMk (M.monoidal.twoUnitors.lambda A.as B.as)
      lambda_naturality := fun f g ↦
        hom₂_ext _ (M.monoidal.twoUnitors.lambda_naturality f.of g.of)
      mu := fun A B ↦ Core.isoMk (M.monoidal.twoUnitors.mu A.as B.as)
      mu_naturality := fun f g ↦ hom₂_ext _ (M.monoidal.twoUnitors.mu_naturality f.of g.of)
      rho := fun A B ↦ Core.isoMk (M.monoidal.twoUnitors.rho A.as B.as)
      rho_naturality := fun f g ↦ hom₂_ext _ (M.monoidal.twoUnitors.rho_naturality f.of g.of) }
  unitPrism₂ A C D := hom₂_ext _ (M.monoidal.unitPrism₂ A.as C.as D.as)
  unitPrism₃ A C D := hom₂_ext _ (M.monoidal.unitPrism₃ A.as C.as D.as)

-- The laws are compared with those of the original bicategory by unfolding them.
set_option maxHeartbeats 1600000 in
/-- The braiding and the syllepsis. -/
def sylleptic : SyllepticMonoidalBicategory (monoidal M).toTensorAssociator
    (monoidal M).pentagonator (monoidal M).associahedron (monoidal M).tensorUnit
      (monoidal M).twoUnitors where
  braiding := braidingEquiv M
  hexagonators :=
    { hexR := fun A B C ↦ Core.isoMk (M.sylleptic.hexagonators.hexR A.as B.as C.as)
      hexR_naturality := fun f g h ↦
        hom₂_ext _ (M.sylleptic.hexagonators.hexR_naturality f.of g.of h.of)
      hexS := fun A B C ↦ Core.isoMk (M.sylleptic.hexagonators.hexS A.as B.as C.as)
      hexS_naturality := fun f g h ↦
        hom₂_ext _ (M.sylleptic.hexagonators.hexS_naturality f.of g.of h.of) }
  shuffleOneThree A B C D := hom₂_ext _ (M.sylleptic.shuffleOneThree A.as B.as C.as D.as)
  shuffleThreeOne A B C D := hom₂_ext _ (M.sylleptic.shuffleThreeOne A.as B.as C.as D.as)
  shuffleTwoTwo A B C D := hom₂_ext _ (M.sylleptic.shuffleTwoTwo A.as B.as C.as D.as)
  breenPolytope A B C := hom₂_ext _ (M.sylleptic.breenPolytope A.as B.as C.as)
  syllepsis :=
    { app := fun A B ↦ Core.isoMk (M.sylleptic.syllepsis.app A.as B.as)
      naturality := fun f g ↦ hom₂_ext _ (M.sylleptic.syllepsis.naturality f.of g.of) }
  compatR A B C := hom₂_ext _ (M.sylleptic.compatR A.as B.as C.as)
  compatS A B C := hom₂_ext _ (M.sylleptic.compatS A.as B.as C.as)

end Pith

/-- The symmetric monoidal bicategory of the invertible 2-morphisms of `M`. -/
def pith : SymMonBicat.{w, v, u} where
  carrier := Pith M.carrier
  monoidal := Pith.monoidal M
  sylleptic := Pith.sylleptic M
  isSymmetric A B := hom₂_ext _ (M.isSymmetric A.as B.as)

end CategoryTheory.Bicategory.SymMonBicat
