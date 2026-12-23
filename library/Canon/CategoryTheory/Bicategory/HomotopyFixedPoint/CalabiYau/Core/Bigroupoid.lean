import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau.Core

universe w v

namespace CategoryTheory

open Bicategory

variable (K : Type w) [Field K]

/-- The bigroupoid of Calabi–Yau categories: the bicategory whose objects are the Calabi–Yau
categories, whose 1-morphisms are the equivalences of categories that are Calabi–Yau functors, and
whose 2-morphisms are the natural isomorphisms, with the composition of `CY`. It is the underlying
2-groupoid of `CY`: the 1-cells of `CY` that are equivalences in `CY`, and the invertible 2-cells.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
abbrev CalabiYauBigroupoid : Type _ := UnderlyingTwoGroupoid (CalabiYauCat.{w, v} K)

namespace CalabiYauBigroupoid

variable {K}

/-- The Calabi–Yau category underlying an object of the bigroupoid.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
abbrev cat (C : CalabiYauBigroupoid.{w, v} K) : CalabiYauCategory.{w, v} K := C.as.as.as

/-- The objects of the bigroupoid are exactly the Calabi–Yau categories.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
def objEquiv : CalabiYauBigroupoid.{w, v} K ≃ CalabiYauCategory.{w, v} K where
  toFun C := C.cat
  invFun X := ⟨⟨⟨X⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying functor of a 1-cell of the bigroupoid.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
abbrev Hom.functor {C D : CalabiYauBigroupoid.{w, v} K} (F : C ⟶ D) :
    C.cat.carrier ⥤ D.cat.carrier :=
  CalabiYauCat.Hom.functor F.of.1

/-- The 1-cells of the bigroupoid from `C` to `D` are exactly the Calabi–Yau functors
`C → D` (the 1-cells of `CY`) whose underlying functor is an equivalence.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
def oneCellEquiv (C D : CalabiYauBigroupoid.{w, v} K) :
    (C ⟶ D) ≃ {F : C.as.as ⟶ D.as.as // (CalabiYauCat.Hom.functor F).IsEquivalence} where
  toFun F := ⟨F.of.1, CalabiYauCat.isEquivalence_of_mem_equivalenceClass F.of.2⟩
  invFun F := ⟨⟨F.1, haveI := F.2; CalabiYauCat.mem_equivalenceClass_of_isEquivalence F.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-cells of the bigroupoid between two 1-cells `F` and `G` are exactly the natural
isomorphisms between their underlying functors.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
def twoCellEquiv {C D : CalabiYauBigroupoid.{w, v} K} (F G : C ⟶ D) :
    (F ⟶ G) ≃ (Hom.functor F ≅ Hom.functor G) where
  toFun α :=
    { hom := α.iso.hom.hom.toNatTrans
      inv := α.iso.inv.hom.toNatTrans
      hom_inv_id := congrArg (fun t => t.hom.toNatTrans) α.iso.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.toNatTrans) α.iso.inv_hom_id }
  invFun e := ⟨PredicateSubbicategory.isoMk (PredicateSubbicategory.isoMk (InducedBicategory.isoMk
    (Cat.Hom.isoMk (C := C.as.as.cat.carrier) (D := D.as.as.cat.carrier) e)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

end CalabiYauBigroupoid

end CategoryTheory
