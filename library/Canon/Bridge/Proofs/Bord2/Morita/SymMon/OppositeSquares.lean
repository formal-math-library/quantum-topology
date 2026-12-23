/-
The structure squares of the monoidal Morita bicategory, on named generators.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.OppositeNames

/-!
# Opposites of the structure squares

The squares of the associator, the unitors, the braiding and the tensorators of `Canon.Alg2`, and
their tensor products, act on the named generators of the opposite bimodules by regrouping.
-/

universe u

open CategoryTheory Bicategory MulOpposite CategoryTheory.Prod
open scoped TensorProduct
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

open _root_.Morita.Alg2 (Names NameMap NameIso)

variable {k : Type u} [CommRing k] {A A' A'' B B' B'' C C' : Alg2 k}

instance nameMapOpAssociatorSquare (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') [Names (opBim f)]
    [Names (opBim g)] [Names (opBim h)] :
    NameMap (opBimMap (Alg2.associatorSquare f g h).hom) where
  map x := (PUnit.unit, (x.1.1.1, (x.1.1.2, x.1.2)))
  map_gen _ := congrArg (opElt _) (Alg2.app_associatorSquare f g h _ _ _)

instance nameMapOpLeftUnitorSquare (f : A ⟶ A') [Names (opBim f)] :
    NameMap (opBimMap (Alg2.leftUnitorSquare f).hom) where
  map x := (PUnit.unit, x.1.2)
  map_gen _ := congrArg (opElt _) ((Alg2.app_leftUnitorSquare f (1 : k) _).trans
    (congrArg (fun z => Alg2.cmk _ f z _) (one_smul k _)))

instance nameMapOpRightUnitorSquare (f : A ⟶ A') [Names (opBim f)] :
    NameMap (opBimMap (Alg2.rightUnitorSquare f).hom) where
  map x := (PUnit.unit, (x.1, PUnit.unit))
  map_gen _ := congrArg (opElt _) (Alg2.app_rightUnitorSquare f _)

instance nameMapOpBraidingSquare (f : A ⟶ A') (g : B ⟶ B') [Names (opBim f)]
    [Names (opBim g)] : NameMap (opBimMap (Alg2.braidingSquare f g).hom) where
  map x := (PUnit.unit, (x.1.2, x.1.1))
  map_gen _ := congrArg (opElt _) (Alg2.app_braidingSquare f g _ _)

instance nameMapOpInterchangeInv (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'')
    [Names (opBim f)] [Names (opBim f')] [Names (opBim g)] [Names (opBim g')] :
    NameMap (opBimMap (Alg2.interchange f f' g g').inv) where
  map x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  map_gen _ := congrArg (opElt _) (Alg2.app_interchange_inv _ _ _ _ _ _ _ _)

instance nameMapOpTensorMapId (A B : Alg2 k) :
    NameMap (opBimMap (Alg2.tensorIdIso (A := A) (A' := B)).hom) where
  map _ := PUnit.unit
  map_gen _ := rfl

instance nameMapOpTensorMap₂ {f f₁ : A ⟶ A'} {g g₁ : B ⟶ B'} [Names (opBim f)] [Names (opBim f₁)]
    [Names (opBim g)] [Names (opBim g₁)] (η : f ⟶ f₁) (θ : g ⟶ g₁) [NameMap (opBimMap η)]
    [NameMap (opBimMap θ)] : NameMap (opBimMap (Alg2.tensorMap η θ)) where
  map x := (NameMap.map (opBimMap η) x.1, NameMap.map (opBimMap θ) x.2)
  map_gen x := congrArg₂ (fun y z => opElt _ (Alg2.tmk f₁ g₁ ((opElt f₁).symm y) ((opElt g₁).symm z)))
    (NameMap.map_gen (f := opBimMap η) x.1) (NameMap.map_gen (f := opBimMap θ) x.2)

/-- A 2-cell on the names given by all elements. -/
@[reducible]
def nameMapAll {f g : A ⟶ B} [Names (opBim f)] (φ : f ⟶ g) :
    letI := Names.all (opBim g)
    NameMap (opBimMap φ) :=
  letI := Names.all (opBim g)
  ⟨fun i => opBimMap φ (Names.gen i), fun _ => rfl⟩

end Canon.Bridge
