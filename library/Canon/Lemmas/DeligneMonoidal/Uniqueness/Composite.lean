/-
The comparison of two Deligne products there and back.
-/
import Canon.Lemmas.DeligneMonoidal.Uniqueness.Homomorphism

/-!
# The comparison of two Deligne products there and back

The comparison of a Deligne symmetric monoidal structure `V` with another one, followed by the
comparison back, is a symmetric monoidal homomorphism from `V` to itself.  Its cells are pastings of
those of the two comparisons, so they respect the identifications of pure tensors.

## Main definitions

* `Uniqueness.backHom V V'`: the comparison of the products there and back.
* `Uniqueness.backAssoc`, `Uniqueness.backLeft`, `Uniqueness.backRight`, `Uniqueness.backBraid`: its
  associativity, unit and braiding cells.
-/

universe w v u

open CategoryTheory Bicategory TensorComparison SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat.Uniqueness

set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

variable {k : Type w} [Field k] (V V' : DeligneSymMonBicat.{w, v, u} k)
  {A B C : FinSemisimpleLinCat.{w, v, u} k}

variable (k) in
/-- The composite of the identity with itself. -/
abbrev idComp : FinSemisimpleLinCat.{w, v, u} k ⥤ᵖ FinSemisimpleLinCat.{w, v, u} k :=
  (Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k)).comp
    (Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k))

/-- The naturality of the comparison of the products there and back. -/
noncomputable def backNat {A' B' : FinSemisimpleLinCat.{w, v, u} k} (F : A ⟶ A') (G : B ⟶ B') :
    V.monoidal.tensorHom F G ≫ compare V V' A' B' ≫ compare V' V A' B' ≅
      (compare V V' A B ≫ compare V' V A B) ≫ V.monoidal.tensorHom F G :=
  pasteNat (compareNat V V' F G) ((Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k)).mapSquare
    (p := V'.monoidal.tensorHom F G) (x' := compare V' V A' B') (x := compare V' V A B)
    (q := V.monoidal.tensorHom F G) (compareNat V' V F G))

/-- The comparison of the products there and back. -/
noncomputable def backHom : ((idComp k).prod (idComp k)).comp V.monoidal.tensor ⟶
    V.monoidal.tensor.comp (idComp k) where
  app p := compare V V' p.1 p.2 ≫ compare V' V p.1 p.2
  naturality f := backNat V V' f.1 f.2
  naturality_naturality := (compChi (chi V V') (chi V' V)).hom.naturality_naturality
  naturality_id := (compChi (chi V V') (chi V' V)).hom.naturality_id
  naturality_comp := (compChi (chi V V') (chi V' V)).hom.naturality_comp

variable (A B C) in
/-- The associativity cell of the comparison there and back. -/
noncomputable def backAssoc :
    V.monoidal.tensorHom (compare V V' A B ≫ compare V' V A B) (𝟙 C) ≫
        (compare V V' (V.monoidal.tensorObj A B) C ≫ compare V' V (V.monoidal.tensorObj A B) C) ≫
          V.monoidal.assocApp A B C ≅
      V.monoidal.assocApp A B C ≫
        V.monoidal.tensorHom (𝟙 A) (compare V V' B C ≫ compare V' V B C) ≫
          compare V V' A (V.monoidal.tensorObj B C) ≫ compare V' V A (V.monoidal.tensorObj B C) :=
  compOmega (chi V V') (chi V' V) (assocCell V V') (assocCell V' V) A B C

instance canonical_backAssoc (x : A) (y : B) (z : C) :
    IsCanonical (V.box.pure (V.box.pure x y) z) (backAssoc V V' A B C).hom := by
  delta backAssoc compOmega chiApp chi Equivalence.mkOfAdjointifyCounit chiHom chiSource chiTarget
    Pseudofunctor.mapComp₃ Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id Prefunctor.id
    Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso Functor.mapIso
    PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

variable (A) in
/-- The left unit cell of the comparison there and back. -/
noncomputable def backLeft : V.monoidal.tensorUnit.lApp A ≅
    V.monoidal.tensorHom (compareUnit V V' ≫ compareUnit V' V) (𝟙 A) ≫
      (compare V V' V.monoidal.tensorUnit.unit A ≫ compare V' V V.monoidal.tensorUnit.unit A) ≫
        V.monoidal.tensorUnit.lApp A :=
  compGamma (U := V.monoidal.tensorUnit) (U' := V'.monoidal.tensorUnit)
    (U'' := V.monoidal.tensorUnit) (ιH := iota V V') (ιK := iota V' V) (chi V V') (chi V' V)
    (leftCell V V') (leftCell V' V) A

instance canonical_backLeft (x : A) :
    IsCanonical (V.box.pure V.unitObj x) (backLeft V V' A).hom := by
  delta backLeft compGamma chiApp chi iota Equivalence.mkOfAdjointifyCounit chiHom chiSource
    chiTarget Pseudofunctor.mapComp₃ Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
    Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

variable (A) in
/-- The right unit cell of the comparison there and back. -/
noncomputable def backRight :
    V.monoidal.tensorHom (𝟙 A) (compareUnit V V' ≫ compareUnit V' V) ≫
        (compare V V' A V.monoidal.tensorUnit.unit ≫ compare V' V A V.monoidal.tensorUnit.unit) ≫
          V.monoidal.tensorUnit.rApp A ≅
      V.monoidal.tensorUnit.rApp A :=
  compDelta (U := V.monoidal.tensorUnit) (U' := V'.monoidal.tensorUnit)
    (U'' := V.monoidal.tensorUnit) (ιH := iota V V') (ιK := iota V' V) (chi V V') (chi V' V)
    (rightCell V V') (rightCell V' V) A

instance canonical_backRight (x : A) :
    IsCanonical (V.box.pure x V.unitObj) (backRight V V' A).hom := by
  delta backRight compDelta chiApp chi iota Equivalence.mkOfAdjointifyCounit chiHom chiSource
    chiTarget Pseudofunctor.mapComp₃ Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
    Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

variable (A B) in
/-- The braiding cell of the comparison there and back. -/
noncomputable def backBraid :
    V.symmetric.braiding.bApp A B ≫ compare V V' B A ≫ compare V' V B A ≅
      (compare V V' A B ≫ compare V' V A B) ≫ V.symmetric.braiding.bApp A B :=
  compBraidCell (chi V V') (chi V' V) (braidCell V V') (braidCell V' V) A B

instance canonical_backBraid (x : A) (y : B) :
    IsCanonical (V.box.pure x y) (backBraid V V' A B).hom := by
  delta backBraid compBraidCell chiApp chi Equivalence.mkOfAdjointifyCounit chiHom chiSource
    chiTarget Pseudofunctor.mapSquare Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
    Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

end CategoryTheory.FinSemisimpleLinCat.Uniqueness
