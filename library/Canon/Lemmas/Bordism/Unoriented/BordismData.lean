/-
The constraints of the symmetric monoidal bordism bicategory, written out.
-/
import Canon.Lemmas.Bordism.Unoriented.SymMonCompanions

/-!
# The constraints of the bordism bicategory

The associator, the unitors and the braiding of the bordism bicategory are given by cylinders read
through the canonical diffeomorphisms of disjoint unions, with the cells of the same
diffeomorphisms of bordisms as naturality 2-morphisms.  Composites and disjoint unions of such
cylinders are marked by the cylinder of the composite diffeomorphism.  Their laws are proved with
the calculus of companions, which enters only the
proofs.

## Main definitions

* `Unoriented.CobBicat.markComp`, `markSum`: 2-isomorphisms from composites and disjoint unions
  of cylinders read through diffeomorphisms to such cylinders.
* `Unoriented.CobBicat.assocEquivalence m`, `leftEquivalence m`, `rightEquivalence m`,
  `braiding m`: the four equivalence transformations.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Unoriented

noncomputable section

open Unoriented.BordismB Pseudofunctor.StrongTrans

namespace CobBicat

variable {m : ℕ}

section Marks

variable {X Y Z X' Y' : CobBicat m}

/-- A composite of two 1-morphisms which are the cylinders of `φ` and `ψ` is the cylinder of
`φ.trans ψ`. -/
def markComp {f : X ⟶ Y} {g : Y ⟶ Z} {φ : Tight X Y} {ψ : Tight Y Z} (i : f ≅ companion φ)
    (j : g ≅ companion ψ) : f ≫ g ≅ companion (φ.trans ψ) :=
  whiskerRightIso i g ≪≫ whiskerLeftIso _ j ≪≫ companionComp φ ψ

/-- A disjoint union of two 1-morphisms which are the cylinders of `φ` and `ψ` is the cylinder of
`φ.sum ψ`. -/
def markSum {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X Y} {ψ : Tight X' Y'} (i : f ≅ companion φ)
    (j : g ≅ companion ψ) : homSum f g ≅ companion (φ.sum ψ) :=
  (CobBicat.tensor m).map₂Iso
    (Iso.prod i j : (f ×ₘ g : (X, X') ⟶ (Y, Y')) ≅ (companion φ ×ₘ companion ψ)) ≪≫
    companionSum φ ψ

/-- The identity is the cylinder of the identity diffeomorphism. -/
def markId (X : CobBicat m) : 𝟙 X ≅ companion (Tight.refl X) :=
  Iso.refl _

/-- The cylinders of two inverse diffeomorphisms compose to the identity. -/
def cancelMarks {φ : Tight X Y} {ψ : Tight Y X} (h : φ.trans ψ = Tight.refl X) :
    companion φ ≫ companion ψ ≅ 𝟙 X :=
  companionComp φ ψ ≪≫ eqToIso (congrArg companion h) ≪≫ (markId X).symm

open scoped Manifold in
/-- `∅ ⊔ f ≅ f`, for the identity of the empty manifold. -/
def leftUnitCore (f : X ⟶ Y) : CoreDiffeo (homSum (𝟙 (emptyObj m)) f) f :=
  haveI : IsEmpty (BordismB.carrier (𝟙 (emptyObj m))) := isEmpty_cylinder_empty m
  Diffeomorph.emptySum (𝓡∂ (m + 1)) (BordismB.carrier f) (BordismB.carrier (𝟙 (emptyObj m))) ∞

open scoped Manifold in
/-- `f ⊔ ∅ ≅ f`, for the identity of the empty manifold. -/
def rightUnitCore (f : X ⟶ Y) : CoreDiffeo (homSum f (𝟙 (emptyObj m))) f :=
  haveI : IsEmpty (BordismB.carrier (𝟙 (emptyObj m))) := isEmpty_cylinder_empty m
  Diffeomorph.sumEmpty (𝓡∂ (m + 1)) (BordismB.carrier f) ∞

end Marks

/-! The companion calculus gives the same four transformations.  The fields which are laws are taken
from there. -/

/-- The associator from the companion calculus. -/
abbrev assocCompanion (m : ℕ) := (assocEquiv m).toEquivalence

/-- The left unitor from the companion calculus. -/
abbrev leftCompanion (m : ℕ) := (leftUnitFamily m).naturalEquiv.toEquivalence

/-- The right unitor from the companion calculus. -/
abbrev rightCompanion (m : ℕ) := (rightUnitFamily m).naturalEquiv.toEquivalence

/-- The braiding from the companion calculus. -/
abbrev braidCompanion (m : ℕ) := (braidEquiv m).toEquivalence

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The associator: the cylinders read through `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`. -/
def assocEquivalence (m : ℕ) : tensorLeftAssoc (tensor m) ≌ tensorRightAssoc (tensor m) where
  hom := ⟨fun X => companion (ClosedManifold.sumAssoc X.1.1 X.1.2 X.2),
    fun f => squareCell (sumAssocBordism f.1.1 f.1.2 f.2) (isOver_sumAssocBordism f.1.1 f.1.2 f.2),
    (assocCompanion m).hom.3, (assocCompanion m).hom.4, (assocCompanion m).hom.5⟩
  inv := ⟨fun X => companion (ClosedManifold.sumAssoc X.1.1 X.1.2 X.2).symm,
    fun f => squareCell (sumAssocBordism f.1.1 f.1.2 f.2).symm
      (isCellMap_symm (isOver_sumAssocBordism f.1.1 f.1.2 f.2)),
    (assocCompanion m).inv.3, (assocCompanion m).inv.4, (assocCompanion m).inv.5⟩
  unit := isoMk
    (fun X => (cancelMarks (ClosedManifold.sumAssoc X.1.1 X.1.2 X.2).self_trans_symm).symm)
    (assocCompanion m).unit.hom.as.naturality
  counit := isoMk (fun X => cancelMarks (ClosedManifold.sumAssoc X.1.1 X.1.2 X.2).symm_trans_self)
    (assocCompanion m).counit.hom.as.naturality
  left_triangle := (assocCompanion m).left_triangle

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The left unitor: the cylinders read through `∅ ⊔ X ≅ X`. -/
def leftEquivalence (m : ℕ) :
    (Bicategory.Prod.sectR (emptyObj m) (CobBicat m)).toPseudofunctor.comp (tensor m) ≌ .id _ where
  hom := ⟨fun X => companion (ClosedManifold.emptySum X),
    fun f => squareCell (leftUnitCore f) (isOver_emptySumBordism f),
    (leftCompanion m).hom.3, (leftCompanion m).hom.4, (leftCompanion m).hom.5⟩
  inv := ⟨fun X => companion (ClosedManifold.emptySum X).symm,
    fun f => squareCell (leftUnitCore f).symm (isCellMap_symm (isOver_emptySumBordism f)),
    (leftCompanion m).inv.3, (leftCompanion m).inv.4, (leftCompanion m).inv.5⟩
  unit := isoMk (fun X => (cancelMarks (ClosedManifold.emptySum X).self_trans_symm).symm)
    (leftCompanion m).unit.hom.as.naturality
  counit := isoMk (fun X => cancelMarks (ClosedManifold.emptySum X).symm_trans_self)
    (leftCompanion m).counit.hom.as.naturality
  left_triangle := (leftCompanion m).left_triangle

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The right unitor: the cylinders read through `X ⊔ ∅ ≅ X`. -/
def rightEquivalence (m : ℕ) :
    (Bicategory.Prod.sectL (CobBicat m) (emptyObj m)).toPseudofunctor.comp (tensor m) ≌ .id _ where
  hom := ⟨fun X => companion (ClosedManifold.sumEmpty X),
    fun f => squareCell (rightUnitCore f) (isOver_sumEmptyBordism f),
    (rightCompanion m).hom.3, (rightCompanion m).hom.4, (rightCompanion m).hom.5⟩
  inv := ⟨fun X => companion (ClosedManifold.sumEmpty X).symm,
    fun f => squareCell (rightUnitCore f).symm (isCellMap_symm (isOver_sumEmptyBordism f)),
    (rightCompanion m).inv.3, (rightCompanion m).inv.4, (rightCompanion m).inv.5⟩
  unit := isoMk (fun X => (cancelMarks (ClosedManifold.sumEmpty X).self_trans_symm).symm)
    (rightCompanion m).unit.hom.as.naturality
  counit := isoMk (fun X => cancelMarks (ClosedManifold.sumEmpty X).symm_trans_self)
    (rightCompanion m).counit.hom.as.naturality
  left_triangle := (rightCompanion m).left_triangle

/-- The tensor product and the associator. -/
abbrev tensorAssociator (m : ℕ) : TensorAssociator (CobBicat m) :=
  ⟨CobBicat.tensor m, assocEquivalence m⟩

/-- The empty manifold and the unitors. -/
abbrev tensorUnit (m : ℕ) : TensorUnit (tensorAssociator m) :=
  ⟨emptyObj m, leftEquivalence m, rightEquivalence m⟩

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The braiding: the cylinders read through `X ⊔ Y ≅ Y ⊔ X`. -/
def braiding (m : ℕ) : Braiding (tensorAssociator m) where
  hom := ⟨fun X => companion (ClosedManifold.sumComm X.1 X.2),
    fun f => squareCell (sumCommBordism f.1 f.2) (isOver_sumCommBordism f.1 f.2),
    (braidCompanion m).hom.3, (braidCompanion m).hom.4, (braidCompanion m).hom.5⟩
  inv := ⟨fun X => companion (ClosedManifold.sumComm X.1 X.2).symm,
    fun f => squareCell (sumCommBordism f.1 f.2).symm
      (isCellMap_symm (isOver_sumCommBordism f.1 f.2)),
    (braidCompanion m).inv.3, (braidCompanion m).inv.4, (braidCompanion m).inv.5⟩
  unit := isoMk (fun X => (cancelMarks (ClosedManifold.sumComm X.1 X.2).self_trans_symm).symm)
    (braidCompanion m).unit.hom.as.naturality
  counit := isoMk (fun X => cancelMarks (ClosedManifold.sumComm X.1 X.2).symm_trans_self)
    (braidCompanion m).counit.hom.as.naturality
  left_triangle := (braidCompanion m).left_triangle

end CobBicat

end

end Unoriented
