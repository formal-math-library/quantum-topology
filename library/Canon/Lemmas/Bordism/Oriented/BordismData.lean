/-
The constraints of the symmetric monoidal oriented bordism bicategory, written out.
-/
import Canon.Lemmas.Bordism.Oriented.SymmetricCompanions

/-!
# The constraints of the oriented bordism bicategory

The associator, the unitors and the braiding of the bordism bicategory are given by cylinders read
through the canonical diffeomorphisms of disjoint unions, with the cells of the same
diffeomorphisms of bordisms as naturality 2-morphisms.  The modifications between them compare
composites and disjoint unions of such cylinders through the cylinder of the composite
diffeomorphism.  Their laws are proved with the calculus of companions, which enters only the
proofs.

## Main definitions

* `Oriented.CobBicat.markComp`, `markSum`, `compareMarks`: 2-isomorphisms between composites
  and disjoint unions of cylinders read through diffeomorphisms.
* `Oriented.CobBicat.assocEquivalence m`, `leftEquivalence m`, `rightEquivalence m`, `braiding m`:
  the four
  equivalence transformations.
* `Oriented.CobBicat.pentagonator m`, `twoUnitors m`, `hexagonators m`, `syllepsis m`: the
  modifications.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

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

/-- Two 1-morphisms which are cylinders of equal diffeomorphisms are isomorphic. -/
def compareMarks {f g : X ⟶ Y} {φ ψ : Tight X Y} (i : f ≅ companion φ) (j : g ≅ companion ψ)
    (h : φ = ψ) : f ≅ g :=
  i ≪≫ eqToIso (congrArg companion h) ≪≫ j.symm

/-- The cylinders of two inverse diffeomorphisms compose to the identity. -/
def cancelMarks {φ : Tight X Y} {ψ : Tight Y X} (h : φ.trans ψ = Tight.refl X) :
    companion φ ≫ companion ψ ≅ 𝟙 X :=
  companionComp φ ψ ≪≫ eqToIso (congrArg companion h) ≪≫ (markId X).symm

theorem Tight.trans_symm (φ : Tight X Y) : φ.trans φ.symm = Tight.refl X :=
  ClosedOrientedManifold.OrientedDiffeo.ext φ.1.symm_apply_apply

theorem Tight.symm_trans (φ : Tight X Y) : Tight.trans φ.symm φ = Tight.refl Y :=
  ClosedOrientedManifold.OrientedDiffeo.ext φ.1.apply_symm_apply

end Marks

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The associator: the cylinders read through `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`. -/
def assocEquivalence (m : ℕ) : Bicategory.Equivalence (tensorLeftAssoc (CobBicat.tensor m))
    (tensorRightAssoc (CobBicat.tensor m)) where
  hom :=
    { app := fun X => companion (Tight.sumAssoc X.1.1 X.1.2 X.2)
      naturality := fun {X Y} f => squareCell (sumAssocBordism f.1.1 f.1.2 f.2)
        (isOver_sumAssocBordism f.1.1 f.1.2 f.2)
      naturality_naturality := (assocEquiv m).hom.toStrongTrans.naturality_naturality
      naturality_id := (assocEquiv m).hom.toStrongTrans.naturality_id
      naturality_comp := (assocEquiv m).hom.toStrongTrans.naturality_comp }
  inv :=
    { app := fun X => companion (Tight.sumAssoc X.1.1 X.1.2 X.2).symm
      naturality := fun {X Y} f => squareCell (sumAssocBordism f.1.1 f.1.2 f.2).symm
        (isCellMap_symm (isOver_sumAssocBordism f.1.1 f.1.2 f.2))
      naturality_naturality := (assocEquiv m).inv.toStrongTrans.naturality_naturality
      naturality_id := (assocEquiv m).inv.toStrongTrans.naturality_id
      naturality_comp := (assocEquiv m).inv.toStrongTrans.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X => (cancelMarks (Tight.trans_symm (Tight.sumAssoc X.1.1 X.1.2 X.2))).symm)
    (fun f => (assocEquiv m).toEquivalence.unit.hom.as.naturality f)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X => cancelMarks (Tight.symm_trans (Tight.sumAssoc X.1.1 X.1.2 X.2)))
    (fun f => (assocEquiv m).toEquivalence.counit.hom.as.naturality f)
  left_triangle := by
    ext X
    exact congrArg (fun i => i.hom.as.app X) (assocEquiv m).toEquivalence.left_triangle

section Empty

open scoped Manifold

variable {X Y : CobBicat m}

/-- The identity of the empty manifold has no points. -/
theorem isEmpty_id_emptyObj (m : ℕ) : IsEmpty (BordismB.carrier (𝟙 (emptyObj m))) :=
  isEmpty_cylinder_empty m

/-- The disjoint union of the identity of the empty manifold and a bordism `f` is `f`. -/
def emptyHomSum (f : X ⟶ Y) : CoreDiffeo (homSum (𝟙 (emptyObj m)) f) f :=
  haveI := isEmpty_id_emptyObj m
  Diffeomorph.emptySum (𝓡∂ (m + 1)) (BordismB.carrier f) (BordismB.carrier (𝟙 (emptyObj m))) ∞

/-- The disjoint union of a bordism `f` and the identity of the empty manifold is `f`. -/
def homSumEmpty (f : X ⟶ Y) : CoreDiffeo (homSum f (𝟙 (emptyObj m))) f :=
  haveI := isEmpty_id_emptyObj m
  Diffeomorph.sumEmpty (𝓡∂ (m + 1)) (BordismB.carrier f) ∞

theorem isOver_emptyHomSum (f : X ⟶ Y) :
    BordismB.IsOver (Tight.emptySum X).1 (Tight.emptySum Y).1 (emptyHomSum f) :=
  isOver_emptySumBordism f

theorem isOver_homSumEmpty (f : X ⟶ Y) :
    BordismB.IsOver (Tight.sumEmpty X).1 (Tight.sumEmpty Y).1 (homSumEmpty f) :=
  isOver_sumEmptyBordism f

end Empty

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The left unitor: the cylinders read through `∅ ⊔ X ≅ X`. -/
def leftEquivalence (m : ℕ) : Bicategory.Equivalence
    ((Bicategory.Prod.sectR (emptyObj m) (CobBicat m)).toPseudofunctor.comp (CobBicat.tensor m))
    (Pseudofunctor.id (CobBicat m)) where
  hom :=
    { app := fun X => companion (Tight.emptySum X)
      naturality := fun {X Y} f => squareCell (emptyHomSum f) (isOver_emptyHomSum f)
      naturality_naturality := (leftUnitFamily
          m).naturalEquiv.hom.toStrongTrans.naturality_naturality
      naturality_id := (leftUnitFamily m).naturalEquiv.hom.toStrongTrans.naturality_id
      naturality_comp := (leftUnitFamily m).naturalEquiv.hom.toStrongTrans.naturality_comp }
  inv :=
    { app := fun X => companion (Tight.emptySum X).symm
      naturality := fun {X Y} f => squareCell (emptyHomSum f).symm
        (isCellMap_symm (isOver_emptyHomSum f))
      naturality_naturality := (leftUnitFamily
          m).naturalEquiv.inv.toStrongTrans.naturality_naturality
      naturality_id := (leftUnitFamily m).naturalEquiv.inv.toStrongTrans.naturality_id
      naturality_comp := (leftUnitFamily m).naturalEquiv.inv.toStrongTrans.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X => (cancelMarks (Tight.trans_symm (Tight.emptySum X))).symm)
    ((leftUnitFamily m).naturalEquiv.toEquivalence.unit.hom.as.naturality)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X => cancelMarks (Tight.symm_trans (Tight.emptySum X)))
    ((leftUnitFamily m).naturalEquiv.toEquivalence.counit.hom.as.naturality)
  left_triangle := by
    ext X
    exact congrArg (fun i => i.hom.as.app X) (leftUnitFamily
        m).naturalEquiv.toEquivalence.left_triangle

set_option maxHeartbeats 1000000 in
-- comparing the transformations with those of the companion calculus unfolds both
/-- The right unitor: the cylinders read through `X ⊔ ∅ ≅ X`. -/
def rightEquivalence (m : ℕ) : Bicategory.Equivalence
    ((Bicategory.Prod.sectL (CobBicat m) (emptyObj m)).toPseudofunctor.comp (CobBicat.tensor m))
    (Pseudofunctor.id (CobBicat m)) where
  hom :=
    { app := fun X => companion (Tight.sumEmpty X)
      naturality := fun {X Y} f => squareCell (homSumEmpty f) (isOver_homSumEmpty f)
      naturality_naturality :=
        (rightUnitFamily m).naturalEquiv.hom.toStrongTrans.naturality_naturality
      naturality_id := (rightUnitFamily m).naturalEquiv.hom.toStrongTrans.naturality_id
      naturality_comp := (rightUnitFamily m).naturalEquiv.hom.toStrongTrans.naturality_comp }
  inv :=
    { app := fun X => companion (Tight.sumEmpty X).symm
      naturality := fun {X Y} f => squareCell (homSumEmpty f).symm
        (isCellMap_symm (isOver_homSumEmpty f))
      naturality_naturality :=
        (rightUnitFamily m).naturalEquiv.inv.toStrongTrans.naturality_naturality
      naturality_id := (rightUnitFamily m).naturalEquiv.inv.toStrongTrans.naturality_id
      naturality_comp := (rightUnitFamily m).naturalEquiv.inv.toStrongTrans.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X => (cancelMarks (Tight.trans_symm (Tight.sumEmpty X))).symm)
    ((rightUnitFamily m).naturalEquiv.toEquivalence.unit.hom.as.naturality)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X => cancelMarks (Tight.symm_trans (Tight.sumEmpty X)))
    ((rightUnitFamily m).naturalEquiv.toEquivalence.counit.hom.as.naturality)
  left_triangle := by
    ext X
    exact congrArg (fun i => i.hom.as.app X) (rightUnitFamily
        m).naturalEquiv.toEquivalence.left_triangle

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
  hom :=
    { app := fun X => companion (Tight.sumComm X.1 X.2)
      naturality := fun {X Y} f => squareCell (sumCommBordism f.1 f.2)
        (isOver_sumCommBordism f.1 f.2)
      naturality_naturality := (braidEquiv m).hom.toStrongTrans.naturality_naturality
      naturality_id := (braidEquiv m).hom.toStrongTrans.naturality_id
      naturality_comp := (braidEquiv m).hom.toStrongTrans.naturality_comp }
  inv :=
    { app := fun X => companion (Tight.sumComm X.1 X.2).symm
      naturality := fun {X Y} f => squareCell (sumCommBordism f.1 f.2).symm
        (isCellMap_symm (isOver_sumCommBordism f.1 f.2))
      naturality_naturality := (braidEquiv m).inv.toStrongTrans.naturality_naturality
      naturality_id := (braidEquiv m).inv.toStrongTrans.naturality_id
      naturality_comp := (braidEquiv m).inv.toStrongTrans.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X => (cancelMarks (Tight.trans_symm (Tight.sumComm X.1 X.2))).symm)
    (fun f => (braidEquiv m).toEquivalence.unit.hom.as.naturality f)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X => cancelMarks (Tight.symm_trans (Tight.sumComm X.1 X.2)))
    (fun f => (braidEquiv m).toEquivalence.counit.hom.as.naturality f)
  left_triangle := by
    ext X
    exact congrArg (fun i => i.hom.as.app X) (braidEquiv m).toEquivalence.left_triangle

set_option maxHeartbeats 1000000 in
-- comparing the laws with those of the companion calculus unfolds both
/-- The pentagonator compares the cylinders of the two composite regroupings of four summands. -/
def pentagonator (m : ℕ) : Pentagonator (tensorAssociator m) where
  app A B C D := compareMarks
    (markComp (markSum (Iso.refl (companion (Tight.sumAssoc A B C))) (markId D))
      (markComp (Iso.refl (companion (Tight.sumAssoc A (B.sum C) D)))
        (markSum (markId A) (Iso.refl (companion (Tight.sumAssoc B C D))))))
    (markComp (Iso.refl (companion (Tight.sumAssoc (A.sum B) C D)))
      (Iso.refl (companion (Tight.sumAssoc A B (C.sum D)))))
    ((monoidalCompanions m).pentagon_app A B C D)
  naturality {A B C D A' B' C' D'} f g h k := by
    with_unfolding_all
      exact @Pentagonator.naturality _ _ _ (monoidalCompanions m).pentagonator
        A B C D A' B' C' D' f g h k

set_option maxHeartbeats 1000000 in
-- comparing the laws with those of the companion calculus unfolds both
/-- The 2-unitors compare the cylinders of the two ways to remove an empty summand. -/
def twoUnitors (m : ℕ) : TwoUnitors (tensorUnit m) where
  lambda A B := (compareMarks
    (markComp (Iso.refl (companion (Tight.sumAssoc (emptyObj m) A B)))
      (Iso.refl (companion (Tight.emptySum (A.sum B)))))
    (markSum (Iso.refl (companion (Tight.emptySum A))) (markId B))
    ((monoidalCompanions m).left_triangle_app A B)).symm
  lambda_naturality {A B A' B'} f g := by
    with_unfolding_all
      exact @TwoUnitors.lambda_naturality _ _ _ _ (monoidalCompanions m).twoUnitors A B A' B' f g
  mu A B := (compareMarks
    (markComp (Iso.refl (companion (Tight.sumAssoc A (emptyObj m) B)))
      (markSum (markId A) (Iso.refl (companion (Tight.emptySum B)))))
    (markSum (Iso.refl (companion (Tight.sumEmpty A))) (markId B))
    ((monoidalCompanions m).middle_triangle_app A B)).symm
  mu_naturality {A B A' B'} f g := by
    with_unfolding_all
      exact @TwoUnitors.mu_naturality _ _ _ _ (monoidalCompanions m).twoUnitors A B A' B' f g
  rho A B := (compareMarks
    (markComp (Iso.refl (companion (Tight.sumAssoc A B (emptyObj m))))
      (markSum (markId A) (Iso.refl (companion (Tight.sumEmpty B)))))
    (Iso.refl (companion (Tight.sumEmpty (A.sum B))))
    ((monoidalCompanions m).right_triangle_app A B)).symm
  rho_naturality {A B A' B'} f g := by
    with_unfolding_all
      exact @TwoUnitors.rho_naturality _ _ _ _ (monoidalCompanions m).twoUnitors A B A' B' f g

set_option maxHeartbeats 1000000 in
-- comparing the laws with those of the companion calculus unfolds both
/-- The hexagonators compare the cylinders of the two sides of each hexagon. -/
def hexagonators (m : ℕ) : Hexagonators (braiding m) where
  hexR A B C := compareMarks
    (markComp (Iso.refl (companion (Tight.sumAssoc A B C)))
      (markComp (Iso.refl (companion (Tight.sumComm A (B.sum C))))
        (Iso.refl (companion (Tight.sumAssoc B C A)))))
    (markComp (markSum (Iso.refl (companion (Tight.sumComm A B))) (markId C))
      (markComp (Iso.refl (companion (Tight.sumAssoc B A C)))
        (markSum (markId B) (Iso.refl (companion (Tight.sumComm A C))))))
    ((symMonCompanions m).hexR_app A B C)
  hexR_naturality {A B C A' B' C'} f g h := by
    with_unfolding_all
      exact @Hexagonators.hexR_naturality _ _ _ _ (symMonCompanions m).hexagonators
        A B C A' B' C' f g h
  hexS A B C := compareMarks
    (markComp (Iso.refl (companion (Tight.sumAssoc A B C).symm))
      (markComp (Iso.refl (companion (Tight.sumComm (A.sum B) C)))
        (Iso.refl (companion (Tight.sumAssoc C A B).symm))))
    (markComp (markSum (markId A) (Iso.refl (companion (Tight.sumComm B C))))
      (markComp (Iso.refl (companion (Tight.sumAssoc A C B).symm))
        (markSum (Iso.refl (companion (Tight.sumComm A C))) (markId B))))
    ((symMonCompanions m).hexS_app A B C)
  hexS_naturality {A B C A' B' C'} f g h := by
    with_unfolding_all
      exact @Hexagonators.hexS_naturality _ _ _ _ (symMonCompanions m).hexagonators
        A B C A' B' C' f g h

set_option maxHeartbeats 1000000 in
-- comparing the laws with those of the companion calculus unfolds both
/-- The syllepsis compares the cylinder of an exchange with that of the inverse exchange. -/
def syllepsis (m : ℕ) : Syllepsis (braiding m) where
  app A B := compareMarks (Iso.refl (companion (Tight.sumComm A B)))
    (Iso.refl (companion (Tight.sumComm B A).symm)) ((symMonCompanions m).symm_app A B)
  naturality {A B A' B'} f g := by
    with_unfolding_all
      exact @Syllepsis.naturality _ _ _ _ (symMonCompanions m).syllepsis
        A B A' B' f g

set_option maxHeartbeats 1000000 in
-- comparing the laws with those of the companion calculus unfolds both
/-- The 2-unitors satisfy the unit laws (SM2). -/
instance (m : ℕ) : Supplements.MonoidalUnitLaws (twoUnitors m) (twoUnitors m) (pentagonator m) :=
  ⟨rfl, by with_unfolding_all exact (monoidalCompanions m).toMonoidalBicategory.unitPrism₂,
    by with_unfolding_all exact (monoidalCompanions m).toMonoidalBicategory.unitPrism₃⟩

end CobBicat

end

end Oriented
