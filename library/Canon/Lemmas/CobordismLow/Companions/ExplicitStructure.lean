import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.CobordismLow.Companions.Comparisons
import Canon.Lemmas.CobordismLow.Companions.Laws

/-!
# The symmetric monoidal structure of framed bordisms in explicit form

The associator, the unitors and the braiding are the arcs over the canonical bijections of
disjoint unions, natural by the cells that move the positions of bordisms along them. The
pentagonator, the 2-unitors, the hexagonators and the syllepsis are the comparisons of the arcs
over the two sides of the coherence equations of these bijections.

Only the data are written out here: 1-cells are arcs and 2-cells are `coreCell` or
`arcsComparison`, with no reference to companions. The laws are proved once, for the companion
system `FramedPoints.symMonCompanions`, from equations of bijections and of maps of positions.
Its equivalences agree with those here by definition, and its modifications by the uniqueness of
comparisons of arcs (`comparison_eq_arcsComparison`); the laws pass along these equalities.

## Main definitions

* `CobordismLow.FramedPoints.monoidalStructure`: the monoidal structure.
* `CobordismLow.FramedPoints.syllepticStructure`: the braiding and the syllepsis.

## Main results

* `CobordismLow.FramedPoints.symmetric_syllepsis`: the syllepsis is symmetric.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CobordismLow

namespace FramedPoints

open FramedTwoCell FramedSurface
open FramedBordism (SquareCore IsArcsOver isArcsOver_arcs isArcsOver_id isArcsOver_arcs_disjUnion_id
  isArcsOver_id_disjUnion_arcs)

/-- The arcs over inverse bijections compose to the identity. -/
def arcsCancel {X Y : FramedPoints} (φ : X.Bijection Y) (ψ : Y.Bijection X)
    (h : φ.trans ψ = Bijection.refl X) : arcsHom φ ≫ arcsHom ψ ≅ 𝟙 X :=
  compCell φ ψ ≪≫ eqToIso (congrArg arcsHom h) ≪≫ (unitCell X).symm

/-- The associator: arcs over the rebracketings, with the cells that rebracket bordisms. -/
def associatorEquiv :
    Bicategory.Equivalence (tensorLeftAssoc tensorFunctor)
      (tensorRightAssoc tensorFunctor) where
  hom :=
    { app := fun X ↦ arcsHom (Bijection.assoc X.1.1 X.1.2 X.2)
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint assocPoint))
        (symMonCompanions.assoc.hom.isOver _)
      naturality_naturality := symMonCompanions.assoc.hom.naturality₂
      naturality_id := symMonCompanions.assoc.hom.naturality_id
      naturality_comp := symMonCompanions.assoc.hom.naturality_comp }
  inv :=
    { app := fun X ↦ arcsHom (Bijection.assoc X.1.1 X.1.2 X.2).symm
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint assocInvPoint))
        (symMonCompanions.assoc.inv.isOver _)
      naturality_naturality := symMonCompanions.assoc.inv.naturality₂
      naturality_id := symMonCompanions.assoc.inv.naturality_id
      naturality_comp := symMonCompanions.assoc.inv.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ (arcsCancel _ _ (Bijection.trans_symm (Bijection.assoc X.1.1 X.1.2 X.2))).symm)
    symMonCompanions.assoc.toEquivalence.unit.hom.as.naturality
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ arcsCancel _ _ (Bijection.symm_trans (Bijection.assoc X.1.1 X.1.2 X.2)))
    symMonCompanions.assoc.toEquivalence.counit.hom.as.naturality
  left_triangle := symMonCompanions.assoc.toEquivalence.left_triangle

/-- The left unitor: arcs over the removals of an empty first summand. -/
def leftUnitorEquiv :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectR FramedPoints.empty FramedPoints).toPseudofunctor.comp tensorFunctor)
      (Pseudofunctor.id FramedPoints) where
  hom :=
    { app := fun X ↦ arcsHom (Bijection.leftUnit X)
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint unshiftCoords))
        (symMonCompanions.left.hom.isOver _)
      naturality_naturality := symMonCompanions.left.hom.naturality₂
      naturality_id := symMonCompanions.left.hom.naturality_id
      naturality_comp := symMonCompanions.left.hom.naturality_comp }
  inv :=
    { app := fun X ↦ arcsHom (Bijection.leftUnit X).symm
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint (pointTag 1)))
        (symMonCompanions.left.inv.isOver _)
      naturality_naturality := symMonCompanions.left.inv.naturality₂
      naturality_id := symMonCompanions.left.inv.naturality_id
      naturality_comp := symMonCompanions.left.inv.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ (arcsCancel _ _ (Bijection.trans_symm (Bijection.leftUnit X))).symm)
    symMonCompanions.left.toEquivalence.unit.hom.as.naturality
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ arcsCancel _ _ (Bijection.symm_trans (Bijection.leftUnit X)))
    symMonCompanions.left.toEquivalence.counit.hom.as.naturality
  left_triangle := symMonCompanions.left.toEquivalence.left_triangle

/-- The right unitor: arcs over the removals of an empty second summand. -/
def rightUnitorEquiv :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectL FramedPoints FramedPoints.empty).toPseudofunctor.comp tensorFunctor)
      (Pseudofunctor.id FramedPoints) where
  hom :=
    { app := fun X ↦ arcsHom (Bijection.rightUnit X)
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint unshiftCoords))
        (symMonCompanions.right.hom.isOver _)
      naturality_naturality := symMonCompanions.right.hom.naturality₂
      naturality_id := symMonCompanions.right.hom.naturality_id
      naturality_comp := symMonCompanions.right.hom.naturality_comp }
  inv :=
    { app := fun X ↦ arcsHom (Bijection.rightUnit X).symm
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint (pointTag 0)))
        (symMonCompanions.right.inv.isOver _)
      naturality_naturality := symMonCompanions.right.inv.naturality₂
      naturality_id := symMonCompanions.right.inv.naturality_id
      naturality_comp := symMonCompanions.right.inv.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ (arcsCancel _ _ (Bijection.trans_symm (Bijection.rightUnit X))).symm)
    symMonCompanions.right.toEquivalence.unit.hom.as.naturality
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ arcsCancel _ _ (Bijection.symm_trans (Bijection.rightUnit X)))
    symMonCompanions.right.toEquivalence.counit.hom.as.naturality
  left_triangle := symMonCompanions.right.toEquivalence.left_triangle

/-- The braiding: arcs over the exchanges, with the cells that exchange bordisms. -/
def braidingEquiv :
    Bicategory.Equivalence (tensorFunctor)
      ((Bicategory.Prod.swap FramedPoints FramedPoints).toPseudofunctor.comp
      tensorFunctor) where
  hom :=
    { app := fun X ↦ arcsHom (Bijection.braid X.1 X.2)
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint braidPoint))
        (symMonCompanions.braid.hom.isOver _)
      naturality_naturality := symMonCompanions.braid.hom.naturality₂
      naturality_id := symMonCompanions.braid.hom.naturality_id
      naturality_comp := symMonCompanions.braid.hom.naturality_comp }
  inv :=
    { app := fun X ↦ arcsHom (Bijection.braid X.1 X.2).symm
      naturality := fun _ ↦ coreCell _ _ (SquareCore.ofMap (movePoint braidPoint))
        (symMonCompanions.braid.inv.isOver _)
      naturality_naturality := symMonCompanions.braid.inv.naturality₂
      naturality_id := symMonCompanions.braid.inv.naturality_id
      naturality_comp := symMonCompanions.braid.inv.naturality_comp }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ (arcsCancel _ _ (Bijection.trans_symm (Bijection.braid X.1 X.2))).symm)
    symMonCompanions.braid.toEquivalence.unit.hom.as.naturality
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ arcsCancel _ _ (Bijection.symm_trans (Bijection.braid X.1 X.2)))
    symMonCompanions.braid.toEquivalence.counit.hom.as.naturality
  left_triangle := symMonCompanions.braid.toEquivalence.left_triangle

/-- Disjoint union with its associator. -/
abbrev framedAssociator : TensorAssociator FramedPoints := ⟨tensorFunctor, associatorEquiv⟩

/-- The empty manifold with the two unitors. -/
abbrev framedUnit : TensorUnit framedAssociator :=
  ⟨FramedPoints.empty, leftUnitorEquiv, rightUnitorEquiv⟩

/-- The braiding of disjoint union. -/
abbrev framedBraiding : Braiding framedAssociator := braidingEquiv

/-- The pentagonator at four objects: the comparison of the arcs over the two sides of the
pentagon of bijections. -/
def pentagonArcs (A B C D : FramedPoints) :
    framedAssociator.tensorHom (framedAssociator.assocApp A B C) (𝟙 D) ≫
      framedAssociator.assocApp A (framedAssociator.tensorObj B C) D ≫
      framedAssociator.tensorHom (𝟙 A) (framedAssociator.assocApp B C D) ≅
      framedAssociator.assocApp (framedAssociator.tensorObj A B) C D ≫
      framedAssociator.assocApp A B (framedAssociator.tensorObj C D) :=
  arcsComparison
    (φ := (Bijection.assoc (A.disjUnion B) C D).trans (Bijection.assoc A B (C.disjUnion D)))
    (Bijection.pentagon A B C D ▸ (isArcsOver_arcs_disjUnion_id _ _).comp
      ((isArcsOver_arcs _).comp (isArcsOver_id_disjUnion_arcs _ _)))
    ((isArcsOver_arcs _).comp (isArcsOver_arcs _))

/-- The left 2-unitor at two objects: the comparison of arcs. -/
def leftTriangleArcs (A B : FramedPoints) :
    framedAssociator.assocApp framedUnit.unit A B ≫
      framedUnit.lApp (framedAssociator.tensorObj A B) ≅
      framedAssociator.tensorHom (framedUnit.lApp A) (𝟙 B) :=
  arcsComparison (φ := (Bijection.leftUnit A).disjUnion (Bijection.refl B))
    (Bijection.left_triangle A B ▸ (isArcsOver_arcs _).comp (isArcsOver_arcs _))
    ((isArcsOver_arcs_disjUnion_id _ _))

/-- The middle 2-unitor at two objects: the comparison of arcs. -/
def middleTriangleArcs (A B : FramedPoints) :
    framedAssociator.assocApp A framedUnit.unit B ≫
      framedAssociator.tensorHom (𝟙 A) (framedUnit.lApp B) ≅
      framedAssociator.tensorHom (framedUnit.rApp A) (𝟙 B) :=
  arcsComparison (φ := (Bijection.rightUnit A).disjUnion (Bijection.refl B))
    (Bijection.triangle A B ▸ (isArcsOver_arcs _).comp (isArcsOver_id_disjUnion_arcs _ _))
    ((isArcsOver_arcs_disjUnion_id _ _))

/-- The right 2-unitor at two objects: the comparison of arcs. -/
def rightTriangleArcs (A B : FramedPoints) :
    framedAssociator.assocApp A B framedUnit.unit ≫
      framedAssociator.tensorHom (𝟙 A) (framedUnit.rApp B) ≅
      framedUnit.rApp (framedAssociator.tensorObj A B) :=
  arcsComparison (φ := Bijection.rightUnit (A.disjUnion B))
    (Bijection.right_triangle A B ▸ (isArcsOver_arcs _).comp (isArcsOver_id_disjUnion_arcs _ _))
    ((isArcsOver_arcs _))

/-- The first hexagonator at three objects: the comparison of the arcs over the two sides of the
hexagon of bijections. -/
def hexagonArcs (A B C : FramedPoints) :
    framedAssociator.assocApp A B C ≫ framedBraiding.bApp A (framedAssociator.tensorObj B C) ≫
      framedAssociator.assocApp B C A ≅
      framedAssociator.tensorHom (framedBraiding.bApp A B) (𝟙 C) ≫
      framedAssociator.assocApp B A C ≫
      framedAssociator.tensorHom (𝟙 B) (framedBraiding.bApp A C) :=
  arcsComparison (φ := (Bijection.assoc A B C).trans
      ((Bijection.braid A (B.disjUnion C)).trans (Bijection.assoc B C A)))
    ((isArcsOver_arcs _).comp ((isArcsOver_arcs _).comp (isArcsOver_arcs _)))
    ((Bijection.hexagon A B C).symm ▸ (isArcsOver_arcs_disjUnion_id _ _).comp
      ((isArcsOver_arcs _).comp (isArcsOver_id_disjUnion_arcs _ _)))

/-- The second hexagonator at three objects: the comparison of arcs. -/
def hexagonSymmArcs (A B C : FramedPoints) :
    framedAssociator.assocInvApp A B C ≫
      framedBraiding.bApp (framedAssociator.tensorObj A B) C ≫
      framedAssociator.assocInvApp C A B ≅
      framedAssociator.tensorHom (𝟙 A) (framedBraiding.bApp B C) ≫
      framedAssociator.assocInvApp A C B ≫
      framedAssociator.tensorHom (framedBraiding.bApp A C) (𝟙 B) :=
  arcsComparison (φ := (Bijection.assoc A B C).symm.trans
      ((Bijection.braid (A.disjUnion B) C).trans (Bijection.assoc C A B).symm))
    ((isArcsOver_arcs _).comp ((isArcsOver_arcs _).comp (isArcsOver_arcs _)))
    ((Bijection.hexagon_symm A B C).symm ▸ (isArcsOver_id_disjUnion_arcs _ _).comp
      ((isArcsOver_arcs _).comp (isArcsOver_arcs_disjUnion_id _ _)))

/-- The syllepsis at two objects: the exchange is its own inverse, so this is the comparison of
arcs over it. -/
def syllepsisArcs (A B : FramedPoints) :
    framedBraiding.bApp A B ≅ framedBraiding.bInvApp B A :=
  arcsComparison (φ := Bijection.braid A B)
    ((isArcsOver_arcs _))
    (Bijection.braid_symm B A ▸ (isArcsOver_arcs _))

/-- The comparisons are the components of the pentagonator of the companions. -/
theorem pentagonArcs_heq : symMonCompanions.pentagonator.app ≍ pentagonArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦ funext fun C ↦ funext fun D ↦
    show symMonCompanions.pentagonIso A B C D = _ from
      comparison_eq_arcsComparison
        (((isSheetMarked_arcs _).tensor (isSheetMarked_id _)).comp
          ((isSheetMarked_arcs _).comp ((isSheetMarked_id _).tensor (isSheetMarked_arcs _))))
        ((isSheetMarked_arcs _).comp (isSheetMarked_arcs _)) _ _ _)

/-- The comparisons are the components of the left 2-unitor of the companions. -/
theorem leftTriangleArcs_heq : symMonCompanions.twoUnitors.leftApp ≍ leftTriangleArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦
    show symMonCompanions.leftTriangleIso A B = _ from
      comparison_eq_arcsComparison
        ((isSheetMarked_arcs _).comp (isSheetMarked_arcs _))
        ((isSheetMarked_arcs _).tensor (isSheetMarked_id _)) _ _ _)

/-- The comparisons are the components of the middle 2-unitor of the companions. -/
theorem middleTriangleArcs_heq : symMonCompanions.twoUnitors.middleApp ≍ middleTriangleArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦
    show symMonCompanions.middleTriangleIso A B = _ from
      comparison_eq_arcsComparison
        ((isSheetMarked_arcs _).comp ((isSheetMarked_id _).tensor (isSheetMarked_arcs _)))
        ((isSheetMarked_arcs _).tensor (isSheetMarked_id _)) _ _ _)

/-- The comparisons are the components of the right 2-unitor of the companions. -/
theorem rightTriangleArcs_heq : symMonCompanions.twoUnitors.rightApp ≍ rightTriangleArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦
    show symMonCompanions.rightTriangleIso A B = _ from
      comparison_eq_arcsComparison
        ((isSheetMarked_arcs _).comp ((isSheetMarked_id _).tensor (isSheetMarked_arcs _)))
        (isSheetMarked_arcs _) _ _ _)

-- The explicit data are checked against the companions by unfolding them.
set_option maxHeartbeats 1600000 in
/-- The comparisons are the components of the first hexagonator of the companions. -/
theorem hexagonArcs_heq : symMonCompanions.hexagonators.hexR ≍ hexagonArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦ funext fun C ↦
    show symMonCompanions.hexRIso A B C = _ from
      comparison_eq_arcsComparison
        ((isSheetMarked_arcs _).comp ((isSheetMarked_arcs _).comp (isSheetMarked_arcs _)))
        (((isSheetMarked_arcs _).tensor (isSheetMarked_id _)).comp
          ((isSheetMarked_arcs _).comp ((isSheetMarked_id _).tensor (isSheetMarked_arcs _)))) _ _ _)

-- The explicit data are checked against the companions by unfolding them.
set_option maxHeartbeats 1600000 in
/-- The comparisons are the components of the second hexagonator of the companions. -/
theorem hexagonSymmArcs_heq : symMonCompanions.hexagonators.hexS ≍ hexagonSymmArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦ funext fun C ↦
    show symMonCompanions.hexSIso A B C = _ from
      comparison_eq_arcsComparison
        ((isSheetMarked_arcs _).comp ((isSheetMarked_arcs _).comp (isSheetMarked_arcs _)))
        (((isSheetMarked_id _).tensor (isSheetMarked_arcs _)).comp
          ((isSheetMarked_arcs _).comp ((isSheetMarked_arcs _).tensor (isSheetMarked_id _)))) _ _ _)

/-- The comparisons are the components of the syllepsis of the companions. -/
theorem syllepsisArcs_heq : symMonCompanions.syllepsis.app ≍ syllepsisArcs :=
  heq_of_eq (funext fun A ↦ funext fun B ↦
    show symMonCompanions.syllepsisIso A B = _ from
      comparison_eq_arcsComparison
        (isSheetMarked_arcs _) (isSheetMarked_arcs _) _ _ _)

/-- The pentagonator. -/
def framedPentagonator : Pentagonator framedAssociator where
  app := pentagonArcs
  naturality := Pentagonator.naturality_of_heq (S := framedAssociator)
    symMonCompanions.pentagonator rfl pentagonArcs_heq

/-- The 2-unitors: their components are inverse to the comparisons of arcs. -/
def framedTwoUnitors : TwoUnitors framedUnit where
  lambda A B := (leftTriangleArcs A B).symm
  lambda_naturality f g := TwoUnitors.inverse_naturality
    (TwoUnitors.left_naturality_of_heq (U := framedUnit)
      symMonCompanions.twoUnitors rfl HEq.rfl leftTriangleArcs_heq f g)
  mu A B := (middleTriangleArcs A B).symm
  mu_naturality f g := TwoUnitors.inverse_naturality
    (TwoUnitors.middle_naturality_of_heq (U := framedUnit)
      symMonCompanions.twoUnitors rfl HEq.rfl middleTriangleArcs_heq f g)
  rho A B := (rightTriangleArcs A B).symm
  rho_naturality f g := TwoUnitors.inverse_naturality
    (TwoUnitors.right_naturality_of_heq (U := framedUnit)
      symMonCompanions.twoUnitors rfl HEq.rfl rightTriangleArcs_heq f g)

/-- The hexagonators. -/
def framedHexagonators : Hexagonators framedBraiding where
  hexR := hexagonArcs
  hexR_naturality := Hexagonators.hexR_naturality_of_heq (β := framedBraiding)
    symMonCompanions.hexagonators rfl HEq.rfl hexagonArcs_heq
  hexS := hexagonSymmArcs
  hexS_naturality := Hexagonators.hexS_naturality_of_heq (β := framedBraiding)
    symMonCompanions.hexagonators rfl HEq.rfl hexagonSymmArcs_heq

/-- The syllepsis. -/
def framedSyllepsis : Syllepsis framedBraiding where
  app := syllepsisArcs
  naturality := Syllepsis.naturality_of_heq (β := framedBraiding)
    symMonCompanions.syllepsis rfl HEq.rfl syllepsisArcs_heq

/-- The pentagonator is that of the companions. -/
theorem pentagonator_heq : symMonCompanions.pentagonator ≍ framedPentagonator :=
  Pentagonator.heq_of_app (S := framedAssociator) _ _ rfl pentagonArcs_heq

/-- The 2-unitors are those of the companions. -/
theorem twoUnitors_heq : symMonCompanions.twoUnitors ≍ framedTwoUnitors :=
  TwoUnitors.heq_of_app (U := framedUnit) _ _ rfl HEq.rfl
    (leftTriangleArcs_heq.trans (heq_of_eq rfl)) (middleTriangleArcs_heq.trans (heq_of_eq rfl))
    (rightTriangleArcs_heq.trans (heq_of_eq rfl))

/-- The unit axioms. -/
theorem unitPrisms : framedTwoUnitors.UnitPrism₂ framedPentagonator ∧
    framedTwoUnitors.UnitPrism₃ framedPentagonator :=
  TwoUnitors.unitPrisms_of_heq (U := framedUnit) rfl HEq.rfl pentagonator_heq twoUnitors_heq
    symMonCompanions.toMonoidalBicategory.unitPrism₂
    symMonCompanions.toMonoidalBicategory.unitPrism₃

-- The explicit data are checked against the companions by unfolding them.
set_option maxHeartbeats 1600000 in
/-- The axioms of a symmetric structure. -/
theorem symmetricAxioms : framedHexagonators.ShuffleOneThree framedPentagonator ∧
    framedHexagonators.ShuffleThreeOne framedPentagonator ∧
    framedHexagonators.ShuffleTwoTwo framedPentagonator ∧ framedHexagonators.BreenPolytope ∧
    framedSyllepsis.CompatR framedHexagonators ∧ framedSyllepsis.CompatS framedHexagonators ∧
    framedSyllepsis.Symmetric :=
  Hexagonators.axioms_of_heq (β := framedBraiding) rfl HEq.rfl pentagonator_heq
    (Hexagonators.heq_of_app (β := framedBraiding) _ _ rfl HEq.rfl hexagonArcs_heq
      hexagonSymmArcs_heq)
    (Syllepsis.heq_of_app (β := framedBraiding) _ _ rfl HEq.rfl syllepsisArcs_heq)
    symMonCompanions.toSymmetric.shuffleOneThree symMonCompanions.toSymmetric.shuffleThreeOne
    symMonCompanions.toSymmetric.shuffleTwoTwo symMonCompanions.toSymmetric.breenPolytope
    symMonCompanions.toSymmetric.compatR symMonCompanions.toSymmetric.compatS
    symMonCompanions.toSymmetric.symmetric

/-- The monoidal structure of disjoint union. -/
def monoidalStructure : MonoidalBicategory FramedPoints where
  toTensorAssociator := framedAssociator
  pentagonator := framedPentagonator
  associahedron := Pentagonator.associahedron_of_heq (S := framedAssociator) rfl
    pentagonator_heq symMonCompanions.associahedron
  tensorUnit := framedUnit
  twoUnitors := framedTwoUnitors
  unitPrism₂ := unitPrisms.1
  unitPrism₃ := unitPrisms.2

/-- The braiding and the syllepsis of disjoint union. -/
def syllepticStructure : SyllepticMonoidalBicategory monoidalStructure.toTensorAssociator
    monoidalStructure.pentagonator monoidalStructure.associahedron monoidalStructure.tensorUnit
    monoidalStructure.twoUnitors where
  braiding := framedBraiding
  hexagonators := framedHexagonators
  shuffleOneThree := symmetricAxioms.1
  shuffleThreeOne := symmetricAxioms.2.1
  shuffleTwoTwo := symmetricAxioms.2.2.1
  breenPolytope := symmetricAxioms.2.2.2.1
  syllepsis := framedSyllepsis
  compatR := symmetricAxioms.2.2.2.2.1
  compatS := symmetricAxioms.2.2.2.2.2.1

/-- The syllepsis is symmetric. -/
theorem symmetric_syllepsis : syllepticStructure.syllepsis.Symmetric :=
  symmetricAxioms.2.2.2.2.2.2

end FramedPoints

end CobordismLow
