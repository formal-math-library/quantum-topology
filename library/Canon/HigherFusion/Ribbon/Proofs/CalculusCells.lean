import Canon.HigherFusion.Ribbon.Proofs.BoxDetection
import Canon.HigherFusion.Ribbon.Proofs.BoxLifts
import Canon.HigherFusion.Ribbon.Proofs.CalculusReduction
import Canon.Lemmas.HigherCat.CobarEvaluation

/-!
# The calculus at a cell, and operators between cells

A space indexed by numbers of intervals has the graphical calculus at a cell when the operators
into the cell, among the framed pictures into it, are inverted by coherent transformations into
its values on boxes.  Along an operator acting by a weak equivalence on the space this passes
from either cell to the other as soon as the pictures into them are identified by these
transformations.  A map of presheaves that is the projection of a product with operators on the
parameters is identified in this way.

## Main definitions

* `HigherFusion.picturesMap`, `HigherFusion.operatorsMap`
* `HigherFusion.HasCalculusAt Y J`: the calculus at the cell `J`.

## Main results

* `HigherFusion.hasCalculusAt_iff_of_operator`
* `HigherFusion.isWeakEquivalence_precomp_of_parameterProjection`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

/-- The framed pictures into a cell, on boxes. -/
abbrev picturesInto (K : FramedPictureCell) : BoxCellᵒᵖ ⥤ SSet.{0} :=
  BoxCell.toFramed.op ⋙ corepresented.{0} (op K) ⋙ discrete

/-- A framed picture carries the pictures into its source to those into its target. -/
abbrev picturesMap {K K' : FramedPictureCell} (f : K ⟶ K') : picturesInto K ⟶ picturesInto K' :=
  Functor.whiskerLeft BoxCell.toFramed.op
    (Functor.whiskerRight (corepresented.map.{0} f.op) discrete)

/-- An operator carries the operators into its source to those into its target. -/
abbrev operatorsMap {J J' : BoxCell} (e : J ⟶ J') :
    corepresented.{0} (op J) ⋙ discrete ⟶ corepresented.{0} (op J') ⋙ discrete :=
  Functor.whiskerRight (corepresented.map.{0} e.op) discrete

/-- **The graphical calculus at a cell**: the operators into the cell among the framed pictures
into it are inverted by coherent transformations into the values of `Y` on boxes. -/
def HasCalculusAt (Y : NUpleSimplicialSpace.{0} 3) (J : BoxCell) : Prop :=
  HigherCat.IsWeakEquivalence
    (coherentNat.precomp (RightExtension.cellMap BoxCell.toFramed.op (op J))
      (BoxCell.toIndex.op ⋙ Y))

/-- The operators as pictures are natural in the cell. -/
theorem operatorsMap_cellMap {J J' : BoxCell} (e : J ⟶ J') :
    operatorsMap e ≫ RightExtension.cellMap BoxCell.toFramed.op (op J') =
      RightExtension.cellMap BoxCell.toFramed.op (op J) ≫
        picturesMap (BoxCell.toFramed.map e) := by
  ext K L q
  exact ULift.ext _ _ (BoxCell.toFramed.op.map_comp e.op q.down)

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- An operator that `Y` turns into a weak equivalence is inverted on the operators. -/
theorem isWeakEquivalence_precomp_operatorsMap {J J' : BoxCell} (e : J ⟶ J')
    (he : HigherCat.IsWeakEquivalence (Y.map (BoxCell.toIndex.map e).op)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (operatorsMap e) (BoxCell.toIndex.op ⋙ Y)) := by
  let Z := BoxCell.toIndex.op ⋙ Y
  refine isWeakEquivalence_map_of_component (F := cobar Z) (cobar.evaluation Z) (fun d => ?_)
    e.op he
  exact (corepresented.universalElement.{0} d).isWeakEquivalence_evalAt Z

/-- **The calculus passes along operators** that `Y` turns into weak equivalences and that
identify the pictures into their cells. -/
theorem hasCalculusAt_iff_of_operator {J J' : BoxCell} (e : J ⟶ J')
    (he : HigherCat.IsWeakEquivalence (Y.map (BoxCell.toIndex.map e).op))
    (hp : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (picturesMap (BoxCell.toFramed.map e)) (BoxCell.toIndex.op ⋙ Y))) :
    HasCalculusAt Y J ↔ HasCalculusAt Y J' := by
  have h := congrArg (fun m => coherentNat.precomp m (BoxCell.toIndex.op ⋙ Y))
    (operatorsMap_cellMap e)
  rw [coherentNat.precomp_comp, coherentNat.precomp_comp] at h
  have ho := isWeakEquivalence_precomp_operatorsMap e he
  constructor
  · intro hJ
    refine IsWeakEquivalence.of_comp_right ho ?_
    rw [h]
    exact hp.comp hJ
  · intro hJ'
    refine IsWeakEquivalence.of_comp_left hp ?_
    rw [← h]
    exact hJ'.comp ho

/-- A map of presheaves that, with operators on the parameters, is a bijection onto a product is
inverted by coherent transformations into a presheaf of Kan complexes with invariant lifts. -/
theorem isWeakEquivalence_precomp_of_parameterProjection {C : Type} [SmallCategory C]
    {p : C ⥤ SimplexCategory} {G : Cᵒᵖ ⥤ SSet.{0}} (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hL : HasInvariantLifts p G) {P Q : Cᵒᵖ ⥤ Type} (n : SimplexCategory) (m : P ⟶ Q)
    (r : P ⟶ operators p n) (h : ∀ K, Function.Bijective fun x => (m.app K x, r.app K x)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerRight m discrete) G) := by
  have hi : ∀ {A A' : Cᵒᵖ ⥤ SSet.{0}} (f : A ⟶ A') [IsIso f],
      Canon.IsWeakEquivalence (mapSpace.precomp f (Canon.InjectiveReplacement.obj G)) :=
    fun f _ =>
      have : IsIso (mapSpace.precomp f (Canon.InjectiveReplacement.obj G)) :=
        ⟨mapSpace.precomp (inv f) _,
          by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id],
          by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
      Canon.IsWeakEquivalence.of_isIso _
  let W : Cᵒᵖ ⥤ SSet.{0} := Q ⋙ discrete
  let O : Cᵒᵖ ⥤ SSet.{0} := discreteDiagram (operators p n)
  let e : P ⋙ discrete ⟶ O ⊗ W :=
    CartesianMonoidalCategory.lift (Functor.whiskerRight r discrete)
      (Functor.whiskerRight m discrete)
  have : ∀ (K : Cᵒᵖ) (L : SimplexCategoryᵒᵖ), IsIso ((e.app K).app L) := fun K L => by
    refine (isIso_iff_bijective _).2 ?_
    exact (Equiv.prodComm _ _).bijective.comp (h K)
  have : ∀ K, IsIso (e.app K) := fun K => NatIso.isIso_of_isIso_app _
  have : IsIso e := NatIso.isIso_of_isIso_app _
  have he : Functor.whiskerRight m discrete =
      e ≫ CartesianMonoidalCategory.toUnit O ▷ W ≫ (λ_ W).hom :=
    NatTrans.ext (funext fun K => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
      fun x => rfl)
  refine Bridge.isWeakEquivalence_iff _ |>.1 ?_
  rw [← Canon.IsWeakEquivalence.comp_iff_left
    (f := coherentNat.precomp (Functor.whiskerRight m discrete) G)
    (Canon.IsWeakEquivalence.of_isIso (Bridge.coherentNatIso (P ⋙ discrete) G).hom),
    Bridge.precomp_coherentNatIso,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _), he,
    mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((hi _).comp (isWeakEquivalence_precomp_toUnit_operators
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG) hL.injectiveReplacement n W)).comp
      (hi e)

end HigherFusion

end
