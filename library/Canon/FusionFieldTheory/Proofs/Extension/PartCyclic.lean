/-
Labelled objects of the truncation and classes in a part.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartReading
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites

/-!
# Labels and classes in the truncation

The truncation to two directions reindexes the first level of a 3-fold target, so every object of
it has the mark of an object of the target. In a part on a set of classes of 1-morphisms the class
of every 1-morphism lies in the set.

## Main results

* `FusionFieldTheory.Dualizable.labelMark_eq`: the mark of a labelled object.
* `FusionFieldTheory.Dualizable.exists_labelMark_eq`: objects as labels.
* `FusionFieldTheory.Dualizable.π₀_app_mem`: classes in a part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  CobordismGeneral.Algebras CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart TensorCat

noncomputable section

namespace FusionFieldTheory.Dualizable

open FusionFieldTheory.Extension (atLast truncMap labelMark)

universe w

section Reading

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- The identification with the truncation is a reindexing. -/
theorem truncMap_app (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (truncMap D).app K = (D.obj oneLabel).map
      (eqToHom (congrArg (fun T : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) =>
        T.obj K.unop) (appendIndex_zero (n := 2)).symm)).op := by
  have key : ∀ {T : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)}
      (e : appendIndex (n := 2) ⦋0⦌ = T)
      (h : (fixLast ⦋0⦌).obj D = D ⋙ (Functor.whiskeringLeft _ _ SSet.{w}).obj T.op),
      ((eqToHom h).app oneLabel).app K = (D.obj oneLabel).map
        (eqToHom (congrArg (fun T => T.obj K.unop) e.symm)).op := by
    rintro T rfl h
    rw [eqToHom_refl, eqToHom_refl]
    exact ((D.obj oneLabel).map_id _).symm
  exact key appendIndex_zero _

/-- The mark of a labelled object is the mark of the object. -/
theorem labelMark_eq (x : (D.obj oneLabel).Obj) :
    labelMark x =
      mapPoint (truncationCells (D.obj oneLabel)).hom (objMark (D.obj oneLabel) x) := by
  show ((truncMap D).app _).app (op ⦋0⦌) (((D.obj oneLabel).map _).app (op ⦋0⦌)
    (((D.obj oneLabel).map _).app (op ⦋0⦌) x)) =
    ((D.obj oneLabel).map _).app (op ⦋0⦌) (((D.obj oneLabel).map _).app (op ⦋0⦌) x)
  rw [truncMap_app]
  simp only [← NatTrans.comp_app_apply, ← (D.obj oneLabel).map_comp]
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
  erw [← (D.obj oneLabel).map_comp]
  exact congrArg (fun t => ((D.obj oneLabel).map t).app (op ⦋0⦌) x)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

variable {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}

/-- **Every object of the truncation has the mark of an object.** -/
theorem exists_labelMark_eq (a : LabelBicat hC oneLabel) :
    ∃ x : (D.obj oneLabel).Obj, a.mark = labelMark x := by
  let X := D.obj oneLabel
  let j := mapPoint (truncationCells X).inv a.mark
  have hj : objMark X (markObj X j) = j := by
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    rw [← X.map_comp, ← op_comp,
      show toZero ((cellIndexFunctor 1 3).obj (⦋0⦌, ⦋0⦌)) ≫ markIndexHom 1 = 𝟙 _ from
        funext fun i => match i with
          | ⟨0, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
          | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
          | ⟨2, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, op_id, X.map_id]
    rfl
  refine ⟨markObj X j, ?_⟩
  rw [labelMark_eq, hj]
  exact (congrArg (fun t => ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) a.mark)
    (truncationCells X).inv_hom_id).symm

end Reading

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)

include hι in
/-- A point of the part at the index of 1-morphisms has its class in the set. -/
theorem π₀_app_mem (z : ((D.obj oneLabel).obj (op edgeIndex)) _⦋0⦌) :
    SSet.π₀.mk (((ι.app oneLabel).app (op edgeIndex)).app (op ⦋0⦌) z) ∈ F := by
  have h := ((hι oneLabel (op edgeIndex)).2 _).1 ⟨z, rfl⟩ (𝟙 _) (𝟙 _)
  rw [edgeClass, A.map_id, op_id, (A.obj (1 : ℕ)).map_id] at h
  exact h

end FusionFieldTheory.Dualizable
