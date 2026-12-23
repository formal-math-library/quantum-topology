import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Truncation
import Canon.Bridge.Proofs.HigherCat.Tower.Product
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Local maps read in one more direction

Forgetting the last index is right adjoint to appending a zero index. So coherent transformations
out of a diagram in one direction, read in two, are those of the diagram into the truncation of
the target, and a local map stays a weak equivalence into symmetric monoidal complete targets.

## Main definitions

* `CobordismLow.Slices.appendLast`: an index in one direction with a zero index appended.
* `CobordismLow.Slices.appendLastAdjunction`: its adjunction with `forgetLast`.
* `CobordismLow.Slices.truncationReading`: maps out of a diagram read in two directions, as maps
  into the truncation of the target.

## Main results

* `CobordismLow.Slices.isSymmetricMonoidalComplete_truncation`: truncation keeps completeness.
* `CobordismLow.Slices.isWeakEquivalence_precomp_forgetLast`: local maps read in two directions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLow.Slices

/-- Forgetting the last entry of a multi-index is left adjoint to appending a zero. -/
def initAppendAdjunction (n : ℕ) : initFunctor n ⊣ appendZeroFunctor n 1 where
  unit := collapseLast n
  counit := eqToHom (appendZeroFunctor_comp_initFunctor n)
  left_triangle_components k := funext fun j ↦ by
    rw [eqToHom_app, Pi.comp_apply, Functor.eqToHom_proj]
    show Fin.lastCases (motive := fun i ↦ k i ⟶ _) _ _ j.castSucc ≫ _ = _
    rw [Fin.lastCases_castSucc]
    exact eqToHom_trans _ _
  right_triangle_components k := funext fun j ↦ by
    rw [eqToHom_app, eqToHom_map, Pi.comp_apply, Functor.eqToHom_proj]
    induction j using Fin.lastCases with
    | last =>
      have : Subsingleton ((appendZeroFunctor n 1).obj k (Fin.last n) ⟶
          (appendZeroFunctor n 1).obj k (Fin.last n)) := by
        rw [appendZeroFunctor_obj_last]
        exact ⟨fun a b ↦ SimplexCategory.isTerminalZero.hom_ext a b⟩
      exact this.elim _ _
    | cast i =>
      show Fin.lastCases (motive := fun i ↦ (appendZeroFunctor n 1).obj k i ⟶ _) _ _ i.castSucc ≫
        _ = _
      rw [Fin.lastCases_castSucc]
      exact eqToHom_trans _ _

/-- An index in one direction as an index in two, with a zero index appended. -/
abbrev appendLast : Local.Index 1 ⥤ Local.Index 2 :=
  (𝟭 SegalGamma).prod (appendZeroFunctor 1 1).op

/-- Appending a zero index is left adjoint to forgetting the last index. -/
def appendLastAdjunction : appendLast ⊣ forgetLast where
  unit :=
    { app := fun d ↦ Prod.mkHom (𝟙 _) ((initAppendAdjunction 1).op.unit.app d.2)
      naturality := fun _ _ f ↦ Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
        ((initAppendAdjunction 1).op.unit.naturality f.2) }
  counit :=
    { app := fun d ↦ Prod.mkHom (𝟙 _) ((initAppendAdjunction 1).op.counit.app d.2)
      naturality := fun _ _ f ↦ Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
        ((initAppendAdjunction 1).op.counit.naturality f.2) }
  left_triangle_components d :=
    Prod.ext (Category.id_comp _) ((initAppendAdjunction 1).op.left_triangle_components d.2)
  right_triangle_components d :=
    Prod.ext (Category.id_comp _) ((initAppendAdjunction 1).op.right_triangle_components d.2)

/-- An index in one direction is its appended index with the zero forgotten. -/
def forgetAppendIso : appendLast ⋙ forgetLast ≅ 𝟭 (Local.Index 1) :=
  NatIso.ofComponents (fun x ↦
    { hom := (𝟙 x.1, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 (x.2.unop 0))
      inv := (𝟙 x.1, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 (x.2.unop 0))
      hom_inv_id := Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦
        match i with | 0 => Category.comp_id (𝟙 (x.2.unop 0))))
      inv_hom_id := Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦
        match i with | 0 => Category.comp_id (𝟙 (x.2.unop 0)))) })
    fun f ↦ Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
      (Quiver.Hom.unop_inj (funext fun i ↦
        match i with
        | 0 => (Category.id_comp (f.2.unop 0)).trans (Category.comp_id (f.2.unop 0)).symm))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The truncation of a symmetric monoidal complete Segal space in two directions is one in one
direction. -/
theorem isSymmetricMonoidalComplete_truncation (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (C ⋙ NUpleSimplicialSpace.truncation 1 1) := by
  have h := fun m : ℕ ↦ Bridge.isCompleteNFoldSegal_of_canon
    (Bridge.isCompleteNFoldSegalSpace_truncation_obj
      (fun m ↦ Bridge.canon_isCompleteNFoldSegalSpace (hC.2 m)) m)
  exact ⟨⟨fun m ↦ (h m).1, fun m k ↦ hC.1.2 m _⟩, h⟩

variable (C) in
/-- Maps out of a diagram in one direction read in two, as maps into the truncation of the
target. -/
def truncationReading (W : Local.Diagram 1) :
    Canon.mapSpace (forgetLast ⋙ W) (Local.model C) ⟶
      Canon.mapSpace W (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :=
  (Canon.mapSpace.adjointIso (appendLastAdjunction.whiskerLeft SSet.{0}) W (Local.model C)).inv ≫
    Canon.mapSpace.postcomp W
      (Canon.InjectiveReplacement.reindex appendLast (Functor.uncurry.obj C))

/-- The readings commute with restriction. -/
theorem precomp_truncationReading {X Y : Local.Diagram 1} (α : X ⟶ Y) :
    Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast α) (Local.model C) ≫
        truncationReading C X =
      truncationReading C Y ≫ Canon.mapSpace.precomp α
        (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)) := by
  let adj : (Functor.whiskeringLeft (Local.Index 2) (Local.Index 1) SSet.{0}).obj forgetLast ⊣
      (Functor.whiskeringLeft (Local.Index 1) (Local.Index 2) SSet.{0}).obj appendLast :=
    appendLastAdjunction.whiskerLeft SSet.{0}
  let M := Local.model C
  have e : Canon.mapSpace.precomp α (appendLast ⋙ M) ≫ (Canon.mapSpace.adjointIso adj X M).hom =
      (Canon.mapSpace.adjointIso adj Y M).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast α) M :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      adj.homEquiv_naturality_left_symm _ φ
  have e' : (Canon.mapSpace.adjointIso adj Y M).inv ≫ Canon.mapSpace.precomp α (appendLast ⋙ M) =
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast α) M ≫
        (Canon.mapSpace.adjointIso adj X M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e'.symm).trans rfl)

/-- **The readings are weak equivalences** for symmetric monoidal complete targets. -/
theorem isWeakEquivalence_truncationReading (hC : IsSymmetricMonoidalComplete C)
    (W : Local.Diagram 1) : Canon.IsWeakEquivalence (truncationReading C W) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Bridge.isLevelwiseWeakEquivalence_reindex appendLast _)
      (Canon.IsInjectivelyFibrant.of_adjunction (appendLastAdjunction.whiskerLeft SSet.{0})
        (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)))
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
        (isSymmetricMonoidalComplete_truncation hC))) W)

/-- A map that the truncation of a symmetric monoidal complete target sees as an equivalence is
seen so by the target when read in one more direction. -/
theorem isWeakEquivalence_precomp_forgetLast_of {X Y : Local.Diagram 1} {α : X ⟶ Y}
    (hC : IsSymmetricMonoidalComplete C)
    (h : Canon.IsWeakEquivalence (Canon.mapSpace.precomp α
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)))) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast α) (Local.model C)) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_truncationReading hC X)).1 ?_
  rw [precomp_truncationReading]
  exact (isWeakEquivalence_truncationReading hC Y).comp h

/-- **A local map restricts to a weak equivalence of mapping spaces into symmetric monoidal
complete targets in one more direction.** -/
theorem isWeakEquivalence_precomp_forgetLast {X Y : Local.Diagram 1} {α : X ⟶ Y}
    (h : Local.IsLocal α) (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast α) (Local.model C)) :=
  isWeakEquivalence_precomp_forgetLast_of hC
    (h.isWeakEquivalence (Local.isTarget_of_isSymmetricMonoidalComplete
      (isSymmetricMonoidalComplete_truncation hC)))

end CobordismLow.Slices
