import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.CobordismGeneral.Slices.Proofs.Setting

/-!
# Indices with one direction more, in every number of directions

Forgetting the last of `m + 1` directions is right adjoint to appending a zero index. So maps of a
diagram in `m` directions, read in `m + 1`, into a symmetric monoidal complete target are the maps
into the truncation of the target, and what the truncation sees as an equivalence the target sees
so as well.

## Main definitions

* `CobordismGeneral.Slices.appendLast m`: an index with a zero appended.
* `CobordismGeneral.Slices.appendLastAdjunction m`: their adjunction.
* `CobordismGeneral.Slices.truncationReading C W`: maps read in one direction more, as maps into
  the truncation.

## Main results

* `CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation`: truncation keeps completeness.
* `CobordismGeneral.Slices.isWeakEquivalence_truncationReading`: the readings are weak
  equivalences.
* `CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast`: local maps restrict to weak
  equivalences in one direction more.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

noncomputable section

namespace CobordismGeneral.Slices

/-- An index in `m` directions with a zero index appended; for `m = 1` it is
`CobordismLow.Slices.appendLast`. -/
abbrev appendLast (m : ℕ) : Local.Index m ⥤ Local.Index (m + 1) :=
  (𝟭 SegalGamma).prod (appendZeroFunctor m 1).op

/-- Appending a zero index is left adjoint to forgetting the last direction. -/
def appendLastAdjunction (m : ℕ) : appendLast m ⊣ forgetLast m :=
  let a := (CobordismLow.Slices.initAppendAdjunction m).op
  { unit :=
      { app := fun d ↦ Prod.mkHom (𝟙 _) (a.unit.app d.2)
        naturality := fun _ _ f ↦ Prod.ext
          ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (a.unit.naturality f.2) }
    counit :=
      { app := fun d ↦ Prod.mkHom (𝟙 _) (a.counit.app d.2)
        naturality := fun _ _ f ↦ Prod.ext
          ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (a.counit.naturality f.2) }
    left_triangle_components := fun d ↦
      Prod.ext (Category.id_comp _) (a.left_triangle_components d.2)
    right_triangle_components := fun d ↦
      Prod.ext (Category.id_comp _) (a.right_triangle_components d.2) }

variable {m : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)}

/-- The truncation of a symmetric monoidal complete target in `m + 1` directions is one in `m`
directions. -/
theorem isSymmetricMonoidalComplete_truncation (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (C ⋙ NUpleSimplicialSpace.truncation m 1) := by
  have h := fun p : ℕ ↦ Bridge.isCompleteNFoldSegal_of_canon
    (Bridge.isCompleteNFoldSegalSpace_truncation_obj
      (fun q ↦ Bridge.canon_isCompleteNFoldSegalSpace (hC.2 q)) p)
  exact ⟨⟨fun p ↦ (h p).1, fun p k ↦ hC.1.2 p _⟩, h⟩

variable (C) in
/-- Maps out of a diagram in `m` directions read in `m + 1`, as maps into the truncation of the
target. -/
def truncationReading (W : Local.Diagram m) :
    Canon.mapSpace (forgetLast m ⋙ W) (Local.model C) ⟶
      Canon.mapSpace W (Local.model (C ⋙ NUpleSimplicialSpace.truncation m 1)) :=
  (Canon.mapSpace.adjointIso ((appendLastAdjunction m).whiskerLeft SSet.{0}) W
      (Local.model C)).inv ≫
    Canon.mapSpace.postcomp W
      (Canon.InjectiveReplacement.reindex (appendLast m) (Functor.uncurry.obj C))

/-- In one direction the readings are those of `CobordismLow.Slices`, along the same
adjunction. -/
theorem truncationReading_one (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (W : Local.Diagram 1) :
    truncationReading C W = CobordismLow.Slices.truncationReading C W :=
  rfl

/-- The readings commute with restriction. -/
theorem precomp_truncationReading {X Y : Local.Diagram m} (α : X ⟶ Y) :
    Canon.mapSpace.precomp (Functor.whiskerLeft (forgetLast m) α) (Local.model C) ≫
        truncationReading C X =
      truncationReading C Y ≫ Canon.mapSpace.precomp α
        (Local.model (C ⋙ NUpleSimplicialSpace.truncation m 1)) := by
  let adj : (Functor.whiskeringLeft (Local.Index (m + 1)) (Local.Index m) SSet.{0}).obj
      (forgetLast m) ⊣
      (Functor.whiskeringLeft (Local.Index m) (Local.Index (m + 1)) SSet.{0}).obj (appendLast m) :=
    (appendLastAdjunction m).whiskerLeft SSet.{0}
  let M := Local.model C
  have e : Canon.mapSpace.precomp α (appendLast m ⋙ M) ≫
        (Canon.mapSpace.adjointIso adj X M).hom =
      (Canon.mapSpace.adjointIso adj Y M).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft (forgetLast m) α) M :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      adj.homEquiv_naturality_left_symm _ φ
  have e' : (Canon.mapSpace.adjointIso adj Y M).inv ≫
        Canon.mapSpace.precomp α (appendLast m ⋙ M) =
      Canon.mapSpace.precomp (Functor.whiskerLeft (forgetLast m) α) M ≫
        (Canon.mapSpace.adjointIso adj X M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e'.symm).trans rfl)

/-- **The readings are weak equivalences** for symmetric monoidal complete targets. -/
theorem isWeakEquivalence_truncationReading (hC : IsSymmetricMonoidalComplete C)
    (W : Local.Diagram m) : Canon.IsWeakEquivalence (truncationReading C W) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Bridge.isLevelwiseWeakEquivalence_reindex (appendLast m) _)
      (Canon.IsInjectivelyFibrant.of_adjunction ((appendLastAdjunction m).whiskerLeft SSet.{0})
        (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)))
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
        (isSymmetricMonoidalComplete_truncation hC))) W)

/-- A map that the truncation of a symmetric monoidal complete target sees as an equivalence is
seen so by the target when read in one direction more. -/
theorem isWeakEquivalence_precomp_forgetLast_of {X Y : Local.Diagram m} {α : X ⟶ Y}
    (hC : IsSymmetricMonoidalComplete C)
    (h : Canon.IsWeakEquivalence (Canon.mapSpace.precomp α
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation m 1)))) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft (forgetLast m) α) (Local.model C)) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_truncationReading hC X)).1 ?_
  rw [precomp_truncationReading]
  exact (isWeakEquivalence_truncationReading hC Y).comp h

/-- **A local map restricts to a weak equivalence of mapping spaces into symmetric monoidal
complete targets in one direction more.** -/
theorem isWeakEquivalence_precomp_forgetLast {X Y : Local.Diagram m} {α : X ⟶ Y}
    (h : Local.IsLocal α) (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft (forgetLast m) α) (Local.model C)) :=
  isWeakEquivalence_precomp_forgetLast_of hC
    (h.isWeakEquivalence (Local.isTarget_of_isSymmetricMonoidalComplete
      (isSymmetricMonoidalComplete_truncation hC)))

end CobordismGeneral.Slices
