import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.Completion.StageMorphisms
import Canon.Bridge.Proofs.HigherCat.Completion.SurjectiveDwyerKan
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Homotopy

/-!
# Stages are surjective Dwyer–Kan equivalences

For maps of injectively fibrant spaces, being a surjective Dwyer–Kan equivalence may be tested on
the strict spaces of morphisms and depends only on the component of the map in the mapping space.
A stage-like map of an injectively fibrant n-fold Segal space is such an equivalence.

## Main results

* `HigherCat.isSurjDwyerKan_mapHom_iff`
* `HigherCat.isSurjDwyerKan_iff_of_π₀_eq`
* `HigherCat.isSurjDwyerKan_of_isStageLike`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (mapHom)

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A levelwise weak equivalence of diagrams of Kan complexes, in the sense of mapping spaces, is a
surjective Dwyer–Kan equivalence. -/
theorem isSurjDwyerKan_of_isLevelwiseWeakEquivalence {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (h : Canon.IsLevelwiseWeakEquivalence f) : IsSurjDwyerKan f :=
  isSurjDwyerKan_of_forall_isWeakEquivalence f kX kY fun K =>
    (Bridge.isWeakEquivalence_iff _).1 (h K)

/-- Surjective Dwyer–Kan equivalences may be tested on strict spaces of morphisms. -/
theorem isSurjDwyerKan_mapHom_iff {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : Canon.IsInjectivelyFibrant X) (hY : Canon.IsInjectivelyFibrant Y) (f : X ⟶ Y)
    (x x' : X.Obj) :
    IsSurjDwyerKan (mapHom f x x') ↔ IsSurjDwyerKan (homSpaceMap f x x') :=
  isSurjDwyerKan_iff_of_square (mapHom_comp_homTo f x x')
    (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ hX).kanComplex_obj
    (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ hY).kanComplex_obj
    (kanComplex_homSpace_obj hX.kanComplex_obj _ _) (kanComplex_homSpace_obj hY.kanComplex_obj _ _)
    (isWeakEquivalence_homTo hX x x') (isWeakEquivalence_homTo hY _ _)

/-- Whether a map into an injectively fibrant space is a surjective Dwyer–Kan equivalence depends
only on its component in the mapping space. -/
theorem isSurjDwyerKan_iff_of_π₀_eq {X Y : NUpleSimplicialSpace.{u} n}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (hY : Canon.IsInjectivelyFibrant Y) {f g : X ⟶ Y}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom f) = SSet.π₀.mk (Canon.mapSpace.ofHom g)) :
    IsSurjDwyerKan f ↔ IsSurjDwyerKan g := by
  obtain ⟨q, rfl, rfl⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hY h
  have key : ∀ e, IsSurjDwyerKan q ↔ IsSurjDwyerKan (q ≫ Canon.pathDiagram.eval Y e) := fun e =>
    isSurjDwyerKan_iff_of_square (Category.id_comp _).symm kX
      (Canon.pathDiagram.isInjectivelyFibrant hY).kanComplex_obj kX hY.kanComplex_obj
      (fun K => isWeakEquivalence_of_isIso _) fun K => (Bridge.isWeakEquivalence_iff _).1
        (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hY.kanComplex_obj e K)
  exact (key 0).symm.trans (key 1)

/-- A stage-like map of an injectively fibrant n-fold Segal space is a surjective Dwyer–Kan
equivalence. -/
theorem isSurjDwyerKan_of_isStageLike {i : Fin n} {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hX : Canon.IsInjectivelyFibrant X) (hY : Canon.IsInjectivelyFibrant Y)
    (hN : Canon.MultiSimplicialSpace.IsNFoldSegalSpace X)
    (hf : Canon.MultiSimplicialSpace.IsStageLike i f) : IsSurjDwyerKan f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine ⟨fun y => ?_, fun x x' => (isSurjDwyerKan_mapHom_iff hX hY f x x').1 ?_⟩
    · obtain ⟨c, hc⟩ := hf.surjective (zeroIndex (n + 1)) (SSet.π₀.mk y)
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      exact ⟨x, hc⟩
    · have hX' := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x x' hX
      have hY' := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom (objMap f x) (objMap f x') hY
      cases i using Fin.cases with
      | zero =>
        exact isSurjDwyerKan_of_isLevelwiseWeakEquivalence hX'.kanComplex_obj hY'.kanComplex_obj
          (hf.isLevelwiseWeakEquivalence_mapHom x x')
      | succ j => exact ih hX' hY' (hN.hom hX x x') (hf.mapHom hX hY x x')

end HigherCat
