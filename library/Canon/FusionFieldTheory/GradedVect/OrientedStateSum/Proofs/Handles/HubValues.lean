/-
The values of the inverse looped target read on the leg of a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.ClosedReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PointReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowLoops

/-!
# Values read on the leg of a hub

The loops on the empty leg of a hub, moved back along a weak equivalence of models of the target and
the looped target, restrict on the closed cells of the resolution to any inverse of the looped
target, and read the identity as the regular bimodule functor.

## Main results

* `FusionFieldTheory.Handles.nonempty_hubLoops_values`: **the values and the identity.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells objMark)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e : (A.obj (0 : ℕ)).Obj} (P : TCPresentation k A)
  (hP : P.IsStrictAtUnit e) {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K)) (α : symmMonoidalFun.resolution A ⟶ F)
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))

include hP kF hα in
/-- **The loops of the hub restrict to the values and read the identity as regular.** -/
theorem nonempty_hubLoops_values (hFf : Canon.IsInjectivelyFibrant (modelHub F))
    {hH : IsCompleteNFoldSegal (modelHub F)} {x : (modelHub F).Obj}
    {c : (Functor.const _).obj Δ[0] ⟶ ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌}
    (hx : c ≫ surfaceEmptyLeg F = (modelHub F).objPoint x ≫
      (curryMap (𝟙 (modelHub F))).app (op ⦋0⦌))
    (p : closedCells 2 (n := 1) F = legsHom (surfaceEmptyLeg F) (surfaceEmptyLeg F))
    {Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k))}
    (hΛ : haveI := isEquivalence_loopedTarget P hP
      Nonempty (Λ ≅ (loopedTarget P hP).inv)) :
    haveI := (isCompleteNFoldSegal_hub P hP kF α hα).2
    Nonempty (hoCat.map (closedCellsMap 2 (n := 1) α ≫ eqToHom p) ⋙
        hoCat.map (eqToHom p.symm) ⋙
          (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)).inv ≅ Λ) ∧
      Nonempty (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) ≅
        (legsLoops hH hx ⋙ hoCat.map (eqToHom p.symm) ⋙
          (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)).inv).obj
            (𝟙 (pt hH x))) := by
  obtain ⟨Φ₀, c₀, hc₀, p', hΦ₀, hL⟩ := exists_hubLeg P hP kF α hα
  have := (isCompleteNFoldSegal_hub P hP kF α hα).2
  have := isEquivalence_loopedTarget P hP
  have cF : ∀ K, IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((F.obj (0 : ℕ)).obj K)) := fun K =>
    IsWeakEquivalence.of_comp_left
      ((symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ K).comp (hα _ K))
      ((congrArg IsWeakEquivalence (CartesianMonoidalCategory.comp_toUnit _)).mpr
        (P.monoidal.1.isWeakEquivalence_toUnit_obj_zero K))
  obtain ⟨hΛ⟩ := hΛ
  obtain ⟨i⟩ := nonempty_map_comp_inv_iso (loopedTarget P hP)
    (hoCat.map (closedCellsMap 2 (n := 1) α)) hΛ
  refine ⟨⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso (by
      rw [← hoCat.map_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])) _ ≪≫
      i⟩, ?_⟩
  have h := exists_loopsLabel_of_leg P (U := ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)
    (l := surfaceEmptyLeg F) (Y := closedCells 2 (n := 1) F) hH hFf (fun _ => kF _ _) (fun _ => cF _)
    Φ₀ hΦ₀ hc₀ hx
  have h' := (h (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)) p (eqToIso hL)).2
  convert h' using 3

end FusionFieldTheory.Handles
