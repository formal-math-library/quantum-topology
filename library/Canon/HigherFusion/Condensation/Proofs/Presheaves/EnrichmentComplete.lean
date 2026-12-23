import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerComplete
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal
import Canon.Lemmas.HigherFusion.Condensation.UnderlyingSegalComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete

/-!
# The morphisms into a right fibration are complete

Over a complete (n+1)-fold Segal base, a right fibration with complete fibres over the objects
has complete lines in every direction after the first. So do exponentials, hence the maps over the
base out of any diagram into it, whose underlying n-fold Segal space is therefore complete.

## Main results

* `HigherFusion.Condensation.isCompleteNFoldSegal_underlyingSegal_mapsAlongLevels`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ}

/-- A levelwise pullback along a levelwise fibration has complete slices where the corners do. -/
theorem isCompleteSegalSpace_slice_of_isPullback {W X Y Z : NUpleSimplicialSpace.{u} n}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : ∀ k, IsPullback (a.app k) (b.app k) (f.app k) (g.app k))
    (hf : ∀ k, Fibration (f.app k)) (kX : ∀ k, SSet.KanComplex (X.obj k))
    (kY : ∀ k, SSet.KanComplex (Y.obj k)) (kZ : ∀ k, SSet.KanComplex (Z.obj k))
    {i : Fin n} {k : Fin n → SimplexCategory} (hX : IsCompleteSegalSpace (X.slice i k))
    (hY : IsCompleteSegalSpace (Y.slice i k)) (hZ : IsCompleteSegalSpace (Z.slice i k)) :
    IsCompleteSegalSpace (W.slice i k) := by
  have kW := (isNUpleSegal_of_isPullback sq hf kX kY kZ).1
  have w : a ≫ f = b ≫ g := NatTrans.ext (funext fun k => (sq k).w)
  have kP : ∀ k, SSet.KanComplex ((hoPullbackFunctor f g).obj k) := fun k => by
    have := kX k
    have := kY k
    have := kZ k
    exact kanComplex_hoPullback (f.app k) (g.app k)
  refine (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i k).op (hoPullbackFunctor.lift w)) (fun _ => ?_)
    (fun _ => kW _) fun _ => kP _).2
    (isCompleteSegalSpace_hoPullbackFunctor (Functor.whiskerLeft (sliceFunctor i k).op f)
      (Functor.whiskerLeft (sliceFunctor i k).op g) hX hZ hY)
  have := hf
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (sq _)

variable {B : MultiSimplicialSpace.{u} (n + 1)} {x y : Over B}

/-- Over a complete base, every line of the maps into a right fibration with complete fibres is a
complete Segal space. -/
theorem isCompleteSegalSpace_slice_mapsAlongLevels (hB : IsInjectivelyFibrant B)
    (hBc : B.IsCompleteNFoldSegalSpace) (hy : IsRightFibration y.hom)
    (hfib : ∀ z,
      ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (i : Fin n) (m : Fin n → SimplexCategory) :
    IsCompleteSegalSpace ((mapsAlongLevels x y).slice i m) := by
  have hE : IsInjectivelyFibrant y.left := hy.isInjectiveFibration.isInjectivelyFibrant hB
  have hrow : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)}, IsInjectivelyFibrant Z →
      (∀ (i : Fin n) k, (Z.direction i.succ k).IsCompleteSegalSpace) →
      IsCompleteSegalSpace
        (((NUpleSimplicialSpace.curry (diagramExp x.left Z)).obj (op ⦋0⦌)).slice i m) :=
    fun {Z} hZ h => by
    rw [NUpleSimplicialSpace.slice_curry_obj]
    exact Bridge.isCompleteSegalSpace_of_canon
      (isCompleteSegalSpace_direction_exponential hZ (h i) x.left _)
  exact isCompleteSegalSpace_slice_of_isPullback (isPullback_mapsAlongToRow x y)
    (fun _ => (isInjectiveFibration_ihom_map _ hy.isInjectiveFibration x.left).fibration_app _)
    (fun _ => (isInjectivelyFibrant_diagramExp x.left hE).kanComplex_obj _)
    (fun _ => kanComplex_stdSimplex_zero)
    (fun _ => (isInjectivelyFibrant_diagramExp x.left hB).kanComplex_obj _)
    (hrow hE fun j => hy.isCompleteSegalSpace_direction_succ hB hBc hfib j)
    ((isCompleteSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero)
    (hrow hB fun j => hBc.isCompleteSegalSpace_direction hB j.succ)

/-- **The maps over a complete base into a right fibration with complete fibres form, after
taking the underlying fold space, a complete n-fold Segal space.** -/
theorem isCompleteNFoldSegal_underlyingSegal_mapsAlongLevels (hB : IsInjectivelyFibrant B)
    (hBc : IsCompleteNFoldSegal (n := n + 1) B) (hy : IsRightFibration y.hom)
    (hfib : ∀ z, IsCompleteNFoldSegal (n := n)
      ((pullback y.hom (constSection z)).slice.obj (op ⦋0⦌))) :
    IsCompleteNFoldSegal ((underlyingSegal n).obj (mapsAlongLevels x y)) := by
  have hc := isCompleteSegalSpace_slice_mapsAlongLevels (x := x) hB
    (Bridge.canon_isCompleteNFoldSegalSpace hBc) hy
    fun z => Bridge.canon_isCompleteNFoldSegalSpace (hfib z)
  exact isCompleteNFoldSegal_underlyingSegal n _
    (kanComplex_mapsAlongLevels_obj hy.isInjectiveFibration hB) (fun i m => (hc i m).1)
    fun i m => hc i _

end HigherFusion.Condensation
