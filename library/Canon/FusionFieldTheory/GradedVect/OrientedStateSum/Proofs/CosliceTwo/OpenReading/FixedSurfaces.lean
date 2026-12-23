/-
Closed cells as surfaces with constant vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceFibration
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfacePaths

/-!
# Closed cells as surfaces with constant vertices

The vertices of the surface of a closed cell are homotopic to one point.  Moved along the
fibration of the vertices they are that point, for all closed cells at once, so a path of closed
cells gives a path of families which is constant at the vertices.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_fixedSurface`: **closed cells as surfaces with constant
  vertices.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CobordismLow.Local (IsTarget)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **Closed cells as surfaces with constant vertices**: a map from the closed cells with the
arrows of the cells and all vertices at one point; a path of closed cells gives a fixed path of
families. -/
theorem exists_fixedSurface (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ (j : (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)) ⟶
        (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
      (p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌),
      HomotopyClass.mk (j ≫ lineOfSurface z₀ ⦋1⦌) =
          HomotopyClass.mk (toRelTwo (familyObjUnit (levels Z)) ≫ hoPullback.fst _ _) ∧
        (∀ i : ⦋0⦌ ⟶ ⦋1⦌,
          j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map i.op = SSet.const p) ∧
        ∀ δ : Δ[1] ⟶ (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)),
          (surfacePath (δ ≫ j)).IsFixed := by
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  obtain ⟨j₀, hj₀, p, hp⟩ := exists_closedSurface z₀ hZ hZ'
  have : SSet.KanComplex ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) :=
    kanComplex_pairs hT ⦋0⦌
  obtain ⟨j, ⟨H⟩, hj⟩ := exists_surface_fixed_vertices hT j₀ (fun _ ↦ p)
    fun e ↦ nonempty_homotopy_of_homotopyClass_mk_eq (hp e)
  refine ⟨j, p, ?_, hj, fun δ ↦ isFixed_surfacePath _ fun i ↦ ⟨p, ?_⟩⟩
  · exact (HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_eq_of_homotopy H).symm _).trans hj₀
  · exact (Category.assoc _ _ _).trans ((congrArg (δ ≫ ·) (hj i)).trans (SSet.comp_const _ _))

end FusionFieldTheory.CosliceTwo
