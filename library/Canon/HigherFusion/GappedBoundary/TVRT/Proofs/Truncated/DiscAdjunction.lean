/-
The disc is the unit of an adjunction cell.
-/
import Canon.CobordismGeneral.Algebras.Proofs.NamedReflection
import Canon.HigherFusion.GappedBoundary.DiscLoop
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.CircleCell
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Disc.DiscCell
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Disc.PlanarUnitCell

/-!
# The disc as the unit of an adjunction cell

A map from the bordisms to an injectively fibrant Segal space takes the left arm of the bounding
circle to the right adjoint of an adjunction cell whose unit is the image of the disc.

## Main statements

* `FurtherProofs.TVRT.exists_disc_unitCounitCellOf`
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.Bridge HigherFusion HigherFusion.Arm
open Canon Canon.Bordism HigherBord MultiSimplicialSpace FieldTheoryResults.TVRT

noncomputable section

namespace FurtherProofs.TVRT

/-- The index of the disc as that of a 2-cell. -/
def discCellHom : (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌) ⟶ discLevel := fun i ↦
  match i with
  | ⟨0, _⟩ => 𝟙 ⦋1⦌
  | ⟨1, _⟩ => 𝟙 ⦋1⦌
  | ⟨2, _⟩ => 𝟙 ⦋0⦌

/-- The image of the left arm is a right adjoint by an adjunction cell with the disc for unit. -/
theorem exists_disc_unitCounitCellOf {R : MultiSimplicialSpace.{0} 3}
    (hR : IsInjectivelyFibrant R)
    (hS : ∀ l, (MultiSimplicialSpace.direction (n := 3) R 0 l).IsSegalSpace)
    (Φ : (Canon.PBordFr 3).level 1 ⟶ R) :
    ∃ (z : levelPoint (NUpleSimplicialSpace.cells (N := 3) 1 R) 4)
      (η ε : HoArrow ((NUpleSimplicialSpace.cells (N := 3) 1 R) _⦋1⦌)),
      UnitCounitCellOf (NUpleSimplicialSpace.cells (N := 3) 1 R) z η ε ∧
      SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells (N := 3) 1 R) z 2 3) =
        SSet.π₀.mk (arrowPoint (n := 1) R
          ((Φ.app (op arrowLevel)).app (op ⦋0⦌) mirrorArcFamily)) ∧
      η.edgeClass = SSet.π₀.mk ((R.map discCellHom.op).app (op ⦋0⦌)
        ((Φ.app (op discLevel)).app (op ⦋0⦌)
          (((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc))) := by
  have hk : ∀ i : Fin (1 + 2 + 0), (i : ℕ) ≤ 0 → (arrowLevel i).len ≠ 0 :=
    fun i hi ↦ by
      obtain rfl : i = 0 := Fin.ext (Nat.le_zero.1 hi)
      exact one_ne_zero
  obtain ⟨g, hg⟩ := exists_map_components (isHomotopyDiscrete_planarGrids 0 1) hR
    (planarCell 1 (mul_one 1) isNormalCell_arcFamily ≫ Φ)
  let F : planarTypes 0 1 ⟶ R := g
  obtain ⟨ω, η, ε, hω, -, e₂₃, hη⟩ := IsUnitCell.exists_unitCounitCellOf (X := R) hR hS
    ((isUnitCell_planar 1).map F)
  -- a cell over a grid, read at the level of arrows
  have key : ∀ (P : ((planarGrids 0 1).obj (op (lineIndex 1 1))) _⦋0⦌)
      (c : ((R.obj (op (lineIndex 1 1)))) _⦋0⦌),
      SSet.π₀.mk c = SSet.π₀.mk ((F.app _).app (op ⦋0⦌)
        (SSet.π₀.mk (X := (planarGrids 0 1).obj (op (lineIndex 1 1))) P)) →
      ∀ τ, SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op arrowLevel))
          (((planarCell (j := 0) 1 (mul_one 1) isNormalCell_arcFamily).app (op arrowLevel)).app
            (op ⦋0⦌) (((planarGrids 0 1).map valleyLevelHom.op).app (op ⦋0⦌) P)) =
          SSet.π₀.mk τ →
      SSet.π₀.mk (cellPoint (X := R) (k := 1) c) =
        SSet.π₀.mk (arrowPoint (n := 1) R ((Φ.app (op arrowLevel)).app (op ⦋0⦌) τ)) := by
    intro P c hc τ hτ
    refine (congrArg SSet.π₀.mk (arrowPoint_map R c)).symm.trans ?_
    have h₁ := congrArg (SSet.mapπ₀ (R.map valleyLevelHom.op)) (hc.trans (hg _ P))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
    have h₂ := congrArg (SSet.mapπ₀ (Φ.app (op arrowLevel))) hτ
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
    refine π₀_mk_arrowPoint_congr (h₁.trans ?_)
    refine Eq.trans ?_ h₂
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) P)
      ((planarCell (j := 0) 1 (mul_one 1) isNormalCell_arcFamily ≫ Φ).naturality
        valleyLevelHom.op)).symm
  refine ⟨_, _, _, UnitCounitCellOf.map (firstTwoIso R).hom hω, ?_, ?_⟩
  · rw [edgeOf_map, e₂₃]
    refine (congrArg SSet.π₀.mk (firstTwoIso_cellVertex _)).trans ?_
    refine key _ _ (congrArg (fun c ↦ SSet.π₀.mk ((F.app _).app _ c))
      (risingStep_eq_stepCell 1)) _ ?_
    refine Eq.trans (congrArg SSet.π₀.mk (congrArg _ ?_)) (π₀_mk_planarCell_arcFamily hk)
    refine PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    fin_cases i <;> rfl
  · rw [hη]
    refine (CobordismGeneral.Algebras.edgeClass_map _ _).trans
      ((congrArg (SSet.mapπ₀ _) (HoArrow.edgeClass_ofEdge _)).trans ((SSet.mapπ₀_mk _ _).trans ?_))
    obtain ⟨P, hP, hPd⟩ := exists_disc_grid
    let Ψ := planarCell (j := 0) 1 (mul_one 1) isNormalCell_arcFamily ≫ Φ
    have h₁ : SSet.π₀.mk ((F.app (op (squareIndex 1 1 1))).app (op ⦋0⦌)
        (squareWalk 1 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]) isWalk_unit)) =
        SSet.π₀.mk ((Ψ.app (op (squareIndex 1 1 1))).app (op ⦋0⦌) P) :=
      (congrArg (fun c ↦ SSet.π₀.mk ((F.app _).app _ c)) hP.symm).trans (hg _ P)
    have h₂ : SSet.π₀.mk ((R.map discGridHom.op).app (op ⦋0⦌)
        ((Ψ.app (op (squareIndex 1 1 1))).app (op ⦋0⦌) P)) =
        SSet.π₀.mk ((Φ.app (op discLevel)).app (op ⦋0⦌)
          (((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc)) := by
      refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq (Φ.app (op discLevel)) hPd)
      exact (congrArg (fun t => t.app (op ⦋0⦌) (((planarCell (j := 0) 1 (mul_one 1)
        isNormalCell_arcFamily).app (op (squareIndex 1 1 1))).app (op ⦋0⦌) P))
          (Φ.naturality discGridHom.op)).symm
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq (R.map discCellHom.op)
      ((π₀_mk_app_eq (R.map discGridHom.op) h₁).trans h₂))
    refine Eq.trans ?_ (HigherCat.Bridge.map_map_app R _ _ _).symm
    refine congrArg (fun m => (R.map (Quiver.Hom.op m)).app (op ⦋0⦌)
      ((F.app (op (squareIndex 1 1 1))).app (op ⦋0⦌)
        (squareWalk 1 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]) isWalk_unit)))
        (funext fun i => ?_)
    fin_cases i
    · rfl
    · rfl
    · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

end FurtherProofs.TVRT
