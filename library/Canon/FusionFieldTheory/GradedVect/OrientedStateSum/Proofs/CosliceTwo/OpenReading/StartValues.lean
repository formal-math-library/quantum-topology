/-
The squares of the levels at the first vertex of the chains.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EndValues
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The first sides move with the grid

The first side of the square of an arrow of the levels is read at the corner of the arrow, the end
of its horizontal edge.  As horizontal edges with pinned start move with the grid, so do, up to
homotopy, the first sides: along a map of grids which fixes the first column they come from the
source.

## Main results

* `FusionFieldTheory.CosliceTwo.side_corner`: the start of the vertical edge is the end of the
  horizontal one.
* `FusionFieldTheory.CosliceTwo.exists_π₀_map_of_corner`: **first sides move with the grid.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Maps in one component of the mapping space have values in the same components. -/
theorem π₀_mk_app_eq_of_sameClass {J : Type} [SmallCategory J] {A Y : J ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) {f g : A ⟶ Y} (h : SameClass f g) {j : J}
    (x : (A.obj j) _⦋0⦌) :
    SSet.π₀.mk ((f.app j).app (op ⦋0⦌) x) = SSet.π₀.mk ((g.app j).app (op ⦋0⦌) x) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_sameClass hY h
  rw [← h₀ j, ← h₁ j]
  exact π₀_mk_app_ι₀_eq_ι₁ (H.app j) x

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- **The start of the vertical edge of an arrow is the end of its horizontal one.** -/
theorem side_corner (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (arrowCorner Z m).app q = (toPinnedHor Z m).app q ≫ (horEnd Z m).app q := by
  let C := Codiagonal.decalage ((gridPower Z).obj q)
  have e₁ : (toPinnedHor Z m).app q ≫ hoPullback.fst _ _ =
      (((restrictObjectsι 2).app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋1⦌)).app q ≫
        (basePinnedIso Z m ⦋1⦌).hom.app q ≫ (pinnedHor Z m).app q :=
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (edgeHor_fst q)).trans
      (Category.assoc _ _ _).symm)).trans (congrArg (· ≫ _) (levelsEdgePinned_fst q))
  let F := hoPullback.fst ((projValue Z (totalEval m ⦋1⦌)).app q)
    ((strictValue Z (totalEval m ⦋1⦌)).app q)
  let P := (((restrictObjectsι 2).app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋1⦌)).app q ≫
    (basePinnedIso Z m ⦋1⦌).hom.app q
  have e₂ : (pinnedHor Z m).app q ≫ (pinnedVertex Z m 1).app q =
      F ≫ Codiagonal.verEdge C m ≫
        Codiagonal.levMap C m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pinnedMap_fst Z _ q)).trans
      ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) (Codiagonal.isPullback_edge C m).w)))
  refine Eq.trans ?_ ((congrArg (· ≫ (pinnedVertex Z m 1).app q) e₁).symm.trans ?_)
  · refine Eq.trans ?_ ((congrArg (P ≫ ·) e₂).symm.trans ?_)
    · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
    · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm
  · exact Category.assoc _ _ _

variable {Z}

/-- **First sides move with the grid**: along a map of grids which fixes the first column a value
read at the corners is, up to homotopy, one of the source. -/
theorem exists_π₀_map_of_corner (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) {C : levelsModel Z m ⦋1⦌ ⟶ Y}
    (h : IsCornerRead m C)
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') [IsIso (colLevels.map u.unop)]
    (y : ((levelsModel Z m ⦋1⦌).obj q') _⦋0⦌) :
    ∃ w : (Y.obj q) _⦋0⦌,
      SSet.π₀.mk ((C.app q').app (op ⦋0⦌) y) = SSet.π₀.mk ((Y.map u).app (op ⦋0⦌) w) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨c, hc⟩ := (Codiagonal.isWeakEquivalence_toLevels ((levels Z).obj (op ⦋1⦌)) m
    q').bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨y₀, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, he⟩ := (isWeakEquivalence_horPinned_map (m := m) hZ hZ' u).bijective_mapπ₀.2
    (SSet.π₀.mk (((toPinnedHor Z m).app q').app (op ⦋0⦌) y₀))
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective e
  rw [SSet.mapπ₀_mk] at hc he
  refine ⟨(φ.app q).app (op ⦋0⦌) (((horEnd Z m).app q).app (op ⦋0⦌) e), ?_⟩
  have hp : SSet.π₀.mk ((C.app q').app (op ⦋0⦌)
      (((Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m).app q').app (op ⦋0⦌) y₀)) =
      SSet.π₀.mk ((φ.app q').app (op ⦋0⦌) (((arrowCorner Z m).app q').app (op ⦋0⦌) y₀)) :=
    π₀_mk_app_eq_of_sameClass hY h y₀
  have hm := congrArg (SSet.mapπ₀ (C.app q')) hc
  have hn := congrArg (SSet.mapπ₀ ((horEnd Z m).app q' ≫ φ.app q')) he
  simp only [SSet.mapπ₀_mk] at hm hn
  refine hm.symm.trans (hp.trans ?_)
  rw [side_corner]
  refine hn.symm.trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) e) ((congrArg (_ ≫ ·) rfl).trans
    ((horEnd Z m ≫ φ).naturality u))

end FusionFieldTheory.CosliceTwo
