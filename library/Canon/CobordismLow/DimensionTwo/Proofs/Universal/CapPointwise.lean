import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Pointwise
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairClasses

/-!
# Cells of a power are invertible pointwise

A cell between pinned edges of a power is invertible as soon as its values at the vertices of the
exponent are: its image is a family of arrows with invertible values in a complete row.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isIso_cell_of_forall_evalPower`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- An arrow with invertible representing point is invertible. -/
theorem isIso_of_isInvertible_fst {X : SimplicialObject SSet.{0}}
    (hK : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌)) {x y : (X _⦋0⦌) _⦋0⦌} (t : (mapSpace X x y) _⦋0⦌)
    (h : IsInvertible X ((hoPullback.fst _ _).app (op ⦋0⦌) t)) :
    HoArrow.IsIso (⟨x, y, SSet.π₀.mk t⟩ : HoArrow X) := by
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, e⟩ :=
    mapSpace.exists_eq_pathPoint X (SSet.yonedaEquiv.symm t)
  have ha : (hoPullback.fst _ _).app (op ⦋0⦌) t = a := by
    have hfst := congrArg (· ≫ hoPullback.fst _ _) e
    simp only [mapSpace.pathPoint, hoPullback.mk_fst] at hfst
    exact eq_of_const_eq ((symm_comp_eq_const t _).symm.trans hfst)
  rw [ha] at h
  obtain rfl : t = SSet.yonedaEquiv (mapSpace.pathPoint X a p q hp₀ hp₁ hq₀ hq₁) := by
    rw [← e, Equiv.apply_symm_apply]
  obtain ⟨⟨g, hg⟩, g', hg'⟩ := (isInvertible_iff_pathPoint X hK a p q hp₀ hp₁ hq₀ hq₁).1 h
  exact ⟨⟨⟨y, x, g⟩, x, y, x, _, g, _, hg, rfl, rfl, rfl⟩,
    ⟨⟨y, x, g'⟩, y, x, y, g', _, _, hg', rfl, rfl, rfl⟩⟩

/-- The representing point of an image is the image of the representing point. -/
theorem fst_app_map {X X' : SimplicialObject SSet.{0}} (φ : X ⟶ X') (x y : (X _⦋0⦌) _⦋0⦌)
    (t : (HigherCat.mapSpace X x y) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((HigherCat.mapSpace.map φ x y).app (op ⦋0⦌) t) =
      (φ.app (op ⦋1⦌)).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) t) := by
  have e := congrArg (fun m : HigherCat.mapSpace X x y ⟶ X' _⦋1⦌ => m.app (op ⦋0⦌) t)
    (show HigherCat.mapSpace.map φ x y ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ φ.app (op ⦋1⦌) from hoPullback.map_fst _ _ _ _ _)
  exact e

variable {Z : Local.Diagram 2} {K : SSet.{0}}

/-- **Cells of a power are invertible pointwise.** -/
theorem isIso_cell_of_forall_evalPower
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hP : IsSymmetricMonoidalComplete (Functor.curry.obj (Z ⋙ ihom K)))
    {e e' : levelPoint (pinned (diagramCells (Z ⋙ ihom K))) 1}
    (θ : (isPinned_pinned (isSegalSpace_cells_row hP (1 : ℕ))
      (isSegalSpace_cells_column hP (1 : ℕ))).Cell e e')
    (h : ∀ k : K _⦋0⦌, ((HoPoint.arrow θ).map
      (((pinnedι (diagramCells (Z ⋙ ihom K))).app (op ⦋1⦌)) ≫
        (diagramCellsMap (DimensionOne.evalPower Z k)).app (op ⦋1⦌))).IsIso) :
    IsIso θ := by
  let Y := diagramCells (Z ⋙ ihom K)
  let V := diagramCells Z _⦋1⦌
  have hX : IsSegalSpace (Y _⦋1⦌) := isSegalSpace_cells_row hP (1 : ℕ) (op ⦋1⦌)
  have hV : IsCompleteSegalSpace V := isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌)
  refine isIso_of_isIso_image (isSegalSpace_cells_row hP (1 : ℕ))
    (isSegalSpace_cells_column hP (1 : ℕ)) θ ?_
  have h' : ∀ k : K _⦋0⦌, (((HoPoint.arrow θ).map ((pinnedι Y).app (op ⦋1⦌))).map
      ((diagramCellsMap (DimensionOne.evalPower Z k)).app (op ⦋1⦌))).IsIso := fun k => by
    rw [HoArrow.map_map]
    exact h k
  show ((HoPoint.arrow θ).map ((pinnedι Y).app (op ⦋1⦌))).IsIso
  revert h'
  generalize (HoPoint.arrow θ).map ((pinnedι Y).app (op ⦋1⦌)) = w
  intro h'
  obtain ⟨x, y, c⟩ := w
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  refine isIso_of_isInvertible_fst hX.1 t ?_
  obtain ⟨u, hu⟩ := Canon.ihomVertex_surjective
    ((hoPullback.fst _ _).app (op ⦋0⦌) t : ((ihom K).obj (V _⦋1⦌)) _⦋0⦌)
  refine (congrArg (IsInvertible (Y _⦋1⦌)) hu).mp
    (DimensionOne.isInvertible_ihomVertex hV hX.1 u fun k => ?_)
  have e := isInvertible_of_isIso_arrow hV.1.1
    ((HigherCat.mapSpace.map ((diagramCellsMap (DimensionOne.evalPower Z k)).app (op ⦋1⦌)) x y).app
      (op ⦋0⦌) t) (h' k)
  rw [fst_app_map] at e
  rw [← Canon.evalVertex_ihomVertex u k, hu]
  exact e

end CobordismLow.DimensionTwo.DualPart
