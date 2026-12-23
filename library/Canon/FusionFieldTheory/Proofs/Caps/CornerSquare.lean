/-
Pinned squares of corners with given columns.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence

/-!
# Pinned squares of corners

A corner whose boundary has pinned bottom, columns and top has a pinned square with exactly these
columns and rows. So every cell between the two rows is the class of such a square.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_cornerBox_pin`: the square.
* `CobordismLow.DimensionTwo.DualPart.exists_corner_with_columns`: cells as squares of corners.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- **The pinned square of a corner** with given pins of the bottom, columns and top. -/
theorem exists_cornerBox_pin (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌)
    {β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌}
    (hy : (cornerBoundaryMap Z).app (op ⦋0⦌) y = β)
    {L : levelPoint (pinned (diagramCells Z)) 2} {t : levelPoint (pinned (diagramCells Z)) 1}
    {c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = boundaryTop β)
    (ht : mapPoint (pinnedι (diagramCells Z)) t = cellValue β
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
        (Or.inr (Or.inr (by decide)))))
    (hc : ∀ i : Fin 2, imageAt (pinnedι (diagramCells Z)) (c i) =
      cellValue β (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
          (Or.inl (by fin_cases i <;> decide))
          (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))))
    (hbot : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (c i))
    (htop : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
        (c i)) :
    ∃ k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι (diagramCells Z)) k = cornerBox y ∧
      (∀ i, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k = c i) ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) t 0 1 ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) L 0 2 := by
  subst hy
  have hyv : ∀ {p q : ℕ} {α : ⦋p⦌ ⟶ ⦋3⦌} {γ : ⦋q⦌ ⟶ ⦋2⦌} (h₁ h₂),
      cellValue ((cornerBoundaryMap Z).app (op ⦋0⦌) y) α γ h₁ = cellValue y α γ h₂ :=
    fun h₁ h₂ => rfl
  have hgrid : ∀ v : Fin 2, imageAt (pinnedι (diagramCells Z)) (c v) =
      (vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋1⦌) v).app (op ⦋0⦌) (cornerBox y) := fun v => by
    refine (hc v).trans ((hyv _ (pairFace_mem_corner (by fin_cases v <;> decide) (by decide)
      (Or.inl (by fin_cases v <;> decide)))).trans ?_)
    fin_cases v <;>
      exact ((map_fst_cellValue y _ (h' := pairFace_mem_corner (by decide) (by decide)
        (Or.inl (by decide)))).trans (cellValue_congr y (by decide) rfl)).symm
  obtain ⟨k, hk, hkc⟩ := exists_pinned_grid (cornerBox y) c hgrid
  have row : ∀ (j : Fin 2) (P : levelPoint (pinned (diagramCells Z)) 1),
      mapPoint (pinnedι _) P = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (cornerBox y) →
      (∀ i, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) P =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
          (c i)) →
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) k = P := fun j P hP hPv =>
    pinned_point_ext ((rowAt_imageAt _ _ k).symm.trans
      ((congrArg (rowAt (W := diagramCells Z) _) hk).trans hP.symm)) fun i =>
        (levelMap_vertex_row k i j).trans ((congrArg _ (hkc i)).trans (hPv i).symm)
  refine ⟨k, hk, hkc, ?_, ?_⟩
  · exact (row 0 t (ht.trans ((hyv _ (pairFace_mem_corner (by decide) (by decide)
      (Or.inl (by decide)))).trans ((cellValue_congr y rfl (by decide)).trans
        (map_snd_cellValue y _ (h' := pairFace_mem_corner (by decide) (by decide)
          (Or.inl (by decide)))).symm))) hbot).trans (edgeOf_self t).symm
  · exact row 1 _ ((IsPinned.mapPoint_edgeOf _ L 0 2).trans
      ((congrArg (edgeOf (diagramCells Z) · 0 2) (hL.trans (hyv _ _))).trans
        (edgeTarget_cornerBox y).symm)) fun i =>
        (IsPinned.levelMap_levelMap (ψ := SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i))
          (by revert i; decide) L).trans (htop i)

/-- **Every cell between the rows is the square of a corner** over the boundary, with exactly the
given columns. -/
theorem exists_corner_with_columns (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    {L : levelPoint (pinned (diagramCells Z)) 2} {t : levelPoint (pinned (diagramCells Z)) 1}
    {c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = boundaryTop β)
    (ht : mapPoint (pinnedι (diagramCells Z)) t = cellValue β
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
        (Or.inr (Or.inr (by decide)))))
    (hc : ∀ i : Fin 2, imageAt (pinnedι (diagramCells Z)) (c i) =
      cellValue β (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
          (Or.inl (by fin_cases i <;> decide))
          (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))))
    (hbot : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (c i))
    (htop : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (c i))
    (w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) t 0 1) (edgeOf (pinned (diagramCells Z)) L 0 2)) :
    ∃ y k, (cornerBoundaryMap Z).app (op ⦋0⦌) y = β ∧
      mapPoint (pinnedι (diagramCells Z)) L = cornerTop y ∧
      imageAt (pinnedι (diagramCells Z)) k = cornerBox y ∧
      (∀ i, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k = c i) ∧
      HoPoint.arrow w = HoArrow.ofEdge k := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_bijective_cornerFillers hF hZ β hL ht hc hbot htop
  obtain ⟨z, rfl⟩ := hθ.2 w
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  let y := (pullback.fst (cornerBoundaryMap Z) (SSet.const (X := Δ[0]) β)).app (op ⦋0⦌) z
  have hy : (cornerBoundaryMap Z).app (op ⦋0⦌) y = β :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := cornerBoundaryMap Z) (g := SSet.const (X := Δ[0]) β)) (op ⦋0⦌)) z).trans
      (by
        change ((mapSpace (Local.part Local.cornerBoundary).toDiagram Z).map
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) β = β
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
          Functor.map_id_apply])
  obtain ⟨k, hk, hkc, hs, htt⟩ := exists_cornerBox_pin y hy hL ht hc hbot htop
  exact ⟨y, k, hy, hL.trans ((congrArg boundaryTop hy.symm).trans rfl), hk, hkc,
    hθ' z k hk hkc hs htt⟩

end CobordismLow.DimensionTwo.DualPart
