/-
The edge at the end of a slab under a lowered triangle of lifts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedTriangle
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Lowering

/-!
# The long edge of a lowered triangle of lifts

The long edge of a triangle with its last vertex lowered is read on two rectangles of the
triangle. So a slab whose boxes at the second end are the values of lifts with exact boxes on these
two rectangles has that long edge at its second end.

## Main results

* `FusionFieldTheory.LiftFamily.endEdge_eq_lowerTriangle`: **the edge under a lowered triangle.**
* `FusionFieldTheory.LiftFamily.endEdge_zero_sides`: **the edge at an idle start.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding cellIndex pinned decalage pairIndex pairHom
open HigherCat.Bridge
open HigherBord CobordismLow
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (CubeCells decalage lineIndex total lifts proj pointIndex pairIndex
  pairHom shiftLevels lowerTriangle restrict)
open FusionFieldTheory.CircleValue (cellMap curves exactShift exactPoint joinPoint)
open FusionFieldTheory.Extension
open SimplexCategory (σ δ const)

noncomputable section

namespace FusionFieldTheory.LiftFamily


variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  {K : SSet.{0}} (π : K ⟶ lifts (proj C) (rowsBase u)) (ρ : model C ⟶ Functor.uncurry.obj B)

/-- **The edge under a lowered triangle.** A slab with the point of the lifts whose boxes at the
second end are their values at the two rectangles under the lowering has, there, the long edge of
the lowered value. -/
theorem endEdge_eq_lowerTriangle (c : CubeCells B 1 K)
    (y : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌)
    (hcube : c.cube ≫ (B.obj ((1 : ℕ) : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ 1))).op =
      π ≫ exactShift ρ LF.joinCells (Local.Index.mk 1 (pairIndex ⦋1⦌ ⦋0⦌))
        (joinPoint 1 (δ (1 : Fin 3)) (const ⦋0⦌ ⦋2⦌ 0) (fun _ _ ↦ Fin.zero_le _) y))
    (htriangle : c.triangle ≫ (B.obj ((1 : ℕ) : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋0⦌) (CubeCells.endSideFace 1))).op =
      π ≫ exactShift ρ LF.joinCells (Local.Index.mk 1 (pairIndex ⦋0⦌ ⦋1⦌))
        (joinPoint 1 (const ⦋0⦌ ⦋2⦌ 2) (δ (2 : Fin 3)) (fun _ _ ↦ Fin.le_last _) y))
    (hp : c.point = exactPoint ρ p) :
    c.endEdge 1 = LF.lineValue π ρ y ≫ lowerTriangle 1 (decalage B) ≫
      (total (decalage B) 1).map (δ (1 : Fin 3)).op := by
  have hp' : c.point = π ≫ exactPoint ρ p := hp.trans (SSet.comp_const _ _).symm
  rw [Codiagonal.lowerTriangle_long, CubeCells.endEdge]
  refine (Codiagonal.eq_edgeOfSides 1 _ _ (c.end_meet 1) ?_ ?_).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (LF.lineValue π ρ y ≫ ·)
      ((Codiagonal.skewMap_restrict _ _ _ _ _ _ _ _).trans
        (Codiagonal.restrict_congr (f' := δ (1 : Fin 3)) (g' := const ⦋0⦌ ⦋2⦌ 0)
          (Category.id_comp _) (by decide) _))).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (π ≫ ·) (CircleValue.exactLifts_evalAt_restrict ρ LF.joinCells LF.joinCells_head
      LF.joinCells_tail 1 _ _ (fun _ _ ↦ Fin.zero_le _) y)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Codiagonal.comp_decalageCell _ _ _ _ _ π).trans
        (Codiagonal.decalageCell_shift_congr hcube.symm hp'.symm)))
  · refine (Category.assoc _ _ _).trans ((congrArg (LF.lineValue π ρ y ≫ ·)
      ((Codiagonal.skewMap_restrict _ _ _ _ _ _ _ _).trans
        (Codiagonal.restrict_congr (f' := const ⦋0⦌ ⦋2⦌ 2) (g' := δ (2 : Fin 3))
          (by decide) (Category.id_comp _) _))).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (π ≫ ·) (CircleValue.exactLifts_evalAt_restrict ρ LF.joinCells LF.joinCells_head
      LF.joinCells_tail 1 _ _ (fun _ _ ↦ Fin.le_last _) y)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Codiagonal.comp_decalageCell _ _ _ _ _ π).trans
        (Codiagonal.decalageCell_shift_congr htriangle.symm hp'.symm)))

/-- **The vertical part of the second short edge of lifts** has the degenerate horizontal side at
the start of the box of the lifts at the end of the second short edge. -/
theorem split_sides (y : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌) :
    let v := π ≫ CircleValue.exactCell ρ LF.joinCells LF.joinCells_head LF.joinCells_tail 1
      (joinPoint 1 (const ⦋0⦌ ⦋2⦌ 2) (δ (0 : Fin 3)) (fun _ _ ↦ Fin.le_last _) y)
    let e := LF.lineValue π ρ y ≫ (total (decalage B) 1).map (δ (0 : Fin 3)).op ≫
      Codiagonal.splitEdge 1 (decalage B) ≫ (total (decalage B) 1).map (δ (0 : Fin 3)).op
    e ≫ Codiagonal.horEdge (decalage B) 1 = (v ≫ ((decalage B).obj ((1 : ℕ) : SegalGamma)).map
          (pairHom (const ⦋1⦌ ⦋0⦌ 0) (const ⦋0⦌ ⦋1⦌ 0)).op) ≫
        (Codiagonal.toLevels (decalage B) 1).app _ ∧
      e ≫ Codiagonal.verEdge (decalage B) 1 = v ≫ (Codiagonal.toLevels (decalage B) 1).app _ := by
  intro v e
  have he : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : Codiagonal.IsBelow f g)
      {f' : a ⟶ ⦋2⦌} {g' : b ⟶ ⦋2⦌} (h' : Codiagonal.IsBelow f' g'),
      (f ≫ const ⦋1⦌ ⦋1⦌ 1) ≫ δ (0 : Fin 3) = f' → (g ≫ 𝟙 ⦋1⦌) ≫ δ (0 : Fin 3) = g' →
      e ≫ restrict (decalage B) 1 f g h = (π ≫ CircleValue.exactCell ρ LF.joinCells
        LF.joinCells_head LF.joinCells_tail 1 (joinPoint 1 f' g' h' y)) ≫
          (Codiagonal.toLevels (decalage B) 1).app _ := fun {a b} f g h {f'} {g'} h' hf hg ↦ by
    subst hf hg
    dsimp only [e]
    rw [Codiagonal.splitEdge_second, Category.assoc, Category.assoc, Codiagonal.skewMap_restrict,
      Codiagonal.map_restrict]
    refine ((Category.assoc _ _ _).trans (congrArg (π ≫ ·) ?_)).trans (Category.assoc _ _ _).symm
    exact CircleValue.exactLifts_evalAt_restrict ρ LF.joinCells LF.joinCells_head LF.joinCells_tail
      1 _ _ _ y
  refine ⟨(he _ _ _ (f' := const ⦋1⦌ ⦋2⦌ 2) (g' := const ⦋0⦌ ⦋2⦌ 1)
    (fun _ _ ↦ Fin.le_last _) (by decide) (by decide)).trans (congrArg (· ≫ _) ?_),
      he _ _ _ (f' := const ⦋0⦌ ⦋2⦌ 2) (g' := δ (0 : Fin 3)) (fun _ _ ↦ Fin.le_last _) (by decide)
        (by decide)⟩
  refine Eq.trans (congrArg (π ≫ ·) ?_) (Category.assoc _ _ _).symm
  rw [CircleValue.exactCell_map, CircleValue.joinPoint_map 1 _ _ _ _ _ ((show Codiagonal.IsBelow (const ⦋0⦌ ⦋2⦌ 2) (δ (0 : Fin 3)) from
      fun _ _ ↦ Fin.le_last _).precomp _ _)]
  congr 2
  exact fun _ _ ↦ Fin.le_last _

variable {T : SSet.{0}} {c : CubeCells B 1 Δ[0]}
  {Θ : ((labelCells (model C) (1 : ℕ) _⦋2⦌) _⦋1⦌) _⦋0⦌}
  {τ : ((labelCells (model C) (1 : ℕ) _⦋1⦌) _⦋2⦌) _⦋0⦌}
  (hcube : c.cube = Codiagonal.readCell (q := shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)) (𝟙 ⦋2⦌) (𝟙 ⦋1⦌)
    (SSet.const ((ρ.app (Local.Index.mk 1 (cellIndex 2 1))).app (op ⦋0⦌) Θ)))
  (htri : c.triangle = Codiagonal.readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋2⦌)
    (SSet.const ((ρ.app (Local.Index.mk 1 (cellIndex 1 2))).app (op ⦋0⦌) τ)))
  {k₀ : ((Bridge.pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
  (hτ : rowAt (δ (1 : Fin 3)) τ = imageAt (Bridge.pinnedι _) k₀)

include htri hτ in
/-- The vertical box at an idle start is the pushed image of the first square. -/
theorem triangle_endSide_zero :
    c.triangle ≫ (B.obj ((1 : ℕ) : SegalGamma)).map (shiftLevels.map
        (pairHom (𝟙 ⦋0⦌) (CubeCells.endSideFace 0))).op =
      Codiagonal.readCell (q := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
        (SSet.const ((ρ.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
          (imageAt (Bridge.pinnedι _) k₀))) := by
  rw [htri]
  refine (Codiagonal.readCell_comp (𝟙 ⦋1⦌) (CubeCells.endSideFace 0)
    (q' := shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (f' := 𝟙 ⦋1⦌) (g' := 𝟙 ⦋1⦌) _ ?_ (by rfl) _).trans
      (congrArg (Codiagonal.readCell _ _) (pushCell_map ρ _ _ ?_))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · exact (congrArg (rowAt _) (Extension.faceAt_id τ)).trans hτ

include hcube htri hτ in
/-- **The edge at an idle start.** Where the row of the slab is the idle triangle at the source of
the first square, the edge has the degenerate horizontal side at the start of its vertical one. -/
theorem endEdge_zero_sides {r : levelPoint (Bridge.pinned (labelCells (model C) (1 : ℕ))) 1}
    (hΘ : rowAt (const ⦋0⦌ ⦋1⦌ 0) Θ =
      mapPoint (Bridge.pinnedι _) (triangleOf _ r 0 1 1))
    (hs : edgeSource (Bridge.pinned (labelCells (model C) (1 : ℕ)) _⦋1⦌) k₀ = r) :
    c.endEdge 0 ≫ Codiagonal.horEdge (decalage B) 1 =
        (c.endVer 0 ≫ ((decalage B).obj ((1 : ℕ) : SegalGamma)).map
          (pairHom (const ⦋1⦌ ⦋0⦌ 0) (const ⦋0⦌ ⦋1⦌ 0)).op) ≫
          (Codiagonal.toLevels (decalage B) 1).app _ ∧
      c.endEdge 0 ≫ Codiagonal.verEdge (decalage B) 1 =
        c.endVer 0 ≫ (Codiagonal.toLevels (decalage B) 1).app _ := by
  refine ⟨(Codiagonal.edgeOfSides_horEdge _ _ _ _).trans (congrArg (· ≫ _) ?_),
    Codiagonal.edgeOfSides_verEdge _ _ _ _⟩
  refine Eq.trans ?_ (Codiagonal.decalageCell_map _ _ _ _ _ _
    (ht' := Codiagonal.shiftTail_map (c.endColumn_spec 0) _)
    (hh' := Codiagonal.shiftHead_map (Codiagonal.shiftHead_map c.triangle_head _) _)).symm
  refine Codiagonal.decalageCell_shift_congr ?_ rfl
  rw [triangle_endSide_zero ρ htri hτ, hcube]
  refine (Codiagonal.readCell_comp (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ 0)
    (q' := shiftLevels.obj (pairIndex ⦋1⦌ ⦋0⦌)) (f' := 𝟙 ⦋2⦌) (g' := 𝟙 ⦋0⦌) _ ?_ (by rfl) _).trans
      ((congrArg (Codiagonal.readCell _ _)
        (pushCell_map ρ (z' := mapPoint (pinnedι _) (triangleOf _ r 0 1 1)) _ _ ?_)).trans
        ((Codiagonal.readCell_comp (σ (1 : Fin 2)) (const ⦋0⦌ ⦋1⦌ 0)
          (q' := shiftLevels.obj (pairIndex ⦋1⦌ ⦋0⦌)) (f' := 𝟙 ⦋2⦌) (g' := 𝟙 ⦋0⦌) _ ?_ ?_ _).trans
            (congrArg (Codiagonal.readCell _ _) (pushCell_map ρ _ _ ?_))).symm)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · exact (congrArg (rowAt _) (Extension.faceAt_id Θ)).trans hΘ
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
  · refine (Extension.rowAt_faceAt _ _ _).trans ((congrArg (faceAt _) ((rowAt_imageAt _ _ k₀).trans
      (congrArg (imageAt _) hs))).trans ((faceAt_imageAt _ _ r).trans (congrArg (imageAt _) ?_)))
    exact congrArg (fun t : ⦋2⦌ ⟶ ⦋1⦌ ↦ faceAt t r) (show (σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌) =
      SimplexCategory.mkOfLeComp (n := 1) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 1) le_sup_left le_sup_left by decide)

end FusionFieldTheory.LiftFamily

end
