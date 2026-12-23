/-
States that are put into a cell.
-/
import Canon.Lemmas.CircleCore.Insertion.Sheets
import Canon.Lemmas.CircleCore.States.Insertion
import Canon.Lemmas.CircleCore.States.StateValues

/-!
# States that are put into a cell

The states on a circle can be put into a cell that has a place below this circle. If the cell is a
surface, then what one gets are the states on its upper end. If it is a sheet with the circle in its
well, then what one gets is the endomorphism of the plain sheet that the state gives.

## Main results

* `AdditionalLemmas.CircleCore.IsInsertion.nonempty_iso`: states below a surface.
* `AdditionalLemmas.CircleCore.WellSheet.HasPlace.exists_iso`: states in the well of a sheet.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open SpaceSpan (hoSquare hoTriangle)

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

section Surface

variable {h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))}
  {p : Cell R 1 1 2} {q q' : Cell R 1 1 1}
  {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).Obj}
  {c c' : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj}

/-- **Putting a state under a surface** is the functor from the states on its lower end to those on
its upper end. -/
theorem IsInsertion.nonempty_iso {G : hoCat (placed 0 q) ⥤ hoCat (placed 0 q')}
    (hG : IsInsertion (0, 0, 0) p G) (hp : HasPlaceBelow h₀ p s) (hq : HasPlaceBelow h₀ q c)
    (hq' : HasPlaceBelow h₀ q' c')
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s = c)
    (h' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s = c') :
    Nonempty (hoCat.map (fillingsFace 1 h) ⋙ hoCat.map hq.toPlaced ⋙ G ≅
      hoCat.map (fillingsFace 0 h') ⋙ hoCat.map hq'.toPlaced) := by
  obtain ⟨k, k', ⟨α⟩⟩ := hG
  have key {q : Cell R 1 1 1} {c} (hq : HasPlaceBelow h₀ q c) {t : gridObj 1 1 2 ⟶ gridObj 1 1 1}
      (ht : Shows t (0, 0, 0) 0) (k : AgreeOff 0 (p.face t) q) {i : Fin 2}
      (h : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s = c)
      (e : rowFace 1 1 (SimplexCategory.δ i.succ).op = t) :
      fillingsFace i h ≫ hq.toPlaced = hp.toPlaced ≫ placed.map ht k := by
    rw [← cancel_mono (placed.ι 0 q), Category.assoc, Category.assoc, placed.map_ι,
      ← Category.assoc, ← Category.assoc, hp.toPlaced_ι, ← e]
    exact (Category.assoc _ _ _).trans (congrArg (fillingsFace i h ≫ ·) hq.toPlaced_ι)
  have e := key hq (shows_cellAt (0, 0, 0)) k h gridObj_hom_ext
  have e' := (key hq' (shows_wholeCell (0, 0, 0)) k' h' gridObj_hom_ext).symm
  exact ⟨Functor.isoWhiskerRight (hoSquare e) G ≪≫
    Functor.isoWhiskerLeft (hoCat.map hp.toPlaced) α ≪≫ hoSquare e'⟩

end Surface

section Sheet

variable (hR : IsStrictTarget R) (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  {x : (R.obj (1 : ℕ)).Obj} {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj} {D : WellSheet x s}
  {P : Cell R 2 1 1} {S : Cell R 1 1 2} {q₁ q₂ q₃ : Cell R 1 1 1}

include hR in
/-- **States in a sheet are put into the place** in its well. -/
theorem WellSheet.HasPlace.exists_iso (h : D.HasPlace P S) (hq : HasPlaceBelow h₀ q₁ s)
    {F₁ : hoCat (placed 0 q₁) ⥤ hoCat (placed 0 q₂)}
    {F₂ : hoCat (placed 0 q₂) ⥤ hoCat (placed 0 q₃)}
    (h₁ : IsInsertion (1, 0, 0) P F₁) (h₂ : IsInsertion (0, 0, 0) S F₂) :
    ∃ z : strictGrids x ⦋1⦌ ⦋1⦌ ⟶ placed 0 q₃, IsIso z ∧
      Nonempty (D.value hR h₀ ⋙ hoCat.map z ≅ hoCat.map hq.toPlaced ⋙ F₁ ⋙ F₂) := by
  obtain ⟨k, k', ⟨α⟩⟩ := h₁
  obtain ⟨l, l', ⟨β⟩⟩ := h₂
  obtain ⟨t, ht⟩ := exists_section (hR.rlp (x := x) (a := ⦋1⦌) (b := 0))
  let T : Fillings s ⟶ (filledWells 0).space x ⦋1⦌ := D.label h₀ ≫ t
  have hT : T ≫ toLabelledWells = D.label h₀ := by rw [Category.assoc, ht, Category.comp_id]
  have key {Z Z'} {y : (filledWells 0).space x ⦋1⦌ ⟶ Z} {f : Z ⟶ Z'} {z : Z'.Obj}
      (hy : y ≫ f = constHom z _) : (T ≫ y) ≫ f = constHom z _ := by
    rw [Category.assoc, hy, comp_constHom]
  have line := filledWells.beside_line x ⦋1⦌ 0
  have e : SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _ = labelFace (others 1) 1 1 := gridObj_hom_ext
  have hP : LooksLike (1, 0, 0) P (T ≫ filledWells.beside x _ _) := by
    refine LooksLike.of_column exists_of_not_crosses_zero ?_ (fun i => ?_) ?_ ?_
    · rw [h.line]
      exact key ((congrArg (fun t => _ ≫ (grids R).map t) e.symm).trans
        (line.trans (constAt_eq ..)))
    · rw [h.lineWall]
      exact key ((filledWells.beside_wall x ⦋1⦌ 0 _).trans (constAt_eq ..))
    · rw [h.lineLow]
      exact key ((filledWells.beside_low x ⦋1⦌ 0).trans (constAt_eq ..))
    · rw [h.floor, ← D.label_comp_floor h₀, ← hT]
      rfl
  have hS : LooksLike (0, 0, 0) S (T ≫ filledWells.whole x _ _) := by
    refine LooksLike.of_column exists_of_not_crosses_zero (hom_grids_zero_ext h₀ _ _)
      (fun i => ?_) ?_ ?_
    · rw [h.wall]
      exact key ((filledWells.whole_wall x ⦋1⦌ 0 _).trans (constAt_eq ..))
    · rw [h.low]
      exact key (filledWells.whole_low.trans (constAt_eq ..))
    · rw [h.sheet, ← D.label_comp_sheet h₀, ← hT]
      rfl
  obtain ⟨A, hA⟩ : ∃ A : Fillings s ⟶ placed _ P, A ≫ placed.ι _ _ = T ≫ filledWells.beside x _ _ :=
    ⟨_, placed.lift_ι _ hP⟩
  obtain ⟨B, hB⟩ : ∃ B : Fillings s ⟶ placed _ S, B ≫ placed.ι _ _ = T ≫ filledWells.whole x _ _ :=
    ⟨_, placed.lift_ι _ hS⟩
  let z : strictGrids x ⦋1⦌ ⦋1⦌ ⟶ placed 0 q₃ :=
    placed.lift (gridCells x ⦋1⦌ ⦋1⦌) ((h.looksLike_gridCells h₀).of_agreeOff l')
  have hz : z ≫ placed.ι _ _ = gridCells x ⦋1⦌ ⦋1⦌ := placed.lift_ι _ _
  have e₁ : A ≫ placed.map (shows_cellAt _) k = hq.toPlaced := by
    have e : SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _ =
      cellAt (m := 2) (a := 1) (b := 1) (1, 0, 0) := gridObj_hom_ext
    rw [← cancel_mono (placed.ι _ _), Category.assoc, placed.map_ι, reassoc_of% hA, ← e]
    exact ((congrArg (· ≫ labelledWells.state x _ _) hT).trans (D.label_comp_state h₀)).trans
      hq.toPlaced_ι.symm
  have e₂ : A ≫ placed.map (shows_wholeCell _) k' = B ≫ placed.map (shows_cellAt _) l := by
    have e : SegalGamma.fold ×ₘ 𝟙 _ ×ₘ 𝟙 _ = wholeCell 2 1 1 := gridObj_hom_ext
    have e' : 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last 2)).op =
      cellAt (m := 1) (a := 1) (b := 2) (0, 0, 0) := gridObj_hom_ext
    rw [← cancel_mono (placed.ι _ _), Category.assoc, Category.assoc, placed.map_ι, placed.map_ι,
      reassoc_of% hA, reassoc_of% hB, ← e, ← e']
    exact congrArg (T ≫ ·) (filledWells.beside_fold x ⦋1⦌ 0)
  have e₃ : B ≫ placed.map (shows_wholeCell _) l' = (T ≫ filledWells.long) ≫ z := by
    have e : 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.diag 2).op = wholeCell 1 1 2 := gridObj_hom_ext
    rw [← cancel_mono (placed.ι _ _), Category.assoc, Category.assoc, placed.map_ι, hz,
      reassoc_of% hB, ← e]
    rfl
  let v : D.value hR h₀ ≅ hoCat.map (T ≫ filledWells.long) :=
    Functor.isoWhiskerRight (hoTriangle hT).symm (sheetValue hR (𝟭 _) 0) ≪≫
      Functor.isoWhiskerLeft (hoCat.map T) (spanTotalIso hR.rlp filledWells.long (𝟭 _)) ≪≫
        hoTriangle rfl
  exact ⟨z, isIso_lift_gridCells _, ⟨Functor.isoWhiskerRight v (hoCat.map z) ≪≫ hoSquare e₃.symm ≪≫
    Functor.isoWhiskerLeft (hoCat.map B) β.symm ≪≫ Functor.isoWhiskerRight (hoSquare e₂.symm) F₂ ≪≫
      Functor.isoWhiskerLeft (hoCat.map A) (Functor.isoWhiskerRight α.symm F₂) ≪≫
        Functor.isoWhiskerRight (hoTriangle e₁) (F₁ ⋙ F₂)⟩⟩

end Sheet

end AdditionalLemmas.CircleCore

end
