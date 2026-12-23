/-
The images of values on rows under maps of targets.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Values on rows along maps of targets

Cells of boundaries followed by a map of targets have as pinned boxes the images of the pinned
boxes, with the images of the pins. Hence a map of targets carries the value on a row to the value
on the same row, after the comparison with composites. So the values on rows of a family restrict
to those of its restrictions to other parameters.

## Main definitions

* `FusionFieldTheory.Extension.targetPin`: the image of a pinned cell under a map of targets.

## Main results

* `FusionFieldTheory.Extension.IsStrictBoundary.map_target`: boundaries go to boundaries.
* `FusionFieldTheory.Extension.IsRowValue.map_target`: **values go to values.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M M' : Local.Diagram 2}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} (ψ : M ⟶ M') {m a b n : ℕ}

/-- The map of cells over a label of a map of targets. -/
abbrev targetCells (m : ℕ) : labelCells M m ⟶ labelCells M' m :=
  cellsMap 1 ((Functor.curry.map ψ).app m)

/-- The image of a pinned cell under a map of targets. -/
abbrev targetPin (K : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    ((pinned (labelCells M' m) _⦋a⦌) _⦋b⦌) _⦋n⦌ :=
  imageAt (pinnedMap (targetCells ψ m)) K

/-- Forgetting pins commutes with images. -/
theorem imageAt_targetPin (K : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    imageAt (pinnedι _) (targetPin ψ K) = imageAt (targetCells ψ m) (imageAt (pinnedι _) K) :=
  congrArg (fun t : pinned (labelCells M m) ⟶ labelCells M' m ↦ imageAt t K)
    (pinnedMap_comp_pinnedι _)

/-- The cells of shifted cells followed by a map of targets. -/
theorem boxValue_whiskerLeft (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M) (m a b : ℕ) :
    boxValue (W ≫ Functor.whiskerLeft _ ψ) m a b =
      boxValue W m a b ≫ ψ.app (Local.Index.mk m (cellIndex (a + 1) b)) := by
  change (W.app _ ≫ ψ.app _) ≫ M'.map _ = (W.app _ ≫ M.map _) ≫ ψ.app _
  rw [Category.assoc, Category.assoc, ψ.naturality]

/-- Maps of targets carry strict boundaries to strict boundaries. -/
theorem IsStrictBoundary.map_target {φ : forgetLast ⋙ F ⟶ M}
    {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
    (hW : IsStrictBoundary φ W m h₀) :
    IsStrictBoundary (φ ≫ ψ) (W ≫ Functor.whiskerLeft _ ψ) m (h₀ ≫ ψ.app _) where
  head a b := by
    rw [boxValue_whiskerLeft, Category.assoc, ← ψ.naturality, ← Category.assoc, hW.head]
    simp only [Category.assoc, ψ.naturality]
  tail a b := by
    rw [boxValue_whiskerLeft, Category.assoc, ← ψ.naturality, ← Category.assoc, hW.tail]
    simp only [Category.assoc]
    rfl

/-- **Maps of targets carry pinned boxes to pinned boxes.** -/
theorem IsPinnedBox.map_target {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} (h : IsPinnedBox W K κ x) :
    IsPinnedBox (W ≫ Functor.whiskerLeft _ ψ) (targetPin ψ K) κ (fun i ↦ targetPin ψ (x i)) where
  image := by
    rw [imageAt_targetPin, h.image, boxValue_whiskerLeft]
    rfl
  column i := by
    rw [columnAt_imageAt, h.column]
    exact (rowAt_imageAt _ _ _).symm

variable {u : levelPoint (pinned (labelCells M m)) 0}

/-- Maps of targets carry the boxes of a row to those of its image. -/
theorem IsRowBoxes.map_target {x y : levelPoint (pinned (labelCells M m)) 0}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {ω : levelPoint (pinned (labelCells M m)) 2}
    {k : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌} (h : IsRowBoxes W u κ x y ω k) :
    IsRowBoxes (W ≫ Functor.whiskerLeft _ ψ) (targetPin ψ u) κ (targetPin ψ x) (targetPin ψ y)
      (targetPin ψ ω) (targetPin ψ k) where
  triangle := by
    have h' := IsPinnedBox.map_target ψ h.triangle
    exact ⟨h'.image, fun i ↦ (h'.column i).trans (congrArg (degenerateColumn 0)
      (by fin_cases i <;> rfl))⟩
  square := by
    have h' := IsPinnedBox.map_target ψ h.square
    exact ⟨h'.image, fun i ↦ (h'.column i).trans (congrArg (degenerateColumn 1)
      (by fin_cases i <;> rfl))⟩

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}

/-- **Maps of targets carry values to values**, after the comparison with composites. -/
theorem IsRowValue.map_target {e a b : LabelBicat hM m} {e' a' b' : LabelBicat hM' m}
    (he : (targetMap hM hM' (Functor.curry.map ψ) m).obj e = e')
    (ha : (targetMap hM hM' (Functor.curry.map ψ) m).obj a = a')
    (hb : (targetMap hM hM' (Functor.curry.map ψ) m).obj b = b')
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}
    {V : Fa ≫ R ⟶ Fb} (h : IsRowValue W u κ V) :
    IsRowValue (W ≫ Functor.whiskerLeft _ ψ) (targetPin ψ u) κ
      ((targetHomCompNat (Functor.curry.map ψ) he ha hb).inv.app (Fa, R) ≫
        (targetHom (Functor.curry.map ψ) he hb).map V) := by
  subst he ha hb
  obtain ⟨ω, k, h₀₁, h₁₂, hs, ht, hk, rfl⟩ := h
  let Φ := targetMarkMap hM hM' (Functor.curry.map ψ) m
  have e₀₁ : edgeOf _ (targetPin ψ ω) 0 1 = (Φ.mapHom Fa).edge :=
    (IsPinned.mapPoint_edgeOf Φ.space ω 0 1).symm.trans (congrArg (mapPoint Φ.space) h₀₁)
  have e₁₂ : edgeOf _ (targetPin ψ ω) 1 2 = (Φ.mapHom R).edge :=
    (IsPinned.mapPoint_edgeOf Φ.space ω 1 2).symm.trans (congrArg (mapPoint Φ.space) h₁₂)
  have hs' : edgeSource (pinned (labelCells M' m) _⦋1⦌) (targetPin ψ k) =
      edgeOf _ (targetPin ψ ω) 0 2 :=
    (edgeSource_map _ k).trans ((congrArg _ hs).trans (IsPinned.mapPoint_edgeOf Φ.space ω 0 2))
  have ht' : edgeTarget (pinned (labelCells M' m) _⦋1⦌) (targetPin ψ k) = (Φ.mapHom Fb).edge :=
    (edgeTarget_map _ k).trans (congrArg _ ht)
  refine ⟨targetPin ψ ω, targetPin ψ k, e₀₁, e₁₂, hs', ht', ?_, ?_⟩
  · have h' := IsRowBoxes.map_target ψ hk
    exact cast (congrArg₂ (fun x y ↦ IsRowBoxes (W ≫ Functor.whiskerLeft _ ψ) _ _ x y _ _)
      (levelMap_mapPoint Φ.space (SimplexCategory.δ (1 : Fin 2)) R.edge).symm
      (levelMap_mapPoint Φ.space (SimplexCategory.δ (0 : Fin 2)) R.edge).symm) h'
  · refine (congrArg ((Φ.mapCompIso Fa R).inv ≫ ·)
      (cell_triangleValue Φ _ _ _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans ?_)
    exact triangleValue_congr _ _ (mapCell_eqToHom _ _ _ h₀₁) (mapCell_eqToHom _ _ _ h₁₂)
      (mapCell_edgeHom _ _ _ k hs ht)

end FusionFieldTheory.Extension
