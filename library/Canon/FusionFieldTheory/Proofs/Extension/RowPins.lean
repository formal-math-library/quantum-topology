/-
Pinned boxes over the cells of boundaries.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.FusionFieldTheory.Proofs.Extension.RowCells

/-!
# Pinned boxes of boundaries

The cells of strict boundaries at curves have columns degenerate at the head and at the values at
the cuts, so pins of the head and of the cuts give exactly one pinned cell over each. Faces and
images of rows of such cells are such cells.

## Main definitions

* `FusionFieldTheory.Extension.degenerateColumn`: a column degenerate on a pinned vertex.
* `FusionFieldTheory.Extension.IsPinnedBox`: the pinned cell with given pins.

## Main results

* `FusionFieldTheory.Extension.exists_isPinnedBox`, `IsPinnedBox.unique`, `IsPinnedBox.map`,
  `IsPinnedBox.tail`: existence, uniqueness and faces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex joinMap inRight lineIndex
  lineMap)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

section Columns

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a b n : ℕ}

/-- The column of one vertex standing still. -/
abbrev degenerateColumn {Y : SimplicialObject (SimplicialObject SSet.{0})} {n : ℕ} (b : ℕ)
    (x : ((Y _⦋0⦌) _⦋0⦌) _⦋n⦌) : ((Y _⦋0⦌) _⦋b⦌) _⦋n⦌ :=
  rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) x

/-- The rows of a column standing still stand still. -/
theorem rowAt_degenerateColumn {b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) (x : ((Y _⦋0⦌) _⦋0⦌) _⦋n⦌) :
    rowAt θ (degenerateColumn b x) = degenerateColumn b' x := by
  refine (congrArg (fun t => t.app (op ⦋n⦌) x) ((Y _⦋0⦌).map_comp
    (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op θ.op)).symm.trans ?_
  rw [← op_comp, Subsingleton.elim (α := ⦋b'⦌ ⟶ ⦋0⦌) (θ ≫ _)
    (SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0)]

/-- A column with one row standing still is its vertex. -/
theorem degenerateColumn_zero (x : ((Y _⦋0⦌) _⦋0⦌) _⦋n⦌) : degenerateColumn 0 x = x := by
  refine (congrArg (fun t : ⦋0⦌ ⟶ ⦋0⦌ => rowAt t x) (Subsingleton.elim _ (𝟙 _))).trans ?_
  rw [rowAt, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Pins of the columns of a family of grids give one pinned family. -/
theorem exists_pinned_gridFamily (U : ((Y _⦋a⦌) _⦋b⦌) _⦋n⦌)
    (g : Fin (a + 1) → ((pinned Y _⦋0⦌) _⦋b⦌) _⦋n⦌)
    (hg : ∀ i, imageAt (pinnedι Y) (g i) = columnAt i U) :
    ∃ K : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋n⦌, imageAt (pinnedι Y) K = U ∧ ∀ i, columnAt i K = g i := by
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋a⦌) (b := op ⦋b⦌)
    (SSet.yonedaEquiv.symm U) (fun i ↦ SSet.yonedaEquiv.symm (g i)) fun i ↦ by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm (hg i)
  obtain ⟨K, rfl⟩ := SSet.yonedaEquiv.symm.surjective φ
  simp only [SSet.yonedaEquiv_symm_comp] at hφ hv
  exact ⟨K, SSet.yonedaEquiv.symm.injective hφ, fun i ↦ SSet.yonedaEquiv.symm.injective (hv i)⟩

/-- A pinned family of grids is determined by its image and the pins of its columns. -/
theorem pinned_gridFamily_ext {K K' : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋n⦌}
    (h : imageAt (pinnedι Y) K = imageAt (pinnedι Y) K')
    (hv : ∀ i, columnAt i K = columnAt i K') : K = K' := by
  refine SSet.yonedaEquiv.symm.injective (pinned_hom_ext (Y := Y) (a := op ⦋a⦌) (b := op ⦋b⦌) ?_
    fun i ↦ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm h
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (hv i)

end Columns

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m a b n : ℕ}
  {h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}

/-- The image of a column standing still. -/
theorem imageAt_degenerateColumn (x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌) :
    imageAt (pinnedι _) (degenerateColumn b x) =
      (M.map (cellMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))).app (op ⦋n⦌)
        (imageAt (pinnedι _) x) :=
  (rowAt_imageAt _ _ x).symm

/-- The value at a cut. -/
abbrev cutValue (φ : forgetLast ⋙ F ⟶ M) (i : Fin (a + 1))
    (κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌) :
    ((labelCells M m _⦋0⦌) _⦋0⦌) _⦋n⦌ :=
  (F.map (lineMap m (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ inRight ⦋a⦌ ⦋b⦌)) ≫
    curveCells φ m 0 0).app (op ⦋n⦌) κ

/-- The pinned cell over the cell of the boundaries at `κ` with the pins `u` of the head and `x`
of the cuts. -/
structure IsPinnedBox (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌)
    (κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌)
    (x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌) : Prop where
  image : imageAt (pinnedι _) K = (boxValue W m a b).app (op ⦋n⦌) κ
  column : ∀ i, columnAt i K = degenerateColumn b (x i)

/-- A pinned box is determined by its pins. -/
theorem IsPinnedBox.unique {K K' : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} (h : IsPinnedBox W K κ x)
    (h' : IsPinnedBox W K' κ x) : K = K' :=
  pinned_gridFamily_ext (h.image.trans h'.image.symm) fun i ↦
    (h.column i).trans (h'.column i).symm

/-- The head standing still. -/
abbrev headValue (h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))) (n : ℕ) :
    ((labelCells M m _⦋0⦌) _⦋0⦌) _⦋n⦌ :=
  (toUnit Δ[0] ≫ h₀).app (op ⦋n⦌) (SSet.stdSimplex.objMk (OrderHom.const _ 0))

/-- Pins over the head and over the values at the cuts give a pinned box. -/
theorem exists_isPinnedBox (hW : IsStrictBoundary φ W m h₀)
    (κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌)
    (x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌)
    (h0 : imageAt (pinnedι _) (x 0) = headValue h₀ n)
    (hx : ∀ i : Fin (a + 1), imageAt (pinnedι _) (x i.succ) = cutValue φ i κ) :
    ∃ K, IsPinnedBox W K κ x := by
  obtain ⟨K, hK, hKv⟩ := exists_pinned_gridFamily (Y := labelCells M m)
    ((boxValue W m a b).app (op ⦋n⦌) κ) (fun i ↦ degenerateColumn b (x i)) fun i ↦ by
    refine (imageAt_degenerateColumn (x i)).trans ?_
    induction i using Fin.cases with
    | zero =>
      rw [h0]
      refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋n⦌) κ) (hW.head a b)).symm
      exact congrArg (fun t ↦ (M.map _).app (op ⦋n⦌) (h₀.app (op ⦋n⦌) t))
        (SSet.yonedaEquiv.symm.injective (toUnit_unique _ _))
    | succ i =>
      rw [hx]
      exact (congrArg (fun t ↦ t.app (op ⦋n⦌) κ) (hW.column_succ i)).symm
  exact ⟨K, hK, hKv⟩

/-- **Faces of pinned boxes are pinned boxes.** -/
theorem IsPinnedBox.map {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} (h : IsPinnedBox W K κ x)
    {a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    IsPinnedBox W (rowAt θ' (faceAt (shiftMap θ) K))
      ((F.map (lineMap m (joinMap θ θ'))).app (op ⦋n⦌) κ)
      (fun i ↦ x ((shiftMap θ).toOrderHom i)) where
  image := by
    refine (rowAt_imageAt _ _ _).symm.trans ((congrArg (rowAt θ')
      ((faceAt_imageAt _ _ K).symm.trans (congrArg (faceAt _) h.image))).trans ?_)
    refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋n⦌) κ) (boxValue_map W θ θ'))
    refine (congrArg (fun t ↦ t.app (op ⦋n⦌) ((boxValue W m a b).app (op ⦋n⦌) κ))
      (M.map_comp (cellMap m (shiftMap θ) (𝟙 _))
        (cellMap m (𝟙 _) θ'))).symm.trans ?_
    rw [cellMap_comp, Category.id_comp, Category.comp_id]
    rfl
  column i := by
    rw [columnAt_rowAt, columnAt_faceAt, h.column, rowAt_degenerateColumn]

/-- The face without the head lies over the theory at the cuts, with their pins. -/
theorem IsPinnedBox.tail (hW : IsStrictBoundary φ W m h₀)
    {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} (h : IsPinnedBox W K κ x) :
    imageAt (pinnedι _) (faceAt (SimplexCategory.δ (0 : Fin (a + 2))) K) =
        (F.map (lineMap m (inRight ⦋a⦌ ⦋b⦌)) ≫ curveCells φ m a b).app (op ⦋n⦌) κ ∧
      ∀ i, columnAt i (faceAt (SimplexCategory.δ (0 : Fin (a + 2))) K) =
        degenerateColumn b (x i.succ) := by
  refine ⟨(faceAt_imageAt _ _ K).symm.trans ((congrArg (faceAt _) h.image).trans ?_), fun i ↦ ?_⟩
  · exact congrArg (fun t ↦ t.app (op ⦋n⦌) κ) (hW.tail a b)
  · rw [columnAt_faceAt, h.column]
    exact congrArg (fun j ↦ degenerateColumn b (x j)) (Fin.succAbove_zero_apply i)

end FusionFieldTheory.Extension
