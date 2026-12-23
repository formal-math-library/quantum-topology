/-
Exact cubes over a square which the value of an arc makes idle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactCubes
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HalvesSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle
import Canon.FusionFieldTheory.Proofs.Extension.RowTarget

/-!
# Exact cubes of rows

Let a strict boundary have at a curve with the start `κ₀` a value which is a cell `v` beside its
boundary, and let a square from an idle edge to the edge of the curve be followed by `v` to the
comparison of the idle edge with the identity. Then the boxes of the boundary at the curve standing
still at `κ₀` and at the curve are exactly the ends of a slab over the square, closed by a triangle
of squares whose columns stand still: the cube lifts the square to a square between the values of
the family. A map of targets carries values to values, so it is enough that the square undoes the
value after such a map: this gives the cube over the image of the square.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_exactCube_of_rowValue`: **exact cubes of rows.**
* `FusionFieldTheory.BicatCoslice.exists_exactCube_of_map`: exact cubes after a map of targets.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex)
open FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    M.obj (Local.Index.mk 1 (DualPart.cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}

/-- **Exact cubes of rows.** The boxes of a boundary at an idle curve and at a curve whose value
undoes a square out of the idle edge are the boundary of a slab over the square and a triangle of
squares. -/
theorem exists_exactCube_of_rowValue (hMF : Canon.IsInjectivelyFibrant M)
    (hW : IsStrictBoundary φ W 1 h₀) {u : levelPoint (pinned (labelCells M (1 : ℕ))) 0}
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    {e a : LabelBicat hM ((1 : ℕ) : SegalGamma)} {f₀ g₀ : a ⟶ a}
    {x : levelPoint (pinned (labelCells M (1 : ℕ))) 0}
    (hx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (θ : ((pinned (labelCells M (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hθs : edgeSource (pinned (labelCells M (1 : ℕ)) _⦋1⦌) θ = f₀.edge)
    (hθt : edgeTarget (pinned (labelCells M (1 : ℕ)) _⦋1⦌) θ = g₀.edge)
    (hθ : columnAt (0 : Fin 2) θ = degenerateColumn 1 x)
    (hθ₁ : columnAt (1 : Fin 2) θ = degenerateColumn 1 x)
    {κ₀ : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌} {κ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌}
    (hκ : cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ = κ₀) {Q : e ⟶ a} {v : g₀ ⟶ 𝟙 a}
    (hV : IsRowValue W u κ (Bicategory.whiskerLeft Q v ≫ (ρ_ Q).hom))
    (h : (idleIso f₀ hx).hom =
      (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀) ≫ v) :
    ∃ (Θ : ((labelCells M (1 : ℕ) _⦋2⦌) _⦋1⦌) _⦋0⦌) (τ : ((labelCells M (1 : ℕ) _⦋1⦌) _⦋2⦌) _⦋0⦌),
      faceAt (SimplexCategory.δ (2 : Fin 3)) Θ = rowAt (SimplexCategory.σ (0 : Fin 1))
        ((boxValue W 1 0 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)) ∧
      faceAt (SimplexCategory.δ (0 : Fin 3)) Θ = imageAt (pinnedι _) θ ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Θ = (boxValue W 1 1 0).app (op ⦋0⦌)
        (cutsAt (SimplexCategory.σ (0 : Fin 2)) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)) ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Θ =
        (boxValue W 1 1 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ) ∧
      rowAt (SimplexCategory.δ (2 : Fin 3)) τ = faceAt (SimplexCategory.δ (1 : Fin 3)) Θ ∧
      rowAt (SimplexCategory.δ (0 : Fin 3)) τ =
        (boxValue W 1 0 1).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ) ∧
      rowAt (SimplexCategory.δ (1 : Fin 3)) τ = (boxValue W 1 0 1).app (op ⦋0⦌)
        (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)) ∧
      columnAt (0 : Fin 2) τ = degenerateColumn 2 (headValue h₀ 0) ∧
      columnAt (1 : Fin 2) τ = degenerateColumn 2 (imageAt (pinnedι _) x) := by
  have hxs : startOf f₀.edge = x ∧ endOf f₀.edge = x := by
    rw [hx]
    exact ⟨(IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x),
      (IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x)⟩
  have hgs : startOf g₀.edge = x := by
    refine Eq.trans (congrArg (levelMap · g₀.edge)
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ?_
    rw [← hθt]
    exact (columnAt_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (0 : Fin 2) θ).trans
      ((congrArg (rowAt _) hθ).trans
        ((rowAt_degenerateColumn _ x).trans (degenerateColumn_zero x)))
  have hQ : IsBoundary W u κ₀ x Q.edge := by
    have h' := hV.isBoundary.1
    rw [hgs, hκ] at h'
    exact h'
  have hQ₁ : columnAt (1 : Fin 2) Q.edge = x := (hQ.column 1).trans (degenerateColumn_zero x)
  have hxi : imageAt (pinnedι _) x = (curveCells φ 1 0 0).app (op ⦋0⦌) κ₀ := by
    refine Eq.trans (congrArg (imageAt (pinnedι _)) (hQ₁.symm.trans (congrArg (faceAt · Q.edge)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2)))))
      ((hQ.tail hW).1.trans (congrArg ((curveCells φ 1 0 0).app (op ⦋0⦌)) ?_))
    exact (cutsAt_cutsAt _ _ κ₀).trans
      ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id κ₀))
  have hc : ∀ i : Fin 2, cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀) = κ₀ := fun i ↦
    (cutsAt_cutsAt _ _ κ₀).trans
      ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id κ₀))
  have hR : mapPoint (pinnedι _) f₀.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀) := by
    rw [hx]
    refine (levelMap_mapPoint (pinnedι _) _ x).symm.trans ((congrArg (levelMap _) hxi).trans ?_)
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) κ₀)
      (curveCells_map φ (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌))
  obtain ⟨V₀, hV₀⟩ := exists_isRowValue (Fa := Q) (Fb := Q) hW hu hR
    (by rw [hxs.1, hc]; exact hQ) (by rw [hxs.2, hc]; exact hQ)
  obtain ⟨he, hidle⟩ := hV₀.idle hx
  rw [eqToHom_refl, Category.comp_id] at hidle
  have hcube : Bicategory.whiskerLeft Q (idleIso f₀ hx).hom ≫ (ρ_ Q).hom =
      Bicategory.whiskerLeft Q
          (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀) ≫
        Bicategory.whiskerLeft Q v ≫ (ρ_ Q).hom := by
    rw [h]
    exact (congrArg (· ≫ (ρ_ Q).hom) (Bicategory.whiskerLeft_comp Q _ v)).trans
      (Category.assoc _ _ _)
  obtain ⟨ω₀, k₀, a₀, b₀, hs₀, ht₀, hb₀, e₀⟩ := hV₀
  obtain ⟨ω₁, k₁, a₁, b₁, hs₁, ht₁, hb₁, e₁⟩ := hV
  have hθ' : columnAt (0 : Fin 2) θ =
      columnAt (1 : Fin 2) (rowAt (SimplexCategory.σ (0 : Fin 1)) Q.edge) := by
    refine hθ.trans (Eq.symm ((columnAt_rowAt _ _ Q.edge).trans
      ((congrArg (rowAt _) hQ₁).trans ?_)))
    exact congrArg (rowAt · x) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  have hge : endOf g₀.edge = x := by
    refine Eq.trans (congrArg (levelMap · g₀.edge)
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ?_
    rw [← hθt]
    exact (columnAt_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (1 : Fin 2) θ).trans
      ((congrArg (rowAt _) hθ₁).trans
        ((rowAt_degenerateColumn _ x).trans (degenerateColumn_zero x)))
  obtain ⟨Θ, τ, h₂, h₁, r₀, r₁, t₂, t₀, t₁, tc⟩ := exists_exactCube hMF
    (isSegalSpace_cells_row hM (1 : ℕ)) (isSegalSpace_cells_column hM (1 : ℕ)) hM (Fa := Q)
    (f₀ := f₀) (g₀ := g₀) (Fb := Q) θ hθs hθt hθ' ω₀ ω₁ k₀ k₁ a₀ b₀ hs₀ ht₀ a₁ b₁ hs₁ ht₁ ![u, x]
    ((columnAt_rowAt _ _ Q.edge).trans ((congrArg (rowAt _) (hQ.column 0)).trans
      (rowAt_degenerateColumn _ _))) hθ₁
    (fun i => (hb₀.square.column i).trans (congrArg (fun y => degenerateColumn 1 (![u, y] i))
      hxs.2))
    (fun i => (hb₁.square.column i).trans (congrArg (fun y => degenerateColumn 1 (![u, y] i))
      hge))
    (e₀.symm.trans (hidle.trans (hcube.trans (congrArg (_ ≫ ·) e₁))))
  exact ⟨Θ, τ, h₂.trans (congrArg (rowAt _) hQ.image), h₁, r₀.trans hb₀.triangle.image,
    r₁.trans hb₁.triangle.image, t₂, t₀.trans hb₁.square.image, t₁.trans hb₀.square.image,
    (tc 0).trans (congrArg (degenerateColumn 2) hu), tc 1⟩

/-- **Exact cubes after a map of targets.** A square which undoes a value on a row after a map of
targets gives an exact cube of the image boundary over the image of the square. -/
theorem exists_exactCube_of_map {M' : Local.Diagram 2} (ψ : M ⟶ M')
    {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}
    (hMF : Canon.IsInjectivelyFibrant M') (hW : IsStrictBoundary φ W 1 h₀)
    {u : levelPoint (pinned (labelCells M (1 : ℕ))) 0} (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    {e a : LabelBicat hM ((1 : ℕ) : SegalGamma)} {f₀ g₀ : a ⟶ a}
    {x : levelPoint (pinned (labelCells M (1 : ℕ))) 0}
    (hx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (θ : ((pinned (labelCells M (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hθs : edgeSource (pinned (labelCells M (1 : ℕ)) _⦋1⦌) θ = f₀.edge)
    (hθt : edgeTarget (pinned (labelCells M (1 : ℕ)) _⦋1⦌) θ = g₀.edge)
    (hθ : columnAt (0 : Fin 2) θ = degenerateColumn 1 x)
    (hθ₁ : columnAt (1 : Fin 2) θ = degenerateColumn 1 x)
    {κ₀ : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌} {κ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌}
    (hκ : cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ = κ₀) {Q : e ⟶ a} {v : g₀ ⟶ 𝟙 a}
    (hV : IsRowValue W u κ (Bicategory.whiskerLeft Q v ≫ (ρ_ Q).hom))
    (h : (targetMap hM hM' (Functor.curry.map ψ) (1 : ℕ)).map₂ (idleIso f₀ hx).hom =
      (targetMap hM hM' (Functor.curry.map ψ) (1 : ℕ)).map₂
        ((HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀) ≫ v)) :
    ∃ (Θ : ((labelCells M' (1 : ℕ) _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (τ : ((labelCells M' (1 : ℕ) _⦋1⦌) _⦋2⦌) _⦋0⦌),
      faceAt (SimplexCategory.δ (2 : Fin 3)) Θ = rowAt (SimplexCategory.σ (0 : Fin 1))
        ((boxValue (W ≫ Functor.whiskerLeft _ ψ) 1 0 0).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)) ∧
      faceAt (SimplexCategory.δ (0 : Fin 3)) Θ = imageAt (pinnedι _) (targetPin ψ θ) ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Θ =
        (boxValue (W ≫ Functor.whiskerLeft _ ψ) 1 1 0).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (0 : Fin 2)) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)) ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Θ =
        (boxValue (W ≫ Functor.whiskerLeft _ ψ) 1 1 0).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ) ∧
      rowAt (SimplexCategory.δ (2 : Fin 3)) τ = faceAt (SimplexCategory.δ (1 : Fin 3)) Θ ∧
      rowAt (SimplexCategory.δ (0 : Fin 3)) τ =
        (boxValue (W ≫ Functor.whiskerLeft _ ψ) 1 0 1).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ) ∧
      rowAt (SimplexCategory.δ (1 : Fin 3)) τ =
        (boxValue (W ≫ Functor.whiskerLeft _ ψ) 1 0 1).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)) ∧
      columnAt (0 : Fin 2) τ = degenerateColumn 2 (headValue (h₀ ≫ ψ.app _) 0) ∧
      columnAt (1 : Fin 2) τ = degenerateColumn 2 (imageAt (pinnedι _) (targetPin ψ x)) := by
  let Φ := targetMarkMap hM hM' (Functor.curry.map ψ) ((1 : ℕ) : SegalGamma)
  let T := targetMap hM hM' (Functor.curry.map ψ) ((1 : ℕ) : SegalGamma)
  have hu' : imageAt (pinnedι _) (targetPin ψ u) = headValue (h₀ ≫ ψ.app _) 0 :=
    (imageAt_targetPin ψ u).trans (congrArg (imageAt _) hu)
  have hx' : (T.map f₀).edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (targetPin ψ x) :=
    (congrArg (mapPoint Φ.space) hx).trans (levelMap_mapPoint Φ.space _ x).symm
  have hθs' : edgeSource (pinned (labelCells M' (1 : ℕ)) _⦋1⦌) (targetPin ψ θ) = (T.map f₀).edge :=
    (edgeSource_map _ θ).trans (congrArg _ hθs)
  have hθt' : edgeTarget (pinned (labelCells M' (1 : ℕ)) _⦋1⦌) (targetPin ψ θ) = (T.map g₀).edge :=
    (edgeTarget_map _ θ).trans (congrArg _ hθt)
  have hθ' : columnAt (0 : Fin 2) (targetPin ψ θ) = degenerateColumn 1 (targetPin ψ x) :=
    (columnAt_imageAt Φ.space _ θ).trans
      ((congrArg (imageAt _) hθ).trans (rowAt_imageAt Φ.space _ x).symm)
  have hV' : IsRowValue (W ≫ Functor.whiskerLeft _ ψ) (targetPin ψ u) κ
      (Bicategory.whiskerLeft (T.map Q) (T.map₂ v ≫ (T.mapId a).hom) ≫ (ρ_ (T.map Q)).hom) :=
    cast (congrArg (IsRowValue (W ≫ Functor.whiskerLeft _ ψ) (targetPin ψ u) κ)
      (targetHom_map_whiskerLeft_rightUnitor (Functor.curry.map ψ) rfl rfl Q v))
      (hV.map_target (hM' := hM') ψ rfl rfl rfl)
  have he : T.map₂ (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀) =
      (HoPoint.edgeHom (p := (T.map f₀).point) (q := (T.map g₀).point) (targetPin ψ θ) hθs' hθt' :
        T.map f₀ ⟶ T.map g₀) :=
    mapCell_edgeHom (hW := (isMarked_label hM ((1 : ℕ) : SegalGamma)).isPinned)
      (hW' := (isMarked_label hM' ((1 : ℕ) : SegalGamma)).isPinned) Φ.space rfl rfl θ hθs hθt
  have hθ₁' : columnAt (1 : Fin 2) (targetPin ψ θ) = degenerateColumn 1 (targetPin ψ x) :=
    (columnAt_imageAt Φ.space _ θ).trans
      ((congrArg (imageAt _) hθ₁).trans (rowAt_imageAt Φ.space _ x).symm)
  refine exists_exactCube_of_rowValue hMF (hW.map_target ψ) hu' hx' (targetPin ψ θ) hθs' hθt' hθ'
    hθ₁' hκ hV' ((map₂_idleIso Φ hx).symm.trans ?_)
  rw [← he]
  exact (congrArg (· ≫ (T.mapId a).hom) (h.trans (T.map₂_comp _ v))).trans (Category.assoc _ _ _)

end FusionFieldTheory.BicatCoslice

end
