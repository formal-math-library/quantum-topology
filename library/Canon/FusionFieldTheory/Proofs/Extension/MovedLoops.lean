/-
Values on rows which absorb the cells of a loop of their first cut.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RecolouredRows

/-!
# Moved loops

A loop of rows whose cells stand still, whose first cut is the fold of a loop over two labels and
whose last cut has identity cell, carries the value on its row to itself. So this value absorbs the
tensor of the inverses of the cells of the loop at the two labels.

## Main results

* `FusionFieldTheory.Extension.IsRowValue.exists_absorbed_loop`: **absorbed loops.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {u₁ : levelPoint (pinned (labelCells M 1)) 0} {u₂ : levelPoint (pinned (labelCells M 2)) 0}

/-- **Absorbed loops.** Along a loop of rows with still cells whose first cut is the fold of a loop
over two labels with still cells, and whose last cut has identity cell, the value on the row
absorbs the tensor of the inverses of the cells of the loop at the two labels. -/
theorem IsRowValue.exists_absorbed_loop
    (hW₁ : IsStrictBoundary φ W 1 h₁) (hW₂ : IsStrictBoundary φ W 2 h₂)
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    {γ : (F.obj (lineIndex 2 ⦋0⦌)) _⦋1⦌} {z : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌}
    (hγ : ∀ d, (F.obj (lineIndex 2 ⦋0⦌)).δ d γ = z)
    (hγs : (curveCells φ 2 0 0).app (op ⦋1⦌) γ =
      ((labelCells M 2 _⦋0⦌) _⦋0⦌).σ 0 ((curveCells φ 2 0 0).app (op ⦋0⦌) z))
    {κ₁ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋1⦌} {κ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌}
    (hκ : ∀ d, (F.obj (lineIndex 1 ⦋1⦌)).δ d κ₁ = κ)
    (hκs : (curveCells φ 1 1 0).app (op ⦋1⦌) κ₁ =
      ((labelCells M 1 _⦋1⦌) _⦋0⦌).σ 0 ((curveCells φ 1 1 0).app (op ⦋0⦌) κ))
    (hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ₁ = labelCut gammaFold γ)
    {xP : levelPoint (pinned (labelCells M 2)) 0}
    (hxP : imageAt (pinnedι _) xP = (curveCells φ 2 0 0).app (op ⦋0⦌) z)
    {e₁ e₂ e a₁ a₂ a o : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM a₁ a₂ a) {Fm : t.pair ⟶ t'.pair} (hFm : IsBoundary W u₂ z xP Fm.edge)
    {G : a ⟶ o} (hG : mapPoint (pinnedι _) G.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) κ)
    (hGs : startOf G.edge = labelPin gammaFold xP) {F₂ : e ⟶ o}
    {Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ G ⟶ F₂}
    (hVg : IsRowValue W u₁ κ Vg)
    (hlast : IsBoundaryIso W u₁ (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ₁)
      (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (endOf G.edge)) (Iso.refl F₂)) :
    ∃ (w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
        (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm)
      (w₂ : (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm ≅
        (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm),
      IsBoundaryIso W u₁ (labelCut fstLabel γ)
          (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP)) w₁ ∧
        IsBoundaryIso W u₁ (labelCut sndLabel γ)
          (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin sndLabel xP)) w₂ ∧
        (((TensorObj.pairIso t t').app Fm).inv ≫
          (TensorObj.tensor t t').map (Prod.mkHom w₁.inv w₂.inv) ≫
            ((TensorObj.pairIso t t').app Fm).hom) ▷ G ≫ Vg = Vg := by
  set γx := ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).σ 0 xP with hγx
  have hends : ∀ d : Fin 2, ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ d γx = xP := by
    intro d
    fin_cases d
    exacts [SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _,
      SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _]
  set Γ := ((pinned (labelCells M 1) _⦋1⦌) _⦋0⦌).σ 0 G.edge
  have himg : imageAt (pinnedι _) γx = (curveCells φ 2 0 0).app (op ⦋1⦌) γ :=
    (SSet.σ_naturality_apply _ 0 xP).trans ((congrArg _ hxP).trans hγs.symm)
  have hΓ : imageAt (pinnedι _) Γ = (curveCells φ 1 1 0).app (op ⦋1⦌) κ₁ :=
    (SSet.σ_naturality_apply _ 0 G.edge).trans ((congrArg _ hG).trans hκs.symm)
  have hcol : ∀ i : Fin 2, columnAt i Γ =
      ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (levelMap (const ⦋0⦌ ⦋1⦌ i) G.edge) :=
    fun i ↦ SSet.σ_naturality_apply _ 0 G.edge
  -- the cell of the path of boundaries at the two labels
  obtain ⟨w, hw⟩ := exists_isBoundaryIso hW₂ hu₂ himg (Fa := Fm) (Fa' := Fm)
    (by rw [hγ, hends]; exact hFm) (by rw [hγ, hends]; exact hFm)
  have hpin : ∀ g : @Quiver.Hom HigherCat.SegalGamma _ (2 : ℕ) (1 : ℕ), labelPin g γx =
      ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin g xP) := fun g ↦
    SSet.σ_naturality_apply _ 0 xP
  refine ⟨_, _, hpin fstLabel ▸ hw.map_label fstLabel hfst t.fst_eq t'.fst_eq,
    hpin sndLabel ▸ hw.map_label sndLabel hsnd t.snd_eq t'.snd_eq, ?_⟩
  -- the value along the loop
  obtain ⟨wa, η, wb, hwa, hwb, hη, h⟩ := hVg.path hW₁ hu₁ (hκ 1) (hκ 0) Γ hΓ (R := G) (R' := G)
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _) (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
    hVg
  obtain rfl : η = Iso.refl G := by
    refine Iso.ext (HoPoint.arrow_injective (hη.trans ?_))
    rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    exact (HoPoint.arrow_id G.point).symm
  obtain rfl : wb = Iso.refl F₂ := by
    refine hwb.unique ?_
    rw [hcol, (levelMap_const_edge _).2]
    exact hlast
  obtain rfl : wa = (labelHom hM gammaFold t.fold_eq t'.fold_eq).mapIso w := by
    refine hwa.unique ?_
    rw [hcut, hcol, (levelMap_const_edge _).1, hGs, ← hpin]
    exact hw.map_label gammaFold hfold t.fold_eq t'.fold_eq
  have hpair : ((labelHom hM gammaFold t.fold_eq t'.fold_eq).mapIso w).inv =
      ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom
          ((labelHom hM fstLabel t.fst_eq t'.fst_eq).mapIso w).inv
          ((labelHom hM sndLabel t.snd_eq t'.snd_eq).mapIso w).inv) ≫
        ((TensorObj.pairIso t t').app Fm).hom :=
    ((Iso.inv_comp_eq _).2 ((TensorObj.pairIso t t').hom.naturality w.inv)).symm
  rw [← hpair]
  replace h : Vg = (((labelHom hM gammaFold t.fold_eq t'.fold_eq).mapIso w).hom ▷ G) ≫ Vg := by
    simpa using h
  exact (congrArg (_ ▷ G ≫ ·) h).trans (by
    rw [← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Category.id_comp])

end FusionFieldTheory.Extension
