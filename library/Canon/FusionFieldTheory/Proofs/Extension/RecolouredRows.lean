/-
The values on rows cut in two whose second part is recoloured along a path.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowMove
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting
import Canon.FusionFieldTheory.Proofs.Extension.StillFrames

/-!
# Recoloured rows

A row is cut in two at the image of a cut under a map of labels, and a path of second parts keeps
the pins of that cut along the image of a path with an invertible cell `w` of boundaries. Then the
value on the recoloured row is that of the original parts pasted with the image of the inverse of
`w` between them, up to the cell of the path of the second parts and that of its last cut.

## Main results

* `FusionFieldTheory.Extension.IsRowValue.eq_comp_recoloured`: **recoloured rows.**
* `FusionFieldTheory.Extension.IsBoundaryIso.fold_inv_eq_of_still`: a cell over two labels with
  still second factor folds to the tensor of its first factor with the identity.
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
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {m m' : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m' (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0} {u' : levelPoint (pinned (labelCells M m')) 0}

/-- **Recoloured rows.** Along a path of second parts over the image of a path of cuts with cell
`w`, the value on the row cut in two is that of the first part followed by the image of `w⁻¹`,
beside the original second part, pasted with the value on the latter. -/
theorem IsRowValue.eq_comp_recoloured (hW : IsStrictBoundary φ W m' h₀)
    (hu' : imageAt (pinnedι _) u' = headValue h₀ 0) (g : @Quiver.Hom SegalGamma _ m m')
    (hgu : labelPin g u = u') {κ₁ : (F.obj (lineIndex m' ⦋1⦌)) _⦋1⦌}
    {κ : (F.obj (lineIndex m' ⦋2⦌)) _⦋0⦌}
    (hκ₁ : (F.obj (lineIndex m' ⦋1⦌)).δ 0 κ₁ = cutsAt (δ (0 : Fin 3)) κ)
    {γ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌}
    (hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ₁ = labelCut g γ)
    {Γ : ((pinned (labelCells M m') _⦋1⦌) _⦋0⦌) _⦋1⦌}
    (hΓ : imageAt (pinnedι _) Γ = (curveCells φ m' 1 0).app (op ⦋1⦌) κ₁)
    {γx : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌} (hcol : columnAt 0 Γ = labelPin g γx)
    {e₀ a₀ : LabelBicat hM m} {e s a o : LabelBicat hM m'} (he : (labelMap hM g).obj e₀ = e)
    (ha : (labelMap hM g).obj a₀ = a) {f : s ⟶ a} {G G' : a ⟶ o} {l : s ⟶ o}
    (hG : ((pinned (labelCells M m') _⦋1⦌) _⦋0⦌).δ 1 Γ = G.edge)
    (hG' : ((pinned (labelCells M m') _⦋1⦌) _⦋0⦌).δ 0 Γ = G'.edge)
    {P : levelPoint (pinned (labelCells M m')) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m' 2 0).app (op ⦋0⦌) κ)
    (hf : edgeOf _ P 0 1 = f.edge) (hg : edgeOf _ P 1 2 = G'.edge) (hl : edgeOf _ P 0 2 = l.edge)
    {Fm : e₀ ⟶ a₀} {w : Fm ≅ Fm} (hw : IsBoundaryIso W u γ γx w)
    {F₀ : e ⟶ s} {F₂ F₂' : e ⟶ o}
    {Vf : F₀ ≫ f ⟶ (labelHom hM g he ha).obj Fm} {Vl : F₀ ≫ l ⟶ F₂'}
    {Vg : (labelHom hM g he ha).obj Fm ≫ G ⟶ F₂}
    {Vg' : (labelHom hM g he ha).obj Fm ≫ G' ⟶ F₂'}
    (hVf : IsRowValue W u' (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u' ((F.obj (lineIndex m' ⦋1⦌)).δ 1 κ₁) Vg)
    (hVg' : IsRowValue W u' (cutsAt (δ (0 : Fin 3)) κ) Vg')
    (hVl : IsRowValue W u' (cutsAt (δ (1 : Fin 3)) κ) Vl) :
    ∃ (η : G ≅ G') (wb : F₂ ≅ F₂'),
      IsBoundaryIso W u' (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ₁) (columnAt 1 Γ) wb ∧
      HoPoint.arrow (p := G.point) (q := G'.point) η.hom =
        (pathArrow (SSet.yonedaEquiv.symm Γ)).map (constMap (pinned (labelCells M m') _⦋1⦌)) ∧
      Vl = F₀ ◁ ((isoOfCell (rowComp hf hg hl)).hom ≫ f ◁ η.inv) ≫ (α_ F₀ f G).inv ≫
        (Vf ≫ ((labelHom hM g he ha).mapIso w).inv) ▷ G ≫ Vg ≫ wb.hom := by
  obtain ⟨wa, η, wb, hwa, hwb, hη, h⟩ := hVg.path hW hu' rfl hκ₁ Γ hΓ hG hG' hVg'
  obtain rfl : wa = (labelHom hM g he ha).mapIso w := by
    refine hwa.unique ?_
    rw [hcol, hcut]
    exact hw.map_label g hgu he ha
  refine ⟨η, wb, hwb, hη, (IsRowValue.comp hW hu' hP hf hg hl hVf hVg' hVl).trans ?_⟩
  rw [h, Bicategory.comp_whiskerRight, Category.assoc, ← Bicategory.comp_whiskerRight_assoc]
  simp [← Bicategory.whisker_exchange_assoc]

/-- **Cells with still second factor.** When the second factor of a path of cuts and pins over
two labels stands still, the fold of the inverse of its cell is the tensor of that of the first
factor with the identity, read through the pairing. -/
theorem IsBoundaryIso.fold_inv_eq_of_still {u : levelPoint (pinned (labelCells M 2)) 0}
    {u₁ : levelPoint (pinned (labelCells M 1)) 0} (hu₁ : labelPin fstLabel u = u₁)
    (hu₂ : labelPin sndLabel u = u₁) {a b c a' b' c' : LabelBicat hM oneLabel}
    (t : TensorObj hM a b c) (t' : TensorObj hM a' b' c')
    {γ : (F.obj (lineIndex 2 ⦋0⦌)) _⦋1⦌}
    {γx : ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌) _⦋1⦌} {Fm : t.pair ⟶ t'.pair} {w : Fm ≅ Fm}
    (hw : IsBoundaryIso W u γ γx w)
    {w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
      (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm}
    (hw₁ : IsBoundaryIso W u₁ (labelCut fstLabel γ) (labelPin fstLabel γx) w₁)
    {κ₀ : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌} {p : levelPoint (pinned (labelCells M 1)) 0}
    (hb : IsBoundary W u₁ κ₀ p ((labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm).edge)
    (hγ : labelCut sndLabel γ = (F.obj (lineIndex 1 ⦋0⦌)).σ 0 κ₀)
    (hγx : labelPin sndLabel γx = ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 p) :
    ((labelHom hM gammaFold t.fold_eq t'.fold_eq).mapIso w).inv =
      ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom w₁.inv (𝟙 _)) ≫
        ((TensorObj.pairIso t t').app Fm).hom := by
  have h₁ := (hw.map_label fstLabel hu₁ t.fst_eq t'.fst_eq).unique hw₁
  have h₂ := (hw.map_label sndLabel hu₂ t.snd_eq t'.snd_eq).unique
    (isBoundaryIso_refl_of_still (q := 𝟙 F) (W₀ := W) hb hγ hγx)
  have hmap : (TensorObj.pairFun t t').map w.inv = Prod.mkHom w₁.inv (𝟙 _) :=
    Prod.ext (congrArg Iso.inv h₁) (congrArg Iso.inv h₂)
  rw [← hmap]
  exact ((Iso.inv_comp_eq _).2 ((TensorObj.pairIso t t').hom.naturality w.inv)).symm

end FusionFieldTheory.Extension
