/-
Rows moved along paths of curves, with their boundaries over two labels.
-/
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Units
import Canon.FusionFieldTheory.Proofs.Extension.RowImage
import Canon.FusionFieldTheory.Proofs.Extension.SignRows
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedSnake

/-!
# Moving the row of an elbow along a path of curves

When the first cut of a path of curves is the fold of a path over two labels, a row pinned at the
fold moves along it to one pinned at the fold, and its value moves by the image of the cell of the
boundaries over two labels.  So folded snakes of the moved value are folded snakes of the value.

## Main results

* `FusionFieldTheory.Extension.IsBoundaryIso.map_label`, `exists_isBoundaryIso`: cells of paths of
  boundaries.
* `FusionFieldTheory.Extension.exists_movedRow`: **the moved row**.
* `FusionFieldTheory.UnderUnits.HasFoldedSnake.of_iso`: moving the pairing.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

namespace UnderUnits

universe u

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- The image of an invertible cell of boundaries. -/
theorem push_map_cellIso {k k' : SegalGamma} (g : k ⟶ k') {x : LabelBicat hC k}
    {a : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) {F F' : U k ⟶ x} (w : F ≅ F') :
    (push hU g).map (BicatCoslice.cellIso w).hom =
      eqToHom (push_obj_mk hU g hx F) ≫
        (BicatCoslice.cellIso ((labelHom hC g (hU g) hx).mapIso w)).hom ≫
        eqToHom (push_obj_mk hU g hx F').symm := by
  have key : ∀ (v : LabelBicat hC k') (ho : (labelMap hC g).obj (U k) = v)
      (p : (BicatCoslice.map (labelMap hC g) ho).obj (⟨x, F⟩ : BicatCoslice (U k)) =
        ⟨a, (labelHom hC g ho hx).obj F⟩)
      (q : (BicatCoslice.map (labelMap hC g) ho).obj (⟨x, F'⟩ : BicatCoslice (U k)) =
        ⟨a, (labelHom hC g ho hx).obj F'⟩),
      (BicatCoslice.map (labelMap hC g) ho).map (BicatCoslice.cellIso w).hom =
        eqToHom p ≫ (BicatCoslice.cellIso ((labelHom hC g ho hx).mapIso w)).hom ≫
          eqToHom q.symm := by
    rintro v rfl p q
    subst hx
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine BicatCoslice.homMk_eq ((labelMap hC g).mapId x) ?_
    show _ = ((labelMap hC g).mapComp F (𝟙 x)).inv ≫ (labelMap hC g).map₂ ((ρ_ F).hom ≫ w.hom)
    simp [labelHom]
    rfl
  exact key _ (hU g) (push_obj_mk hU g hx F) (push_obj_mk hU g hx F')

variable {hU}

/-- A folded snake moves along an isomorphism of pairings. -/
theorem HasFoldedSnake.of_iso {P P' : BicatCoslice (U twoLabel)} (i : P ≅ P')
    {ε : (push hU gammaFold).obj P' ⟶ base oneLabel} (h : HasFoldedSnake hU P' ε) :
    HasFoldedSnake hU P ((push hU gammaFold).map i.hom ≫ ε) := by
  obtain ⟨T, S, S', f, g, r, j, ⟨k⟩, hS, hf, hg, hfg, hcap⟩ := h
  refine ⟨T, S, S', f, g, r ≪≫ i.symm, j,
    ⟨k ≪≫ ((push hU fstLabel).mapIso i).symm⟩, hS, hf, hg, hfg, hcap.trans ?_⟩
  simp [← Functor.map_comp_assoc]

/-- A folded snake moves along an isomorphism of pairings, with the components exchanged. -/
theorem HasFoldedSnake.of_iso_swap {P P' : BicatCoslice (U twoLabel)} (i : P ≅ P')
    {ε : (push hU gammaFold).obj P' ⟶ base oneLabel}
    (h : HasFoldedSnake hU ((push hU TensorObj.swapLabel).obj P')
      (eqToHom (push_swap_gammaFold hU P') ≫ ε)) :
    HasFoldedSnake hU ((push hU TensorObj.swapLabel).obj P)
      (eqToHom (push_swap_gammaFold hU P) ≫ (push hU gammaFold).map i.hom ≫ ε) := by
  have e := push_map_push hU (g := TensorObj.swapLabel) (g' := gammaFold) (h := gammaFold)
    (SegalGamma.hom_ext (by decide +revert)) i.hom
  have := HasFoldedSnake.of_iso ((push hU TensorObj.swapLabel).mapIso i) h
  rw [Functor.mapIso_hom, e] at this
  simpa using this

end UnderUnits

namespace Extension

open SimplexCategory (σ δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {m m' : ℕ}

/-- The cells of paths of boundaries are carried by maps of labels. -/
theorem IsBoundaryIso.map_label (g : @Quiver.Hom SegalGamma _ m m')
    {u : levelPoint (pinned (labelCells M m)) 0} {u' : levelPoint (pinned (labelCells M m')) 0}
    (hu : labelPin g u = u') {e a : LabelBicat hM m} {e' a' : LabelBicat hM m'}
    (he : (labelMap hM g).obj e = e') (ha : (labelMap hM g).obj a = a')
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌} {x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌}
    {Fa Fa' : e ⟶ a} {w : Fa ≅ Fa'} (h : IsBoundaryIso W u κ x w) :
    IsBoundaryIso W u' (labelCut g κ) (labelPin g x) ((labelHom hM g he ha).mapIso w) := by
  obtain ⟨E, hE, he'⟩ := h
  refine ⟨labelPin g E, ?_, ?_⟩
  · have h' := hE.map_label g
    show IsPinnedBox W _ _ _
    rw [← labelCut_cutsAt]
    convert h' using 1
    funext i
    fin_cases i
    · exact (((congrArg (((pinned (labelCells M m') _⦋0⦌) _⦋0⦌).σ 0) hu).symm).trans
        (SSet.σ_naturality_apply _ 0 u).symm)
    · rfl
  · refine (cellArrowOf_labelHom hM g he ha w.hom).trans ((congrArg (HoArrow.map _) he').trans
      ((CobordismGeneral.Exchange.map_pathArrow_constMap _ _).trans ?_))
    exact congrArg (fun t ↦ (pathArrow t).map (constMap (pinned (labelCells M m') _⦋1⦌)))
      (SSet.yonedaEquiv_symm_comp _ _)

variable {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    M.obj (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- A path of cuts with a path of pins has an invertible cell between the boundaries at its
ends. -/
theorem exists_isBoundaryIso (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {e a : LabelBicat hM m}
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌} {x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌}
    (hx : imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋1⦌) κ) {Fa Fa' : e ⟶ a}
    (hFa : IsBoundary W u ((F.obj (lineIndex m ⦋0⦌)).δ 1 κ)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 1 x) Fa.edge)
    (hFa' : IsBoundary W u ((F.obj (lineIndex m ⦋0⦌)).δ 0 κ)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 0 x) Fa'.edge) :
    ∃ w : Fa ≅ Fa', IsBoundaryIso W u κ x w := by
  obtain ⟨E, hE⟩ := exists_isPinnedBox (a := 0) (b := 0) hW (cutsAt (σ (0 : Fin 1)) κ)
    ![stillPin u, x] (imageAt_stillPin hu) (Fin.forall_fin_one.2 (hx.trans
      (congrArg ((curveCells φ m 0 0).app (op ⦋1⦌)) ((cutsAt_cutsAt _ _ κ).trans
        ((congrArg (cutsAt · κ) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id κ))).symm)))
  have hend : ∀ (d : Fin 2) {G : e ⟶ a}, IsBoundary W u ((F.obj (lineIndex m ⦋0⦌)).δ d κ)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ d x) G.edge →
      ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ d E = G.edge := by
    intro d G hG
    refine IsPinnedBox.unique ?_ hG
    convert hE.δ d using 1
    · exact SSet.δ_naturality_apply _ d κ
    · funext i
      fin_cases i
      exacts [(δ_stillPin u d).symm, rfl]
  let Z := pinned (labelCells M m) _⦋1⦌
  let P := SSet.yonedaEquiv.symm E
  have h₁ : intervalVertex 0 ≫ P = SSet.const ((Z _⦋0⦌).δ 1 E) := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₂ : intervalVertex 1 ≫ P = SSet.const ((Z _⦋0⦌).δ 0 E) := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq ((pathArrow P).map (constMap Z))
    (p := Fa.point) (q := Fa'.point)
    ((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv h₁).trans
      ((SSet.yonedaEquiv_const _).trans (hend 1 hFa))))
    ((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv h₂).trans
      ((SSet.yonedaEquiv_const _).trans (hend 0 hFa'))))
  have := isIso_of_arrow_pathArrow w _ hw
  exact ⟨isoOfCell (asIso w), E, hE, hw⟩

variable {h₀ : ∀ m : ℕ, MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    M.obj (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0))}
  {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  (hW : ∀ m : ℕ, IsStrictBoundary φ W m (h₀ m))
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0}
  (hu : ∀ m, imageAt (pinnedι _) (u m) = headValue (h₀ m) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include hW hu hue huN in
/-- **The moved row.** Along a path of curves whose first cut is the fold of a path over two
labels, a row pinned at the fold moves to one pinned at the fold, and its value by the image of an
invertible cell over two labels. -/
theorem exists_movedRow (κ₁ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋1⦌)
    (γ : (F.obj (lineIndex 2 ⦋0⦌)) _⦋1⦌)
    (hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ₁ = labelCut gammaFold γ)
    {aP : LabelBicat hM twoLabel} {xP : levelPoint (pinned (labelCells M 2)) 0}
    {FP : U twoLabel ⟶ aP}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells φ 2 0 0).app (op ⦋0⦌) ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 γ))
    (hxPa : markOf (pinnedMark _) xP = aP.mark)
    (hFP : IsBoundary W (u 2) ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 γ) xP FP.edge)
    {a o : LabelBicat hM oneLabel} (ha : (labelMap hM gammaFold).obj aP = a) {R : a ⟶ o}
    {Fo : U oneLabel ⟶ o}
    (hR : mapPoint (pinnedι _) R.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 κ₁))
    (hR₀ : startOf R.edge = labelPin gammaFold xP)
    {V : (labelHom hM gammaFold (hU _) ha).obj FP ≫ R ⟶ Fo}
    (hV : IsRowValue W (u 1) ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 κ₁) V) :
    ∃ (xP' : levelPoint (pinned (labelCells M 2)) 0) (FP' : U twoLabel ⟶ aP) (w : FP ≅ FP')
      (R' : a ⟶ o) (Fo' : U oneLabel ⟶ o) (wo : Fo ≅ Fo')
      (V' : (labelHom hM gammaFold (hU _) ha).obj FP' ≫ R' ⟶ Fo'),
      imageAt (pinnedι _) xP' =
          (curveCells φ 2 0 0).app (op ⦋0⦌) ((F.obj (lineIndex 2 ⦋0⦌)).δ 0 γ) ∧
      markOf (pinnedMark _) xP' = aP.mark ∧
      IsBoundary W (u 2) ((F.obj (lineIndex 2 ⦋0⦌)).δ 0 γ) xP' FP'.edge ∧
      mapPoint (pinnedι _) R'.edge =
          (curveCells φ 1 1 0).app (op ⦋0⦌) ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 κ₁) ∧
      startOf R'.edge = labelPin gammaFold xP' ∧
      IsRowValue W (u 1) ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 κ₁) V' ∧
      eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V =
        (UnderUnits.push hU gammaFold).map (BicatCoslice.cellIso w).hom ≫
          eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP') ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP'⟩)
            (Y := (⟨o, Fo'⟩ : BicatCoslice (U oneLabel))) R' V' ≫
          (BicatCoslice.cellIso wo).inv := by
  -- the paths of pins
  let P₂ := ((pinnedι (labelCells M 2)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration P₂ :=
    fibration_pinnedι_app (isSegalSpace_cells_row hM twoLabel) (op ⦋0⦌) (op ⦋0⦌)
  let P₁ := ((pinnedι (labelCells M 1)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration P₁ :=
    fibration_pinnedι_app (isSegalSpace_cells_row hM oneLabel) (op ⦋0⦌) (op ⦋0⦌)
  have hd : ∀ (m : ℕ) (d : Fin 2) (c : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌),
      ((labelCells M m _⦋0⦌) _⦋0⦌).δ d ((curveCells φ m 0 0).app (op ⦋1⦌) c) =
        (curveCells φ m 0 0).app (op ⦋0⦌) ((F.obj (lineIndex m ⦋0⦌)).δ d c) := fun m d c ↦
    (NatTrans.naturality_apply (curveCells φ m 0 0) (δ d).op _).symm
  obtain ⟨γx, hx₁, hx⟩ := Canon.exists_lift_edge P₂ xP 1
    ((curveCells φ 2 0 0).app (op ⦋1⦌) γ) ((hd 2 1 γ).trans hxP.symm)
  obtain ⟨hRs, hRe⟩ := imageAt_ends_of_row hR
  have hcd : ∀ (d v : Fin 2), (F.obj (lineIndex 1 ⦋0⦌)).δ d (cutsAt (const ⦋0⦌ ⦋1⦌ v) κ₁) =
      cutsAt (const ⦋0⦌ ⦋1⦌ v) ((F.obj (lineIndex 1 ⦋1⦌)).δ d κ₁) := fun d v ↦
    (SSet.δ_naturality_apply _ d κ₁).symm
  obtain ⟨γy, hy₁, hy⟩ := Canon.exists_lift_edge P₁ (endOf R.edge) 1
    ((curveCells φ 1 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ₁))
    ((hd 1 1 _).trans ((congrArg _ (hcd 1 1)).trans hRe.symm))
  have hend₂ : ∀ d, imageAt (pinnedι _) (((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ d γx) =
      (curveCells φ 2 0 0).app (op ⦋0⦌) ((F.obj (lineIndex 2 ⦋0⦌)).δ d γ) := fun d ↦
    (SSet.δ_naturality_apply P₂ d γx).trans ((congrArg _ hx).trans (hd 2 d γ))
  have hend₁ : ∀ d, imageAt (pinnedι _) (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).δ d γy) =
      (curveCells φ 1 0 0).app (op ⦋0⦌)
        (cutsAt (const ⦋0⦌ ⦋1⦌ 1) ((F.obj (lineIndex 1 ⦋1⦌)).δ d κ₁)) := fun d ↦
    (SSet.δ_naturality_apply P₁ d γy).trans
      ((congrArg _ hy).trans ((hd 1 d _).trans (congrArg _ (hcd d 1))))
  set xP' := ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 0 γx with hxP'
  have hxa' : markOf (pinnedMark _) xP' = aP.mark :=
    (IsMarked.mark_eq_of_π₀_eq _ (SSet.π₀.sound (SSet.Edge.mk' γx)).symm).trans (hx₁ ▸ hxPa)
  set y' := ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).δ 0 γy with hy'
  have hya' : markOf (pinnedMark _) y' = o.mark :=
    (IsMarked.mark_eq_of_π₀_eq _ (SSet.π₀.sound (SSet.Edge.mk' γy)).symm).trans (hy₁ ▸ R.end_eq)
  -- the moved row
  have hc₀ : ∀ d, cutsAt (const ⦋0⦌ ⦋1⦌ 0) ((F.obj (lineIndex 1 ⦋1⦌)).δ d κ₁) =
      labelCut gammaFold ((F.obj (lineIndex 2 ⦋0⦌)).δ d γ) := fun d ↦
    (hcd d 0).symm.trans ((congrArg _ hcut).trans
      (SSet.δ_naturality_apply (F.map (labelLine gammaFold ⦋0⦌)) d γ).symm)
  obtain ⟨R', hR', hR'₀, hR'₁⟩ := exists_rowWithPins (φ := φ) (a := a) (b := o)
    ((F.obj (lineIndex 1 ⦋1⦌)).δ 0 κ₁) (x := labelPin gammaFold xP') (y := y')
    ((imageAt_labelPin_eq gammaFold (hend₂ 0)).trans (congrArg _ (hc₀ 0).symm)) (hend₁ 0)
    (markOf_labelPin gammaFold ha hxa') hya'
  obtain ⟨FP', hFP'⟩ := exists_isBoundary (a := aP) (hW 2) (hu 2) (hue 2) (hend₂ 0) hxa'
  obtain ⟨Fo', hFo'⟩ := exists_isBoundary (a := o) (hW 1) (hu 1) (hue 1) (hend₁ 0) hya'
  obtain ⟨V', hV'⟩ := exists_isRowValue (R := R') (hW 1) (hu 1) hR'
    (by rw [hR'₀, hc₀]; exact hFP'.map_labelHom gammaFold (huN gammaFold) (hU _) ha)
    (by rw [hR'₁]; exact hFo')
  -- the path of rows
  have hcol : ∀ v : Fin 2,
      columnAt v (W := labelCells M 1) (a := 1) ((curveCells φ 1 1 0).app (op ⦋1⦌) κ₁) =
      (curveCells φ 1 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ v) κ₁) := fun v ↦
    congrArg (fun t : F.obj (lineIndex 1 ⦋1⦌) ⟶ _ ↦ t.app (op ⦋1⦌) κ₁)
      (curveCells_map φ (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))
  have hlab : imageAt (pinnedι _) (labelPin gammaFold γx) =
      (curveCells φ 1 0 0).app (op ⦋1⦌) (labelCut gammaFold γ) :=
    (imageAt_labelPin gammaFold γx).trans ((congrArg (imageAt _) hx).trans
      (congrArg (fun t : F.obj (lineIndex 2 ⦋0⦌) ⟶ _ ↦ t.app (op ⦋1⦌) γ)
        (curveCells_label gammaFold 0 0)))
  have hδl : ∀ d, ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).δ d (labelPin gammaFold γx) =
      labelPin gammaFold (((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ d γx) := fun d ↦
    (SSet.δ_naturality_apply (((labelSpace gammaFold).app _).app _) d γx).symm
  have hst : ∀ r : levelPoint (pinned (labelCells M 1)) 1,
      columnAt 0 r = startOf r ∧ columnAt 1 r = endOf r :=
    fun r ↦ levelMap_const_edge r
  obtain ⟨Γ, hΓ, hΓv, hΓe⟩ := exists_pinned_gridPath (Y := labelCells M 1)
    ((curveCells φ 1 1 0).app (op ⦋1⦌) κ₁) ![labelPin gammaFold γx, γy]
    (Fin.forall_fin_two.2 ⟨hlab.trans ((congrArg _ hcut).symm.trans (hcol 0).symm),
      hy.trans (hcol 1).symm⟩)
    ![R'.edge, R.edge]
    (Fin.forall_fin_two.2 ⟨(NatTrans.naturality_apply _ (δ (0 : Fin 2)).op _).symm.trans hR'.symm,
      (NatTrans.naturality_apply _ (δ (1 : Fin 2)).op _).symm.trans hR.symm⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨(hδl 0).trans (hR'₀.symm.trans (hst _).1.symm), hR'₁.symm.trans (hst _).2.symm⟩,
      Fin.forall_fin_two.2 ⟨((hδl 1).trans (congrArg _ hx₁)).trans
        (hR₀.symm.trans (hst _).1.symm), hy₁.trans (hst _).2.symm⟩⟩)
  obtain ⟨wa, wb, hwa, -, h⟩ := hV.homMk_path (hW 1) (hu 1) rfl rfl Γ hΓ (hΓe 1) (hΓe 0) hV'
  -- the cell over two labels
  obtain ⟨w, hw⟩ := exists_isBoundaryIso (hW 2) (hu 2) hx (hx₁.symm ▸ hFP) hFP'
  have hwa' : wa = (labelHom hM gammaFold (hU _) ha).mapIso w := by
    refine hwa.unique ?_
    rw [show columnAt 0 Γ = labelPin gammaFold γx from hΓv 0, hcut]
    exact hw.map_label gammaFold (huN gammaFold) (hU _) ha
  refine ⟨xP', FP', w, R', Fo', wb, V', hend₂ 0, hxa', hFP', hR', hR'₀, hV', ?_⟩
  subst hwa'
  rw [UnderUnits.push_map_cellIso hU gammaFold ha w, (Iso.eq_comp_inv _).2 h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Extension

end FusionFieldTheory
