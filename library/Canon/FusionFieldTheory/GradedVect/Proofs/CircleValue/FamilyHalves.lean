/-
The values of one family on the two halves of the cut circle of the selected boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FamilyRestriction
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedHx
import Canon.FusionFieldTheory.Proofs.Extension.RowRepins
import Canon.FusionFieldTheory.Proofs.Extension.RowRestrict

/-!
# The halves of a family

A family of boundaries on collapsed curves, in the power of a target by its parameters, has one
boundary at both ends of the cut circle of the selected boundary, which comes from no labels and
so is invertible, and one at the middle. Its value on the arc of the square of the cap is the
pasting of its values on the two halves, and restricts along every map of parameters to the value
of the restricted family.

## Main results

* `FusionFieldTheory.Extension.IsBoundary.isInvertible_of_labelCut`: boundaries from no labels.
* `FusionFieldTheory.CircleValue.exists_familyHalves`: **the halves of a family.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed Limits Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Extension

open SimplexCategory (σ δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a : LabelBicat hM m}
  {u x : levelPoint (pinned (labelCells M m)) 0}

/-- **A boundary at a curve which comes from no labels is invertible.** -/
theorem IsBoundary.isInvertible_of_labelCut (g : @Quiver.Hom SegalGamma _ (0 : ℕ) m)
    {c : (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌} {E : e ⟶ a}
    (hE : IsBoundary W u (labelCut g c) x E.edge) : IsInvertible E := by
  let T := Bridge.cellsMap 1 ((Functor.curry.obj M).map g)
  let y : levelPoint (labelCells M 0) 1 :=
    (boxValue W 0 0 0).app (op ⦋0⦌) (cutsAt (σ (0 : Fin 1)) c)
  have hy : mapPoint (pinnedι _) E.edge = mapPoint T y := by
    refine hE.image.trans (Eq.symm ?_)
    rw [← labelCut_cutsAt]
    change imageAt T y = _
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (cutsAt (σ (0 : Fin 1)) c))
      (CircleValue.shiftedValue_label W g 0 0)).trans ?_
    refine congrArg (fun t ↦ ((F.map t) ≫ boxValue W m 0 0).app (op ⦋0⦌) _) ?_
    exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦ Codiagonal.join_hom_ext
      ((Codiagonal.inRight_joinMap _ _).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm))
      ((Codiagonal.inLeft_joinMap _ _).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm))))
  have := subsingleton_π₀_gammaZero hM (op (cellIndex 1 0))
  refine isInvertible_of_π₀_mk_eq_σ E (mapPoint T (startOf y)) ?_
  rw [hy, levelMap_mapPoint]
  exact π₀_mk_app_eq ((T.app (op ⦋1⦌)).app (op ⦋0⦌))
    (Subsingleton.elim (α := SSet.π₀ (((Functor.curry.obj M).obj (0 : ℕ)).obj
      (op (cellIndex 1 0)))) _ _)

end Extension

namespace CircleValue

open SimplexCategory (σ δ const)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌) {S : SSet.{0}}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom S))}
  {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)}
  {h₀ : 𝟙_ SSet.{0} ⟶ (model C ⋙ ihom S).obj (Local.Index.mk 1 (cellIndex 0 0))}
  (hW : IsStrictBoundary (strictHom u ≫ constPower (model C) S)
    (Functor.whiskerLeft joinIndex collapse ≫ W₀) 1 h₀)
  {u₀ : levelPoint (pinned (diagramCells (model C ⋙ ihom S))) 0}
  (hu₀ : imageAt (pinnedι _) u₀ = headValue h₀ 0)
  {e : LabelBicat hM (1 : ℕ)}
  (hue : markOf (pinnedMark (diagramCells (model C ⋙ ihom S))) u₀ = e.mark)

include hcut hW hu₀ hue in
/-- **The halves of a family.** A strict family on collapsed curves has, at the images of the short
edges of the selected boundary under the constants, an invertible boundary at both ends and one
at the middle; its value on the long edge is the pasting of those on the short edges, and along
every map of parameters the value of the restricted family is the image of this one. -/
theorem exists_familyHalves {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L = pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} {l : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    (hl : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2) :
    let Φ := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hM
      (Functor.curry.map (constPower (model C) S)) (1 : ℕ)
    ∃ (P : e ⟶ Φ.obj a) (Q : e ⟶ Φ.obj b) (_ : IsInvertible P)
      (hf : edgeOf _ (targetPin (constPower (model C) S) (m := 1) L) 0 1 = (Φ.map f₁).edge)
      (hg : edgeOf _ (targetPin (constPower (model C) S) (m := 1) L) 1 2 = (Φ.map f₂).edge)
      (hh : edgeOf _ (targetPin (constPower (model C) S) (m := 1) L) 0 2 = (Φ.map l).edge)
      (Vf : P ≫ Φ.map f₁ ⟶ Q) (Vg : Q ≫ Φ.map f₂ ⟶ P) (Vl : P ≫ Φ.map l ⟶ P),
      IsRowValue W₀ u₀ (cutsAt (δ (2 : Fin 3)) (topCurve collapse s)) Vf ∧
      IsRowValue W₀ u₀ (cutsAt (δ (0 : Fin 3)) (topCurve collapse s)) Vg ∧
      IsRowValue W₀ u₀ ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
        Vl ∧
      Vl = Bicategory.whiskerLeft (c := Φ.obj a) P (isoOfCell (rowComp hf hg hh)).hom ≫
        (α_ P (Φ.map f₁) (Φ.map f₂)).inv ≫ Vf ▷ Φ.map f₂ ≫ Vg ∧
      ∀ {K : SSet.{0}} (r : K ⟶ S)
        {hK : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom K))},
        IsRowValue (W₀ ≫ Functor.whiskerLeft _ (Functor.whiskerLeft (model C) (pre r)))
          (targetPin (Functor.whiskerLeft (model C) (pre r)) (m := 1) u₀)
          ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
          ((targetHomCompNat (hC' := hK)
              (Functor.curry.map (Functor.whiskerLeft (model C) (pre r))) rfl rfl rfl).inv.app
              (P, Φ.map l) ≫
            (targetHom (hC' := hK) (Functor.curry.map (Functor.whiskerLeft (model C) (pre r)))
              rfl rfl).map Vl) := by
  intro Φ
  let ψ := constPower (model C) S
  let κ := topCurve (𝟙 curves) s
  let LS := targetPin ψ (m := 1) L
  have hf : edgeOf _ LS 0 1 = (Φ.map f₁).edge :=
    (IsPinned.mapPoint_edgeOf (pinnedMap (targetCells ψ 1)) L 0 1).symm.trans
      (congrArg (mapPoint _) h₁.symm)
  have hg : edgeOf _ LS 1 2 = (Φ.map f₂).edge :=
    (IsPinned.mapPoint_edgeOf (pinnedMap (targetCells ψ 1)) L 1 2).symm.trans
      (congrArg (mapPoint _) h₂.symm)
  have hh : edgeOf _ LS 0 2 = (Φ.map l).edge :=
    (IsPinned.mapPoint_edgeOf (pinnedMap (targetCells ψ 1)) L 0 2).symm.trans
      (congrArg (mapPoint _) hl.symm)
  have hLS : mapPoint (pinnedι _) LS =
      (curveCells (strictHom u ≫ ψ) 1 2 0).app (op ⦋0⦌) κ := by
    refine (imageAt_targetPin ψ L).trans ((congrArg (imageAt _) (hL.trans
      (curveCells_topCurve (𝟙 curves) hcut (φ := strictHom u) (Category.id_comp _) s).symm)).trans
        ?_)
    rfl
  -- the rows over the cuts and their pins
  have hrow : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {r : levelPoint (pinned (labelCells (model C ⋙ ihom S) 1)) 1},
      levelMap θ LS = r → mapPoint (pinnedι _) r =
        (curveCells (strictHom u ≫ ψ) 1 1 0).app (op ⦋0⦌) (cutsAt θ κ) := fun θ r hr ↦ by
    subst hr
    exact (levelMap_mapPoint (pinnedι _) θ LS).symm.trans ((congrArg (levelMap θ) hLS).trans
      (congrArg (fun t : curves.obj (lineIndex 1 ⦋2⦌) ⟶ _ ↦ t.app (op ⦋0⦌) κ)
        (curveCells_map (strictHom u ≫ ψ) θ (𝟙 ⦋0⦌))))
  have hf' := hrow (δ (2 : Fin 3)) ((congrArg (levelMap · LS) (by decide)).trans hf)
  have hg' := hrow (δ (0 : Fin 3)) ((congrArg (levelMap · LS) (by decide)).trans hg)
  have hh' := hrow (δ (1 : Fin 3)) ((congrArg (levelMap · LS) (by decide)).trans hh)
  let x : Fin 3 → levelPoint (pinned (labelCells (model C ⋙ ihom S) 1)) 0 :=
    fun v ↦ levelMap (const ⦋0⦌ ⦋2⦌ v) LS
  have hends : ∀ {r : levelPoint (pinned (labelCells (model C ⋙ ihom S) 1)) 1} {i j : Fin 3},
      i ≤ j → edgeOf _ LS i j = r → startOf r = x i ∧ endOf r = x j := fun hij hr ↦
    ⟨(congrArg startOf hr.symm).trans (IsPinned.levelMap_edge_vertex LS hij).1,
      (congrArg endOf hr.symm).trans (IsPinned.levelMap_edge_vertex LS hij).2⟩
  have hf₀ : startOf (Φ.map f₁).edge = x 0 := (hends (i := 0) (j := 1) (by decide) hf).1
  have hf₁ : endOf (Φ.map f₁).edge = x 1 := (hends (i := 0) (j := 1) (by decide) hf).2
  have hg₁ : startOf (Φ.map f₂).edge = x 1 := (hends (i := 1) (j := 2) (by decide) hg).1
  have hg₂ : endOf (Φ.map f₂).edge = x 2 := (hends (i := 1) (j := 2) (by decide) hg).2
  have hh₀ : startOf (Φ.map l).edge = x 0 := (hends (i := 0) (j := 2) (by decide) hh).1
  have hh₂ : endOf (Φ.map l).edge = x 2 := (hends (i := 0) (j := 2) (by decide) hh).2
  have hx : x 0 = x 2 := by
    have key : ∀ i : Fin 2, x (![0, 2] i) = targetPin ψ (m := 1) (pinPoint (pointCell π 0 0)) :=
      fun i ↦ (levelMap_mapPoint (pinnedMap (targetCells ψ 1)) _ L).trans
        (congrArg (mapPoint _) (hLp i))
    exact (key 0).trans (key 1).symm
  -- the two ends are one, from no labels
  let ζ := ((pushout.inr (Rotation.emptyPart (frameType 1 1)).ι (toPointLines emptyLines)).app
    (lineIndex 0 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex
  have hcv : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (i : Fin 2) (v : Fin 3),
      const ⦋0⦌ ⦋1⦌ i ≫ θ = const ⦋0⦌ ⦋2⦌ v →
      cutsAt (const ⦋0⦌ ⦋1⦌ i) (cutsAt θ κ) = cutsAt (const ⦋0⦌ ⦋2⦌ v) κ :=
    fun θ i v h ↦ (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) h)
  have hend : ∀ i : Fin 2, imageCurve collapse (cutsAt (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) κ) =
      labelCut (SegalGamma.unitHom (1 : ℕ)) ζ := by
    intro i
    rw [← hcv (δ (1 : Fin 3)) i _ (by fin_cases i <;> decide), ← cutsAt_imageCurve,
      ← cutsAt_imageCurve]
    change cutsAt _ (cutsAt (δ (1 : Fin 3)) (topCurve collapse s)) = _
    rw [← arcCurve_topCut]
    exact (congrArg (fun t ↦ t.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
      (arcCurve_end collapse ζ (fun {T} k ↦ emptyLine_of_constant collapse (pushout.inr _ _)
        pushout.condition k) i)).trans (SSet.const_app_vertex _ _)
  -- the boundaries
  have hx0 : imageAt (pinnedι _) (x 0) = (curveCells (strictHom u ≫ ψ) 1 0 0).app (op ⦋0⦌)
      (cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ) := by
    rw [← hf₀, ← hcv (δ (2 : Fin 3)) 0 0 (by decide)]
    exact (imageAt_ends_of_row hf').1
  have hx1 : imageAt (pinnedι _) (x 1) = (curveCells (strictHom u ≫ ψ) 1 0 0).app (op ⦋0⦌)
      (cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ) := by
    rw [← hf₁, ← hcv (δ (2 : Fin 3)) 1 1 (by decide)]
    exact (imageAt_ends_of_row hf').2
  have hxa : markOf (pinnedMark (labelCells (model C ⋙ ihom S) 1)) (x 0) = (Φ.obj a).mark := by
    rw [← hf₀]; exact (Φ.map f₁).start_eq
  have hxb : markOf (pinnedMark (labelCells (model C ⋙ ihom S) 1)) (x 1) = (Φ.obj b).mark := by
    rw [← hf₁]; exact (Φ.map f₁).end_eq
  have eP := exists_isBoundary (W := Functor.whiskerLeft joinIndex collapse ≫ W₀)
    (φ := strictHom u ≫ ψ) (m := 1) (hM := hM) (a := Φ.obj a) (e := e) (u := u₀) hW hu₀ hue
    (x := x 0) (κ := cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ) hx0 hxa
  have eQ := exists_isBoundary (W := Functor.whiskerLeft joinIndex collapse ≫ W₀)
    (φ := strictHom u ≫ ψ) (m := 1) (hM := hM) (a := Φ.obj b) (e := e) (u := u₀) hW hu₀ hue
    (x := x 1) (κ := cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ) hx1 hxb
  obtain ⟨P, hP⟩ := eP
  obtain ⟨Q, hQ⟩ := eQ
  have hP₀ := (isBoundary_whiskerLeft_iff collapse W₀).1 hP
  have hP₂ : IsBoundary (Functor.whiskerLeft joinIndex collapse ≫ W₀) u₀
      (cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ) (x 2) P.edge := by
    rw [isBoundary_whiskerLeft_iff collapse W₀]
    rw [show imageCurve collapse (cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ) =
      imageCurve collapse (cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ) from (hend 1).trans (hend 0).symm, ← hx]
    exact hP₀
  have eVf := exists_isRowValue (R := Φ.map f₁) (Fa := P) (Fb := Q) hW hu₀ hf'
    (by rw [hf₀, hcv _ 0 0 (by decide)]; exact hP) (by rw [hf₁, hcv _ 1 1 (by decide)]; exact hQ)
  have eVg := exists_isRowValue (R := Φ.map f₂) (Fa := Q) (Fb := P) hW hu₀ hg'
    (by rw [hg₁, hcv _ 0 1 (by decide)]; exact hQ) (by rw [hg₂, hcv _ 1 2 (by decide)]; exact hP₂)
  have eVl := exists_isRowValue (R := Φ.map l) (Fa := P) (Fb := P) hW hu₀ hh'
    (by rw [hh₀, hcv _ 0 0 (by decide)]; exact hP) (by rw [hh₂, hcv _ 1 2 (by decide)]; exact hP₂)
  obtain ⟨Vf, hVf⟩ := eVf
  obtain ⟨Vg, hVg⟩ := eVg
  obtain ⟨Vl, hVl⟩ := eVl
  have himg : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌), imageCurve collapse (cutsAt θ κ) =
      cutsAt θ (topCurve collapse s) := fun θ ↦ (cutsAt_imageCurve collapse θ κ).symm
  have hVl₀ : IsRowValue W₀ u₀
      ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s))) Vl := by
    rw [arcCurve_topCut, ← himg]
    exact (isRowValue_whiskerLeft_iff collapse W₀).1 hVl
  refine ⟨P, Q, (hend 0 ▸ hP₀ :).isInvertible_of_labelCut _, hf, hg, hh, Vf, Vg, Vl,
    himg _ ▸ (isRowValue_whiskerLeft_iff collapse W₀).1 hVf,
    himg _ ▸ (isRowValue_whiskerLeft_iff collapse W₀).1 hVg, hVl₀,
    IsRowValue.comp hW hu₀ hLS hf hg hh hVf hVg hVl, fun {K} r {hK} ↦ ?_⟩
  exact hVl₀.map_target (hM' := hK) (Functor.whiskerLeft (model C) (pre r)) rfl rfl rfl

end CircleValue

end FusionFieldTheory
