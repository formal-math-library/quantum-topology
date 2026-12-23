/-
Strict boundaries over the lists of crossings give folded snakes.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Base
import Canon.FusionFieldTheory.Proofs.Extension.RowSnake

/-!
# Snakes of lists as folded snakes

Families of lists are the vertices of a diagram of curves in which cuts and maps of labels are
pullbacks on the nose and renamings are paths.  So the two snakes of lists are snakes of curves, and
a strict boundary over this diagram gives the value of the cap both folded snakes.

## Main results

* `FusionFieldTheory.Extension.listRow`, `cutsAt_listRow`, `labelCut_listRow`: families as curves.
* `FusionFieldTheory.Extension.nonempty_iso_base_of_empty`: boundaries without components.
* `FusionFieldTheory.Extension.hasFoldedSnakes_cap`: **both folded snakes of the cap**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne.Lists (Family familyVertex listsDiagram faceLevels degLevels
  singleStrand singlePoint capFamily capPoints upPoints upLower upUpper upSnake downPoints downLower
  downUpper downSnake renameStrand singleStrand_faces singlePoint_pull_degLevels)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (σ δ const)

section Families

variable {m m' k k' : ℕ}

/-- A family of lists as a curve cut at its levels. -/
abbrev listRow (X : Family m k) : (listsDiagram.obj (lineIndex m ⦋k⦌)) _⦋0⦌ :=
  familyVertex X

/-- Cuts of families are pullbacks. -/
theorem cutsAt_listRow (θ : ⦋k'⦌ ⟶ ⦋k⦌) (X : Family m k) :
    cutsAt θ (listRow X) = listRow (X.pull some θ.toOrderHom) := by
  refine (DimensionOne.Lists.map_familyVertex _ X).trans ?_
  exact congrArg (fun φ ↦ familyVertex (X.pull φ θ.toOrderHom))
    (DimensionOne.Lists.labelMap_id (m : SegalGamma))

/-- Images of families under maps of labels are pullbacks. -/
theorem labelCut_listRow (g : @Quiver.Hom SegalGamma _ m m') (X : Family m k) :
    labelCut g (listRow X) = listRow (X.pull (DimensionOne.Lists.labelMap g) OrderHom.id) :=
  DimensionOne.Lists.map_familyVertex _ X

/-- A family cut twice at one time is its degeneracy. -/
theorem stillCut_listRow (X : Family m 0) :
    stillCut 1 (listRow X) = listRow (X.pull some degLevels) :=
  (cutsAt_listRow _ X).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ listRow (X.pull some θ.toOrderHom))
    (Subsingleton.elim _ _))

/-- The two ends of a family over two levels are its faces. -/
theorem cutsAt_end_listRow (X : Family m 1) :
    cutsAt (const ⦋0⦌ ⦋1⦌ 0) (listRow X) = listRow (X.pull some (faceLevels 0 1)) ∧
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) (listRow X) = listRow (X.pull some (faceLevels 0 0)) :=
  ⟨(congrArg (cutsAt · _) (by decide)).trans (cutsAt_listRow (δ (1 : Fin 2)) X),
    (congrArg (cutsAt · _) (by decide)).trans (cutsAt_listRow (δ (0 : Fin 2)) X)⟩

/-- A renaming is a path of curves. -/
def renameEdge {X Y : Family m k} (h : X ⟶ Y) : SSet.Edge (listRow X) (listRow Y) :=
  SSet.Edge.mk (ComposableArrows.mk₁ h) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- A component which is a strand up to renaming is joined to a curve standing still. -/
def strandEdge {κ : (listsDiagram.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌} {s : Bool}
    {x y : DimensionOne.Lists.Name} (h : κ = listRow (singleStrand s x y)) :
    SSet.Edge κ (stillCut 1 (listRow (singlePoint s x))) :=
  cast (congrArg₂ (fun p q ↦ SSet.Edge p q) h.symm
      ((stillCut_listRow _).trans (congrArg listRow (singlePoint_pull_degLevels s))).symm)
    (renameEdge (renameStrand s x y x x))

end Families

variable {M : Local.Diagram 2} {φ : forgetLast ⋙ listsDiagram ⟶ M}
  {W : joinIndex ⋙ listsDiagram ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : ∀ m : ℕ, MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    M.obj (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  (hW : ∀ m, IsStrictBoundary φ W m (h₀ m))
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0}
  (hu : ∀ m, imageAt (pinnedι _) (u m) = headValue (h₀ m) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include hU hW hu hue huN in
/-- The boundary at the family without components is the base. -/
theorem nonempty_iso_base_of_empty {a : LabelBicat hM (1 : ℕ)}
    {x : levelPoint (pinned (labelCells M 1)) 0} {Fa : U (1 : ℕ) ⟶ a}
    (hx : imageAt (pinnedι _) x =
      (curveCells φ 1 0 0).app (op ⦋0⦌) (listRow (Family.empty 1 0)))
    (hxa : markOf (pinnedMark _) x = a.mark)
    (hFa : IsBoundary W (u 1) (listRow (Family.empty 1 0)) x Fa.edge) :
    Nonempty ((⟨a, Fa⟩ : BicatCoslice (U (1 : ℕ))) ≅ UnderUnits.base (1 : ℕ)) := by
  let g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![]
  obtain ⟨a₀, x₀, F₀, hx₀, hx₀a, hF₀⟩ := exists_boundaryAt (e := U (0 : ℕ)) (hW 0) (hu 0) (hue 0)
    (listRow (Family.empty 0 0))
  have hcut : labelCut g (listRow (Family.empty 0 0)) = listRow (Family.empty 1 0) :=
    (labelCut_listRow _ _).trans (congrArg listRow (Family.pull_empty _ _))
  have hb := hF₀.map_labelHom g (u' := u 1) (huN g) (hU g) (a' := (labelMap hM g).obj a₀) rfl
  rw [hcut] at hb
  obtain ⟨S, VS, -, -, -, -, _⟩ := exists_stillArrow hW hu hx
    ((imageAt_labelPin_eq g hx₀).trans (congrArg _ hcut)) hxa
    (markOf_labelPin g rfl hx₀a) hFa hb
  have hinv := UnderUnits.isInvertible_hom_push hU (g := g) (g₁ := 𝟙 _) (g₂ := g)
    (Category.id_comp g) (⟨a₀, F₀⟩ : BicatCoslice (U (0 : ℕ)))
  obtain ⟨r, hr⟩ := BicatCoslice.exists_strong_of_isInvertible
    (X := (UnderUnits.push hU g).obj ⟨a₀, F₀⟩) (Y := UnderUnits.base (1 : ℕ)) hinv
    (isInvertible_id _)
  have := hr.isIso_arrow
  exact ⟨asIso (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice (U (1 : ℕ))))
    (Y := ⟨_, _⟩) S VS) ≪≫ eqToIso (UnderUnits.push_obj_mk hU g rfl F₀).symm ≪≫ asIso r⟩

variable {a b c : DimensionOne.Lists.Name} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hU hW hu hue huN hac hbc in
/-- **The value of the cap has both folded snakes.** -/
theorem hasFoldedSnakes_cap {aP : LabelBicat hM twoLabel}
    {xP : levelPoint (pinned (labelCells M 2)) 0} {FP : U twoLabel ⟶ aP}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells φ 2 0 0).app (op ⦋0⦌) (listRow (capPoints hab)))
    (hxPa : markOf (pinnedMark _) xP = aP.mark)
    (hFP : IsBoundary W (u 2) (listRow (capPoints hab)) xP FP.edge)
    {a₁ o : LabelBicat hM oneLabel} (ha : (labelMap hM gammaFold).obj aP = a₁) {R : a₁ ⟶ o}
    {Fo : U oneLabel ⟶ o}
    (hR : mapPoint (pinnedι _) R.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) (listRow (capFamily hab)))
    (hR₀ : startOf R.edge = labelPin gammaFold xP)
    {V : (labelHom hM gammaFold (hU _) ha).obj FP ≫ R ⟶ Fo}
    (hV : IsRowValue W (u 1) (listRow (capFamily hab)) V)
    (j : (⟨o, Fo⟩ : BicatCoslice (U oneLabel)) ≅ UnderUnits.base oneLabel) :
    UnderUnits.HasFoldedSnake hU ⟨aP, FP⟩
        (eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a₁, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) ∧
      UnderUnits.HasFoldedSnake hU ((UnderUnits.push hU TensorObj.swapLabel).obj ⟨aP, FP⟩)
        (eqToHom (UnderUnits.push_swap_gammaFold hU _) ≫
          eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a₁, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) := by
  have last : SegalGamma.segalMorphism 3 2 = lastLabel := SegalGamma.hom_ext (by decide +revert)
  have hca : c ≠ a := hac.symm
  have hcb : c ≠ b := hbc.symm
  refine ⟨?_, ?_⟩
  · refine hasFoldedSnake_of_rows hU hW hu hue huN
      (κ₃ := listRow (upPoints hab hac hbc)) (κf := listRow (upLower hab hac hbc))
      (κg := listRow (upUpper hab hac hbc)) (κs := listRow (upSnake hab hac hbc))
      (κl := listRow (singleStrand true c a)) (κe := listRow (Family.empty 1 0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (strandEdge (s := true) (x := a) (y := a) ?_)
      (strandEdge (s := true) (x := c) (y := c) ?_) (strandEdge (s := true) (x := a) (y := c) ?_)
      (strandEdge rfl) ?_ (nonempty_iso_base_of_empty hU hW hu hue huN) hxP hxPa hFP ha hR hR₀ hV j
    · rw [(cutsAt_end_listRow _).2, DimensionOne.Lists.upLower_target, ← labelCut_listRow]
    · rw [(cutsAt_end_listRow _).1, DimensionOne.Lists.upUpper_source, ← labelCut_listRow]
    · rw [labelCut_listRow, DimensionOne.Lists.upPoints_pair]
    · rw [labelCut_listRow, DimensionOne.Lists.upUpper_first]
    · exact (cutsAt_listRow _ _).trans ((congrArg listRow DimensionOne.Lists.upSnake_face_two).trans
        (labelCut_listRow _ _).symm)
    · exact (cutsAt_listRow _ _).trans
        ((congrArg listRow DimensionOne.Lists.upSnake_face_zero).trans (labelCut_listRow _ _).symm)
    · rw [(cutsAt_end_listRow _).1, (singleStrand_faces _ _ _).1, labelCut_listRow, ← last,
        DimensionOne.Lists.upPoints_last]
    · rw [(cutsAt_end_listRow _).2, (singleStrand_faces _ _ _).2, labelCut_listRow,
        DimensionOne.Lists.capPoints_first]
    · rw [labelCut_listRow, DimensionOne.Lists.upLower_first]
    · rw [labelCut_listRow, DimensionOne.Lists.upUpper_second]
    · exact (cutsAt_listRow _ _).trans (congrArg listRow DimensionOne.Lists.upSnake_face_one)
    · rw [(cutsAt_end_listRow _).1, labelCut_listRow, DimensionOne.Lists.upLower_source_second]
  · let g₃ : threeLabel ⟶ threeLabel := SegalGamma.ofFun ![3, 2, 1]
    let sw : twoLabel ⟶ twoLabel := TensorObj.swapLabel
    have hf : g₃ ≫ foldLast = SegalGamma.ofFun ![1, 1, 2] ≫ sw :=
      SegalGamma.hom_ext (by decide)
    have hg : g₃ ≫ foldHead = SegalGamma.ofFun ![1, 2, 2] ≫ sw :=
      SegalGamma.hom_ext (by decide)
    have hp : g₃ ≫ headPair = SegalGamma.ofFun ![0, 1, 2] ≫ sw :=
      SegalGamma.hom_ext (by decide)
    have hl : g₃ ≫ lastLabel = SegalGamma.segalMorphism 3 0 :=
      SegalGamma.hom_ext (by decide)
    have h₀ : sw ≫ fstLabel = sndLabel := SegalGamma.hom_ext (by decide)
    have h₁ : sw ≫ sndLabel = fstLabel := SegalGamma.hom_ext (by decide)
    have h₂ : sw ≫ gammaFold = gammaFold := SegalGamma.hom_ext (by decide)
    have ha' : (labelMap hM gammaFold).obj ((labelMap hM sw).obj aP) = a₁ :=
      (labelMap_obj_comp hM h₂ aP).symm.trans ha
    have eF : (labelHom hM gammaFold (hU _) ha').obj ((labelHom hM sw (hU _) rfl).obj FP) =
        (labelHom hM gammaFold (hU _) ha).obj FP := MarkedArr.ext' <|
      (ends_labelHom gammaFold _ ha' _).1.trans ((congrArg (labelPin gammaFold)
        (ends_labelHom sw _ rfl FP).1).trans ((labelPin_labelPin h₂ _).trans
          (ends_labelHom gammaFold _ ha FP).1.symm))
    have key : ∀ (Fa : U oneLabel ⟶ a₁),
        Fa = (labelHom hM gammaFold (hU _) ha).obj FP →
        ∀ (p : (UnderUnits.push hU gammaFold).obj ⟨_, (labelHom hM sw (hU _) rfl).obj FP⟩ =
          (⟨a₁, Fa⟩ : BicatCoslice (U oneLabel))) {V' : Fa ≫ R ⟶ Fo}
          (_ : IsRowValue W (u 1) (listRow (capFamily hab)) V'),
        Fa = (labelHom hM gammaFold (hU _) ha').obj ((labelHom hM sw (hU _) rfl).obj FP) →
        UnderUnits.HasFoldedSnake hU ⟨_, (labelHom hM sw (hU _) rfl).obj FP⟩
          (eqToHom p ≫ BicatCoslice.homMk (X := ⟨a₁, Fa⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V' ≫ j.hom) := by
      intro Fa _ p V' hV' e
      subst e
      refine hasFoldedSnake_of_rows hU hW hu hue huN
        (κ₃ := labelCut g₃ (listRow (downPoints hca hcb hab)))
        (κP := labelCut sw (listRow (capPoints hab)))
        (κf := labelCut sw (listRow (downLower hca hcb hab)))
        (κg := labelCut sw (listRow (downUpper hca hcb hab)))
        (κs := listRow (downSnake hca hcb hab))
        (κl := listRow (singleStrand false c b)) (κe := listRow (Family.empty 1 0))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (strandEdge (s := false) (x := b) (y := b) ?_)
        (strandEdge (s := false) (x := c) (y := c) ?_)
        (strandEdge (s := false) (x := b) (y := c) ?_) (strandEdge rfl) ?_
        (nonempty_iso_base_of_empty hU hW hu hue huN)
        (xP := labelPin sw xP) (imageAt_labelPin_eq sw hxP) (markOf_labelPin sw rfl hxPa)
        (hFP.map_labelHom sw (huN sw) (hU _) rfl) ha' hR
        (hR₀.trans (labelPin_labelPin h₂ xP).symm) hV' j
      · rw [← labelCut_cutsAt, (cutsAt_end_listRow _).2, DimensionOne.Lists.downLower_target,
          ← labelCut_listRow, labelCut_labelCut rfl, labelCut_labelCut hf]
      · rw [← labelCut_cutsAt, (cutsAt_end_listRow _).1, DimensionOne.Lists.downUpper_source,
          ← labelCut_listRow, labelCut_labelCut rfl, labelCut_labelCut hg]
      · rw [labelCut_labelCut hp, ← labelCut_labelCut rfl, labelCut_listRow _ (downPoints _ _ _),
          DimensionOne.Lists.downPoints_pair]
      · rw [labelCut_labelCut h₀, labelCut_listRow, DimensionOne.Lists.downUpper_second]
      · rw [labelCut_labelCut h₂]
        exact (cutsAt_listRow _ _).trans
          ((congrArg listRow DimensionOne.Lists.downSnake_face_two).trans
            (labelCut_listRow _ _).symm)
      · rw [labelCut_labelCut h₂]
        exact (cutsAt_listRow _ _).trans
          ((congrArg listRow DimensionOne.Lists.downSnake_face_zero).trans
            (labelCut_listRow _ _).symm)
      · rw [(cutsAt_end_listRow _).1, (singleStrand_faces _ _ _).1, labelCut_labelCut hl,
          labelCut_listRow, DimensionOne.Lists.downPoints_first]
      · rw [(cutsAt_end_listRow _).2, (singleStrand_faces _ _ _).2, labelCut_labelCut h₀,
          labelCut_listRow, DimensionOne.Lists.capPoints_second]
      · rw [labelCut_labelCut h₀, labelCut_listRow, DimensionOne.Lists.downLower_second]
      · rw [labelCut_labelCut h₁, labelCut_listRow, DimensionOne.Lists.downUpper_first]
      · exact (cutsAt_listRow _ _).trans (congrArg listRow DimensionOne.Lists.downSnake_face_one)
      · rw [← labelCut_cutsAt, labelCut_labelCut h₁, (cutsAt_end_listRow _).1, labelCut_listRow,
          DimensionOne.Lists.downLower_source_first]
    have hP := UnderUnits.push_obj_mk hU sw rfl FP
    have h := key _ rfl ((congrArg _ hP.symm).trans ((UnderUnits.push_swap_gammaFold hU _).trans
      (UnderUnits.push_obj_mk hU gammaFold ha FP))) hV eF.symm
    have tr : ∀ {P Q : BicatCoslice (U twoLabel)} (e : P = Q)
        (ε : (UnderUnits.push hU gammaFold).obj P ⟶ UnderUnits.base oneLabel),
        UnderUnits.HasFoldedSnake hU P ε → UnderUnits.HasFoldedSnake hU Q
          (eqToHom (congrArg (UnderUnits.push hU gammaFold).obj e.symm) ≫ ε) := by
      rintro P _ rfl ε h
      simpa using h
    have h' := tr hP.symm _ h
    rwa [← Category.assoc, eqToHom_trans] at h' ⊢

end FusionFieldTheory.Extension
