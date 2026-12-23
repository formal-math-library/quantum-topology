/-
The values of elbows with the lists of a cap are evaluations of exact pairings under the units.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Open.Equivalence
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ElbowEvaluations
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CylinderBoundary
import Canon.FusionFieldTheory.Proofs.Extension.ElbowPairing
import Canon.FusionFieldTheory.Proofs.Extension.ListSnake
import Canon.FusionFieldTheory.Proofs.Extension.RowMove
import Canon.FusionFieldTheory.Proofs.Extension.RowRestrict
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PairingCap

/-!
# Elbows with the lists of a cap

Let boundaries with head at a point and tail a theory be given on a diagram of curves with a
levelwise weak equivalence to lists.  A row over a curve whose lists are a cap, pinned at the fold
of two points, moves through the mapping cylinder to the cap, so its value has both folded snakes
and is the evaluation of an exact pairing.

## Main results

* `FusionFieldTheory.Extension.hasFoldedSnakes_of_cap_image`,
  `hasFoldedSnakes_of_cap_image_or`: **both folded snakes**, the points in either order.
* `FusionFieldTheory.Extension.exists_exactPairing_of_cap_image`: **the exact pairing**.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne.Lists (Family listsDiagram capFamily capPoints)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.CircleValue (headRestrict tailRestrict pointFrom headCell)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Extension

open SimplexCategory (σ δ const)

section Cylinder

variable {F : Local.Diagram 1}

/-- The path along the cylinder at a curve. -/
def cylinderPath {d : Local.Index 1} (κ : (F.obj d) _⦋0⦌) :
    ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj d) _⦋1⦌ :=
  ((F.obj d).σ 0 κ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- The ends of the path along the cylinder. -/
theorem δ_cylinderPath {d : Local.Index 1} (κ : (F.obj d) _⦋0⦌) :
    ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).δ 1 (cylinderPath κ) =
        imageCurve (cylinderEnd F 0) κ ∧
      ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).δ 0 (cylinderPath κ) =
        imageCurve (cylinderEnd F 1) κ :=
  ⟨Prod.ext (SSet.δ_comp_σ_succ_apply (i := 0) κ) (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl)))),
    Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) κ) (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))⟩

/-- Paths along the cylinder are natural. -/
theorem map_cylinderPath {d d' : Local.Index 1} (f : d ⟶ d') (κ : (F.obj d) _⦋0⦌) :
    ((F ⋙ tensorRight (Δ[1] : SSet.{0})).map f).app (op ⦋1⦌) (cylinderPath κ) =
      cylinderPath ((F.map f).app (op ⦋0⦌) κ) :=
  Prod.ext (SSet.σ_naturality_apply (F.map f) 0 κ) rfl

end Cylinder

variable {F : Local.Diagram 1} {M : Local.Diagram 2} (hMf : Canon.IsInjectivelyFibrant M)
  (z₀ : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
  (q : F ⟶ listsDiagram) (hq : Canon.IsLevelwiseWeakEquivalence q)
  {φ : forgetLast ⋙ F ⟶ M} {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z₀)
  (ht : W ≫ tailRestrict M = Functor.whiskerRight joinRight F ≫ φ)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0}
  (hu : ∀ m : ℕ, imageAt (pinnedι _) (u m) = headValue
    (z₀.app (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0)) ≫ M.map (headCell m 0 0)) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')
  {κP : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌} {κc : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌}
  (hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κc = labelCut gammaFold κP)
  {n₀ n₁ : DimensionOne.Lists.Name} {hab : n₀ ≠ n₁}
  (hqc : imageCurve q κc = listRow (capFamily hab))
  (hqP : imageCurve q κP = listRow (capPoints hab))
  {aP : LabelBicat hM twoLabel} {xP : levelPoint (pinned (labelCells M 2)) 0}
  {FP : U twoLabel ⟶ aP}
  (hxP : imageAt (pinnedι _) xP = (curveCells φ 2 0 0).app (op ⦋0⦌) κP)
  (hxPa : markOf (pinnedMark _) xP = aP.mark) (hFP : IsBoundary W (u 2) κP xP FP.edge)
  {a o : LabelBicat hM oneLabel} (ha : (labelMap hM gammaFold).obj aP = a) {R : a ⟶ o}
  {Fo : U oneLabel ⟶ o}
  (hR : mapPoint (pinnedι _) R.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) κc)
  (hR₀ : startOf R.edge = labelPin gammaFold xP)
  {V : (labelHom hM gammaFold (hU _) ha).obj FP ≫ R ⟶ Fo} (hV : IsRowValue W (u 1) κc V)

include hMf hq hh ht hu hue huN hcut hqc hqP hxP hxPa hFP hR hR₀ hV in
/-- **The value of a row whose lists are a cap has both folded snakes.** -/
theorem hasFoldedSnakes_of_cap_image
    (j : (⟨o, Fo⟩ : BicatCoslice (U oneLabel)) ≅ UnderUnits.base oneLabel) :
    UnderUnits.HasFoldedSnake hU ⟨aP, FP⟩
        (eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) ∧
      UnderUnits.HasFoldedSnake hU ((UnderUnits.push hU TensorObj.swapLabel).obj ⟨aP, FP⟩)
        (eqToHom (UnderUnits.push_swap_gammaFold hU _) ≫
          eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) := by
  obtain ⟨φ', W', φ₁, W₁, hh', ht', hh₁, ht₁, eφ₀, eW₀, eφ₁, eW₁⟩ :=
    exists_cylinder_boundary hMf z₀ q hq φ W hh ht
  have hW' := fun m ↦ isStrictBoundary_of_eq φ' W' z₀ hh' ht' m
  have hW₁ := fun m ↦ isStrictBoundary_of_eq φ₁ W₁ z₀ hh₁ ht₁ m
  subst eφ₀ eW₀
  -- the row on the cylinder and its end on lists
  have h₀ : ∀ {m p : ℕ} (c : (F.obj (lineIndex m ⦋p⦌)) _⦋0⦌),
      (curveCells (Functor.whiskerLeft forgetLast (cylinderEnd F 0) ≫ φ') m p 0).app (op ⦋0⦌) c =
        (curveCells φ' m p 0).app (op ⦋0⦌)
          (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj _).δ 1 (cylinderPath c)) := fun {m p} c ↦
    (congrArg (fun s : F.obj (lineIndex m ⦋p⦌) ⟶ _ ↦ s.app (op ⦋0⦌) c)
      (curveCells_whiskerLeft _ φ' m p 0)).trans
        (congrArg ((curveCells φ' m p 0).app (op ⦋0⦌)) (δ_cylinderPath c).1.symm)
  have h₁ : ∀ {m p : ℕ} (c : (F.obj (lineIndex m ⦋p⦌)) _⦋0⦌),
      (curveCells φ' m p 0).app (op ⦋0⦌)
          (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj _).δ 0 (cylinderPath c)) =
        (curveCells φ₁ m p 0).app (op ⦋0⦌) (imageCurve q c) := fun {m p} c ↦
    (congrArg _ (δ_cylinderPath c).2).trans
      ((congrArg (fun s : F.obj (lineIndex m ⦋p⦌) ⟶ _ ↦ s.app (op ⦋0⦌) c)
        (curveCells_whiskerLeft (cylinderEnd F 1) φ' m p 0)).symm.trans
      ((congrArg (fun s ↦ (curveCells s m p 0).app (op ⦋0⦌) c) eφ₁).trans
        (congrArg (fun s : F.obj (lineIndex m ⦋p⦌) ⟶ _ ↦ s.app (op ⦋0⦌) c)
          (curveCells_whiskerLeft q φ₁ m p 0))))
  have hbd : ∀ {m : ℕ} {c : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
      {x : levelPoint (pinned (labelCells M m)) 0} {E : levelPoint (pinned (labelCells M m)) 1},
      IsBoundary W' (u m) (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj _).δ 0 (cylinderPath c)) x E →
        IsBoundary W₁ (u m) (imageCurve q c) x E := fun {m c x E} h ↦ by
    rw [(δ_cylinderPath c).2, ← isBoundary_whiskerLeft_iff, eW₁] at h
    exact (isBoundary_whiskerLeft_iff q W₁).1 h
  have hFP' : IsBoundary W' (u 2)
      (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj _).δ 1 (cylinderPath κP)) xP FP.edge :=
    (δ_cylinderPath κP).1.symm ▸ (isBoundary_whiskerLeft_iff _ W').1 hFP
  have hV₀ : IsRowValue W' (u 1)
      (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj _).δ 1 (cylinderPath κc)) V :=
    (δ_cylinderPath κc).1.symm ▸ (isRowValue_whiskerLeft_iff _ W').1 hV
  obtain ⟨xP', FP', w, R', Fo', wo, V', hxP', hxPa', hFP₁, hR', hR'₀, hV', e⟩ :=
    exists_movedRow hU hW' hu hue huN (cylinderPath κc) (cylinderPath κP)
      ((map_cylinderPath _ κc).trans ((congrArg cylinderPath hcut).trans
        (map_cylinderPath _ κP).symm))
      (hxP.trans (h₀ κP)) hxPa hFP' ha (hR.trans (h₀ κc)) hR₀ hV₀
  replace hxP' := hxP'.trans ((h₁ κP).trans (congrArg _ hqP))
  replace hFP₁ := hqP ▸ hbd hFP₁
  replace hR' := hR'.trans ((h₁ κc).trans (congrArg _ hqc))
  rw [(δ_cylinderPath κc).2, ← isRowValue_whiskerLeft_iff, eW₁, isRowValue_whiskerLeft_iff,
    hqc] at hV'
  obtain ⟨n, hn, hn₁, hn₂⟩ := exists_names hab
  subst hn₁ hn₂
  obtain ⟨hs, hs'⟩ := hasFoldedSnakes_cap hU hW₁ hu hue huN hab
    (c := n 0) (hn.ne (by decide)) (hn.ne (by decide)) hxP' hxPa' hFP₁ ha hR' hR'₀ hV'
    ((BicatCoslice.cellIso wo).symm ≪≫ j)
  rw [reassoc_of% e]
  exact ⟨hs.of_iso (BicatCoslice.cellIso w), hs'.of_iso_swap (BicatCoslice.cellIso w)⟩

include hMf hq hh ht hu hue huN hcut hqc hxP hxPa hFP hR hR₀ hV in
omit hqP in
/-- **Both folded snakes**, with the two points in either order. -/
theorem hasFoldedSnakes_of_cap_image_or
    (hqP : imageCurve q κP = listRow (capPoints hab) ∨
      imageCurve q (labelCut TensorObj.swapLabel κP) = listRow (capPoints hab))
    (j : (⟨o, Fo⟩ : BicatCoslice (U oneLabel)) ≅ UnderUnits.base oneLabel) :
    UnderUnits.HasFoldedSnake hU ⟨aP, FP⟩
        (eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) ∧
      UnderUnits.HasFoldedSnake hU ((UnderUnits.push hU TensorObj.swapLabel).obj ⟨aP, FP⟩)
        (eqToHom (UnderUnits.push_swap_gammaFold hU _) ≫
          eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) := by
  rcases hqP with hqP | hqP
  · exact hasFoldedSnakes_of_cap_image hMf z₀ q hq hh ht hU hu hue huN hcut hqc hqP hxP hxPa hFP
      ha hR hR₀ hV j
  have e : (TensorObj.swapLabel ≫ gammaFold : twoLabel ⟶ oneLabel) = gammaFold :=
    SegalGamma.hom_ext (by decide +revert)
  let aP' := (labelMap hM TensorObj.swapLabel).obj aP
  let FP' := (labelHom hM TensorObj.swapLabel (hU _) (rfl : _ = aP')).obj FP
  have ha' : (labelMap hM gammaFold).obj aP' = a :=
    (labelMap_obj_comp hM e aP).symm.trans ha
  obtain ⟨h₀, -⟩ := UnderUnits.labelHomComp_hom_app e (hU _) (rfl : _ = aP') (hU gammaFold) ha'
    (hU gammaFold) ha FP
  have hFP' : IsBoundary W (u 2) (labelCut TensorObj.swapLabel κP)
      (labelPin TensorObj.swapLabel xP) FP'.edge := by
    have h := hFP.map_label TensorObj.swapLabel
    rw [huN] at h
    exact (congrArg (IsBoundary W (u 2) _ _)
      (edge_labelHom hM TensorObj.swapLabel (hU _) (rfl : _ = aP') FP)).mpr h
  have hV' : IsRowValue W (u 1) κc (eqToHom h₀ ▷ R ≫ V) := by
    have : ∀ {G : U oneLabel ⟶ a} (hG : G = (labelHom hM gammaFold (hU _) ha).obj FP),
        IsRowValue W (u 1) κc (eqToHom hG ▷ R ≫ V) := by
      rintro _ rfl
      simpa using hV
    exact this h₀
  obtain ⟨hs, hs'⟩ := hasFoldedSnakes_of_cap_image hMf z₀ q hq hh ht hU hu hue huN
    (hcut.trans (labelCut_labelCut e κP).symm) hqc hqP
    (imageAt_labelPin_eq TensorObj.swapLabel hxP) (markOf_labelPin TensorObj.swapLabel rfl hxPa)
    hFP' ha' hR (hR₀.trans (labelPin_labelPin e xP).symm) hV' j
  have e₁ := (UnderUnits.push_obj_mk hU TensorObj.swapLabel (rfl : _ = aP') FP).symm
  have hm : BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha').obj FP'⟩)
      (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R (eqToHom h₀ ▷ R ≫ V) =
        eqToHom (congrArg (BicatCoslice.mk a) h₀) ≫
          BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
            (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V :=
    (BicatCoslice.eqToHom_comp_homMk h₀ _ _ _).symm
  rw [hm] at hs hs'
  refine ⟨?_, by simpa using hs.congr e₁⟩
  have h' := hs'.congr (P' := (⟨aP, FP⟩ : BicatCoslice (U twoLabel)))
    ((congrArg (UnderUnits.push hU TensorObj.swapLabel).obj e₁).trans
      ((UnderUnits.push_obj_push hU (show TensorObj.swapLabel ≫ TensorObj.swapLabel = 𝟙 _ from
        SegalGamma.hom_ext (by decide +revert)) _).trans (UnderUnits.push_obj_id hU _)))
  simpa using h'

include hMf hq hh ht hu hue huN hcut hqc in
omit hqP in
/-- **The value of an elbow whose lists are a cap is the evaluation of an exact pairing** under
the units, when it is the value on a pinned row moved by invertible cells. -/
theorem exists_exactPairing_of_cap_image {y z m : LabelBicat hM oneLabel}
    {fy : U oneLabel ⟶ y} {fz : U oneLabel ⟶ z} (wy : TensorObj hM y z m)
    {xP : levelPoint (pinned (labelCells M 2)) 0} {FP : U twoLabel ⟶ wy.pair}
    (hqP : imageCurve q κP = listRow (capPoints hab) ∨
      imageCurve q (labelCut TensorObj.swapLabel κP) = listRow (capPoints hab))
    (hxP : imageAt (pinnedι _) xP = (curveCells φ 2 0 0).app (op ⦋0⦌) κP)
    (hxPa : markOf (pinnedMark _) xP = wy.pair.mark) (hFP : IsBoundary W (u 2) κP xP FP.edge)
    (κ : (TensorObj.pairFun (UnderUnits.unitTensor hU) wy).obj FP ≅ (fy, fz))
    (ev : m ⟶ U oneLabel)
    (hev : mapPoint (pinnedι _) ev.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) κc)
    (hev₀ : startOf ev.edge = labelPin gammaFold xP) {fo : U oneLabel ⟶ U oneLabel}
    {B : (labelHom hM gammaFold (hU _) wy.fold_eq).obj FP ≫ ev ⟶ fo}
    (hB : IsRowValue W (u 1) κc B) (ν : fo ≅ 𝟙 (U oneLabel))
    (ε : (sideBend (UnderUnits.unitTensor hU) wy ev fz).obj fy ⟶ 𝟙 (U oneLabel))
    (hεB : (((TensorObj.pairIso (UnderUnits.unitTensor hU) wy).app FP).symm ≪≫
        (TensorObj.tensor (UnderUnits.unitTensor hU) wy).mapIso κ).hom ▷ ev ≫ ε = B ≫ ν.hom)
    (i : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel))) :
    ∃ p : ExactPairing (underObj hU fz) (underObj hU fy),
      (UnderUnits.tensorIso hU wy fy fz).hom ≫
          BicatCoslice.homMk (X := (⟨m, _⟩ : BicatCoslice (U oneLabel)))
            (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε =
        p.evaluation' ≫ i.hom := by
  obtain ⟨hs, hs'⟩ := hasFoldedSnakes_of_cap_image_or hMf z₀ q hq hh ht hU hu hue huN hcut hqc
    hxP hxPa hFP wy.fold_eq hev hev₀ hB hqP (BicatCoslice.cellIso ν)
  have e : foldedElbow hU wy ev ε κ =
      eqToHom (UnderUnits.push_obj_mk hU gammaFold wy.fold_eq FP) ≫
        BicatCoslice.homMk (X := ⟨m, (labelHom hM gammaFold (hU _) wy.fold_eq).obj FP⟩)
          (Y := (⟨U oneLabel, fo⟩ : BicatCoslice (U oneLabel))) ev B ≫
            (BicatCoslice.cellIso ν).hom := by
    refine congrArg (eqToHom _ ≫ ·) ((BicatCoslice.cellIso_hom_comp _ ev ε).trans
      (Eq.trans ?_ (BicatCoslice.comp_cellIso_hom ν ev B).symm))
    exact congrArg (fun t : (labelHom hM gammaFold (hU _) wy.fold_eq).obj FP ≫ ev ⟶
      𝟙 (U oneLabel) ↦ BicatCoslice.homMk (X := ⟨m, _⟩) (Y := ⟨U oneLabel, 𝟙 _⟩) ev t) hεB
  exact exists_exactPairing_of_hasFoldedSnake hU wy ev ε κ i (e ▸ hs) (e ▸ hs')

end Extension

end FusionFieldTheory
