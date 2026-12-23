/-
Curves forming a snake, read under the units by a strict boundary.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowImage
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedSnake
import Canon.FusionFieldTheory.Proofs.LaxCoslice.Final

/-!
# Snakes of curves as folded snakes

A strict boundary reads a curve cut in two, whose steps are folds of curves over two labels and
whose composite is joined to an idle curve, as a composite of two arrows which is invertible.  When
the curves over two labels are a strand beside a cup and the cap beside a strand, this is a folded
snake of the cap's value.

## Main results

* `FusionFieldTheory.Extension.exists_pushArrow`: images of arrows between named boundaries.
* `FusionFieldTheory.Extension.hasFoldedSnake_of_rows`: **snakes of curves give folded snakes**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (σ δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}

section Composites

variable {m m' m'' : ℕ} {g : @Quiver.Hom SegalGamma _ m m'}
  {g' : @Quiver.Hom SegalGamma _ m' m''} {h : @Quiver.Hom SegalGamma _ m m''}
  (e : g ≫ g' = h)
include e

/-- Images of curves compose as the maps of labels. -/
theorem labelCut_labelCut {q : SimplexCategory} (κ : (F.obj (lineIndex m q)) _⦋0⦌) :
    labelCut g' (labelCut g κ) = labelCut h κ :=
  congrArg (fun t : F.obj (lineIndex m q) ⟶ F.obj (lineIndex m'' q) ↦ t.app (op ⦋0⦌) κ)
    ((F.map_comp (labelLine g q) (labelLine g' q)).symm.trans
      (congrArg F.map (show labelLine g q ≫ labelLine g' q = labelLine h q from
        Prod.ext e (Category.id_comp _))))

/-- Images of pinned cells compose as the maps of labels. -/
theorem labelPin_labelPin {a b n : ℕ}
    (K : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    labelPin g' (labelPin g K) = labelPin h K :=
  (congrArg (fun t : pinned (labelCells M m) ⟶ pinned (labelCells M m'') ↦ imageAt t K)
    (pinnedMap_cellsMap_comp (C := Functor.curry.obj M) e)).symm

end Composites

variable {h₀ : ∀ m : ℕ, MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    M.obj (Local.Index.mk m (DimensionTwo.DualPart.cellIndex 0 0))}
  {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  (hW : ∀ m : ℕ, IsStrictBoundary φ W m (h₀ m))
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0}
  (hu : ∀ m, imageAt (pinnedι _) (u m) = headValue (h₀ m) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include huN in
/-- The image of the arrow of a row, between named boundaries at the images of its ends. -/
theorem exists_pushArrow {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    {x y : LabelBicat hM m} {Fx : U m ⟶ x} {Fy : U m ⟶ y} {R : x ⟶ y}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    {V : Fx ≫ R ⟶ Fy} (hV : IsRowValue W (u m) κ V) {a' b' : LabelBicat hM m'}
    (hx : (labelMap hM g).obj x = a') (hy : (labelMap hM g).obj y = b')
    {Fa' : U m' ⟶ a'} {Fb' : U m' ⟶ b'}
    (hFa : IsBoundary W (u m') (labelCut g (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ))
      (labelPin g (startOf R.edge)) Fa'.edge)
    (hFb : IsBoundary W (u m') (labelCut g (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ))
      (labelPin g (endOf R.edge)) Fb'.edge) :
    ∃ (R' : a' ⟶ b') (V' : Fa' ≫ R' ⟶ Fb')
      (p : (UnderUnits.push hU g).obj ⟨x, Fx⟩ = (⟨a', Fa'⟩ : BicatCoslice (U m')))
      (q : (⟨b', Fb'⟩ : BicatCoslice (U m')) = (UnderUnits.push hU g).obj ⟨y, Fy⟩),
      mapPoint (pinnedι _) R'.edge = (curveCells φ m' 1 0).app (op ⦋0⦌) (labelCut g κ) ∧
      startOf R'.edge = labelPin g (startOf R.edge) ∧
      endOf R'.edge = labelPin g (endOf R.edge) ∧
      IsRowValue W (u m') (labelCut g κ) V' ∧
      (UnderUnits.push hU g).map
          (BicatCoslice.homMk (X := (⟨x, Fx⟩ : BicatCoslice (U m))) (Y := ⟨y, Fy⟩) R V) =
        eqToHom p ≫ BicatCoslice.homMk (X := (⟨a', Fa'⟩ : BicatCoslice (U m'))) (Y := ⟨b', Fb'⟩)
          R' V' ≫ eqToHom q := by
  obtain ⟨V', hR', hV', e⟩ := exists_pushRow g (u' := u m') (huN g) hU hx hy hR hV
  obtain rfl := (hV.isBoundary.1.map_labelHom g (huN g) (hU g) hx).eq hFa
  obtain rfl := (hV.isBoundary.2.map_labelHom g (huN g) (hU g) hy).eq hFb
  exact ⟨_, V', _, _, hR', (ends_labelHom g hx hy R).2.1, (ends_labelHom g hx hy R).2.2, hV', e⟩

include hW hu in
/-- Pins over one cut are joined by a row at one time, which is an isomorphism. -/
theorem exists_stillArrow {m : ℕ} {κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {a b : LabelBicat hM m}
    {x y : levelPoint (pinned (labelCells M m)) 0} {Fa : U m ⟶ a} {Fb : U m ⟶ b}
    (hx : imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋0⦌) κ₀)
    (hy : imageAt (pinnedι _) y = (curveCells φ m 0 0).app (op ⦋0⦌) κ₀)
    (hxa : markOf (pinnedMark _) x = a.mark) (hyb : markOf (pinnedMark _) y = b.mark)
    (hFa : IsBoundary W (u m) κ₀ x Fa.edge) (hFb : IsBoundary W (u m) κ₀ y Fb.edge) :
    ∃ (R : a ⟶ b) (V : Fa ≫ R ⟶ Fb),
      mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀) ∧
      startOf R.edge = x ∧ endOf R.edge = y ∧ IsRowValue W (u m) (stillCut 1 κ₀) V ∧
      IsIso (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice (U m))) (Y := ⟨b, Fb⟩) R V) := by
  have hc : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (stillCut 1 κ₀) = κ₀ := fun v ↦
    (cutsAt_stillCut _).trans ((congrArg (cutsAt · _) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (cutsAt_id _))
  obtain ⟨R, hR, hR₀, hR₁⟩ := exists_rowWithPins (φ := φ) (a := a) (b := b) (stillCut 1 κ₀)
    (hx.trans (congrArg _ (hc 0).symm)) (hy.trans (congrArg _ (hc 1).symm)) hxa hyb
  obtain ⟨V, hV⟩ := exists_isRowValue (R := R) (Fa := Fa) (Fb := Fb) (hW m) (hu m) hR
    (by rw [hc, hR₀]; exact hFa) (by rw [hc, hR₁]; exact hFb)
  exact ⟨R, V, hR, hR₀, hR₁, hV, hV.isIso_homMk_idle (hW m) (hu m) hR⟩

include hU hW hu hue huN in
/-- The image of the arrow of a row is an isomorphism when the image curve is joined to an idle
one. -/
theorem isIso_push_of_path {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    {a b : LabelBicat hM m} {Fa : U m ⟶ a} {Fb : U m ⟶ b} {R : a ⟶ b}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {κ₀ : (F.obj (lineIndex m' ⦋0⦌)) _⦋0⦌}
    (γ : SSet.Edge (labelCut g κ) (stillCut 1 κ₀))
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    {V : Fa ≫ R ⟶ Fb} (hV : IsRowValue W (u m) κ V) :
    IsIso ((UnderUnits.push hU g).map
      (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice (U m))) (Y := ⟨b, Fb⟩) R V)) := by
  obtain ⟨V', hR', hV', e⟩ := exists_pushRow g (u' := u m') (huN g) hU
    (a' := (labelMap hM g).obj a) (b' := (labelMap hM g).obj b) rfl rfl hR hV
  have := hV'.isIso_homMk_of_path (hW m') (hu m') (hue m') γ hR'
  rw [e]
  infer_instance

include hW hu hue in
/-- The boundaries at the two ends of a curve joined to an idle one are isomorphic. -/
theorem nonempty_iso_of_path {m : ℕ} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} (γ : SSet.Edge κ (stillCut 1 κ₀))
    {a b : LabelBicat hM m} {x y : levelPoint (pinned (labelCells M m)) 0} {Fa : U m ⟶ a}
    {Fb : U m ⟶ b}
    (hx : imageAt (pinnedι _) x =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ))
    (hy : imageAt (pinnedι _) y =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ))
    (hxa : markOf (pinnedMark _) x = a.mark) (hyb : markOf (pinnedMark _) y = b.mark)
    (hFa : IsBoundary W (u m) (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ) x Fa.edge)
    (hFb : IsBoundary W (u m) (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ) y Fb.edge) :
    Nonempty ((⟨a, Fa⟩ : BicatCoslice (U m)) ≅ ⟨b, Fb⟩) := by
  obtain ⟨R, hR, hR₀, hR₁⟩ := exists_rowWithPins (φ := φ) κ hx hy hxa hyb
  obtain ⟨V, hV⟩ := exists_isRowValue (R := R) (hW m) (hu m) hR (hR₀ ▸ hFa) (hR₁ ▸ hFb)
  have := hV.isIso_homMk_of_path (hW m) (hu m) (hue m) γ hR
  exact ⟨asIso (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice (U m))) (Y := ⟨b, Fb⟩) R V)⟩

variable {κ₃ : (F.obj (lineIndex 3 ⦋0⦌)) _⦋0⦌} {κP : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌}
  {κf κg : (F.obj (lineIndex 2 ⦋1⦌)) _⦋0⦌} {κs : (F.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌}
  {κc : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌} {κs₀ : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌}
  {a₃ : LabelBicat hM threeLabel} {x₃ : levelPoint (pinned (labelCells M 3)) 0}
  {F₃ : U threeLabel ⟶ a₃}
  (hx₃ : imageAt (pinnedι _) x₃ = (curveCells φ 3 0 0).app (op ⦋0⦌) κ₃)
  (hx₃a : markOf (pinnedMark _) x₃ = a₃.mark) (hF₃ : IsBoundary W (u 3) κ₃ x₃ F₃.edge)
  (hf₁ : cutsAt (const ⦋0⦌ ⦋1⦌ 1) κf = labelCut foldLast κ₃)
  (hg₀ : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κg = labelCut foldHead κ₃)
  {aS aE : LabelBicat hM twoLabel} {FS : U twoLabel ⟶ aS} {FE : U twoLabel ⟶ aE}
  {Rf : aS ⟶ (labelMap hM foldLast).obj a₃}
  (hRf : mapPoint (pinnedι _) Rf.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κf)
  (hRf₁ : endOf Rf.edge = labelPin foldLast x₃)
  {Vf : FS ≫ Rf ⟶ (labelHom hM foldLast (hU _) rfl).obj F₃} (hVf : IsRowValue W (u 2) κf Vf)
  {Rg : (labelMap hM foldHead).obj a₃ ⟶ aE}
  (hRg : mapPoint (pinnedι _) Rg.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κg)
  (hRg₀ : startOf Rg.edge = labelPin foldHead x₃)
  {Vg : (labelHom hM foldHead (hU _) rfl).obj F₃ ≫ Rg ⟶ FE} (hVg : IsRowValue W (u 2) κg Vg)

include hW hu hue huN hF₃ hf₁ hg₀ hRf hRf₁ hVf hRg hRg₀ hVg in
/-- The folds of the two halves compose to an isomorphism. -/
theorem isIso_fold_comp_fold (hs₂ : cutsAt (δ (2 : Fin 3)) κs = labelCut gammaFold κf)
    (hs₀ : cutsAt (δ (0 : Fin 3)) κs = labelCut gammaFold κg)
    (γs : SSet.Edge (cutsAt (δ (1 : Fin 3)) κs) (stillCut 1 κs₀)) :
    IsIso ((UnderUnits.push hU gammaFold).map
        (BicatCoslice.homMk (X := (⟨aS, FS⟩ : BicatCoslice (U twoLabel)))
            (Y := ⟨_, (labelHom hM foldLast (hU _) rfl).obj F₃⟩) Rf Vf ≫
          eqToHom (UnderUnits.push_obj_mk hU foldLast rfl F₃).symm) ≫
      eqToHom (UnderUnits.push_foldLast_gammaFold hU (⟨a₃, F₃⟩ : BicatCoslice (U threeLabel))) ≫
        (UnderUnits.push hU gammaFold).map (eqToHom (UnderUnits.push_obj_mk hU foldHead rfl F₃) ≫
          BicatCoslice.homMk (o := U twoLabel) (X := ⟨_, (labelHom hM foldHead (hU _) rfl).obj F₃⟩)
            (Y := (⟨aE, FE⟩ : BicatCoslice (U twoLabel))) Rg Vg)) := by
  have hl : foldLast ≫ gammaFold = foldThree := SegalGamma.hom_ext (by decide +revert)
  have hd : foldHead ≫ gammaFold = foldThree := SegalGamma.hom_ext (by decide +revert)
  have hFm := hF₃.map_labelHom foldThree (huN foldThree) (hU _)
    (a' := (labelMap hM foldThree).obj a₃) rfl
  have hF0 := hVf.isBoundary.1.map_labelHom gammaFold (huN gammaFold) (hU _)
    (a' := (labelMap hM gammaFold).obj aS) rfl
  have hF2 := hVg.isBoundary.2.map_labelHom gammaFold (huN gammaFold) (hU _)
    (a' := (labelMap hM gammaFold).obj aE) rfl
  obtain ⟨Rf', Vf', pf, qf, hRf', -, hRf'₁, hVf', ef⟩ := exists_pushArrow hU huN gammaFold
    hRf hVf rfl (b' := (labelMap hM foldThree).obj a₃) (labelMap_obj_comp hM hl a₃).symm hF0
    (by rw [hRf₁, hf₁, labelCut_labelCut hl, labelPin_labelPin hl]; exact hFm)
  obtain ⟨Rh', Vh', ph, qh, hRh', hRh'₀, -, hVh', eh⟩ := exists_pushArrow hU huN gammaFold
    hRg hVg (a' := (labelMap hM foldThree).obj a₃) (labelMap_obj_comp hM hd a₃).symm rfl
    (by rw [hRg₀, hg₀, labelCut_labelCut hd, labelPin_labelPin hd]; exact hFm) hF2
  rw [← hs₂] at hRf' hVf'
  rw [← hs₀] at hRh' hVh'
  obtain ⟨hfx, -⟩ := imageAt_ends_of_row hRf'
  obtain ⟨-, hhy⟩ := imageAt_ends_of_row hRh'
  have hcs : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt (δ (1 : Fin 3)) κs) =
      cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt (![δ (2 : Fin 3), δ (0 : Fin 3)] v) κs) := fun v ↦ by
    rw [cutsAt_cutsAt, cutsAt_cutsAt]
    exact congrArg (cutsAt · κs) (by fin_cases v <;> decide)
  obtain ⟨Rs, hRs, hRs₀, hRs₁⟩ := exists_rowWithPins (φ := φ) (cutsAt (δ (1 : Fin 3)) κs)
    (x := startOf Rf'.edge) (y := endOf Rh'.edge) (hfx.trans (congrArg _ (hcs 0).symm))
    (hhy.trans (congrArg _ (hcs 1).symm)) Rf'.start_eq Rh'.end_eq
  obtain ⟨Vs, hVs⟩ := exists_isRowValue (R := Rs) (hW 1) (hu 1) hRs
    (by rw [hRs₀, hcs 0]; exact hVf'.isBoundary.1) (by rw [hRs₁, hcs 1]; exact hVh'.isBoundary.2)
  have hs := IsRowValue.homMk_comp_of_pins (hW 1) (hu 1) κs hRf' hRh' hRs
    (by rw [hRf'₁, hRh'₀, hRf₁, hRg₀, labelPin_labelPin hl, labelPin_labelPin hd]) hRs₀.symm
    hRs₁.symm hVf' hVh' hVs
  have := hVs.isIso_homMk_of_path (hW 1) (hu 1) (hue 1) γs hRs
  simp only [Functor.map_comp, eqToHom_map, ef, eh, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← reassoc_of% hs]
  infer_instance

include hW hu huN hx₃ hx₃a hF₃ hg₀ hRg hRg₀ hVg in
/-- The upper half has the cap on its first label. -/
theorem exists_capFace (hP : labelCut headPair κ₃ = κP) (hc : labelCut fstLabel κg = κc)
    (hxEa : markOf (pinnedMark _) (endOf Rg.edge) = aE.mark)
    {aP : LabelBicat hM twoLabel} {xP : levelPoint (pinned (labelCells M 2)) 0}
    {FP : U twoLabel ⟶ aP}
    (hxP : imageAt (pinnedι _) xP = (curveCells φ 2 0 0).app (op ⦋0⦌) κP)
    (hxPa : markOf (pinnedMark _) xP = aP.mark) (hFP : IsBoundary W (u 2) κP xP FP.edge)
    {a o : LabelBicat hM oneLabel} (ha : (labelMap hM gammaFold).obj aP = a) {R : a ⟶ o}
    {Fo : U oneLabel ⟶ o}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) κc)
    (hR₀ : startOf R.edge = labelPin gammaFold xP)
    {V : (labelHom hM gammaFold (hU _) ha).obj FP ≫ R ⟶ Fo} (hV : IsRowValue W (u 1) κc V)
    (j : (⟨o, Fo⟩ : BicatCoslice (U oneLabel)) ≅ UnderUnits.base oneLabel) :
    ∃ (r : (UnderUnits.push hU headPair).obj ⟨a₃, F₃⟩ ≅ (⟨aP, FP⟩ : BicatCoslice (U twoLabel)))
      (i : UnderUnits.base oneLabel ≅
        (UnderUnits.push hU fstLabel).obj (⟨aE, FE⟩ : BicatCoslice (U twoLabel))),
      (UnderUnits.push hU fstLabel).map (eqToHom (UnderUnits.push_obj_mk hU foldHead rfl F₃) ≫
          BicatCoslice.homMk (o := U twoLabel) (X := ⟨_, (labelHom hM foldHead (hU _) rfl).obj F₃⟩)
            (Y := (⟨aE, FE⟩ : BicatCoslice (U twoLabel))) Rg Vg) =
        eqToHom (UnderUnits.push_foldHead_fst hU ⟨a₃, F₃⟩) ≫
          (UnderUnits.push hU gammaFold).map r.hom ≫
            (eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
              BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
                (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) ≫
              i.hom := by
  have hh : foldHead ≫ fstLabel = SegalGamma.ofFun ![1, 1, 0] :=
    SegalGamma.hom_ext (by decide +revert)
  have hp : headPair ≫ gammaFold = SegalGamma.ofFun ![1, 1, 0] :=
    SegalGamma.hom_ext (by decide +revert)
  -- the first two points are those of the pairing
  have hxr := (imageAt_labelPin_eq headPair hx₃).trans (congrArg _ hP)
  have hxra := markOf_labelPin headPair (a' := (labelMap hM headPair).obj a₃) rfl hx₃a
  have hFp := hF₃.map_labelHom headPair (huN headPair) (hU _)
    (a' := (labelMap hM headPair).obj a₃) rfl
  rw [hP] at hFp
  obtain ⟨Rr, Vr, hRr, hRr₀, hRr₁, hVr, _⟩ := exists_stillArrow hW hu hxr hxP hxra hxPa hFp hFP
  have hc₀ : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (stillCut 1 κP) = κP := fun v ↦
    (cutsAt_stillCut _).trans ((congrArg (cutsAt · _) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (cutsAt_id _))
  -- its fold and the image of the upper half
  have hFr := hFp.map_labelHom gammaFold (huN gammaFold) (hU _)
    (a' := (labelMap hM gammaFold).obj ((labelMap hM headPair).obj a₃)) rfl
  have hpin := (labelPin_labelPin hh x₃).trans (labelPin_labelPin hp x₃).symm
  have hcut : labelCut fstLabel (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κg) = labelCut gammaFold κP := by
    rw [hg₀, ← hP, labelCut_labelCut hh, labelCut_labelCut hp]
  have hFe := hVg.isBoundary.2.map_labelHom fstLabel (huN fstLabel) (hU _)
    (a' := (labelMap hM fstLabel).obj aE) rfl
  obtain ⟨Rg', Vg', pg, qg, hRg', hRg'₀, hRg'₁, hVg', eg⟩ := exists_pushArrow hU huN fstLabel
    hRg hVg ((labelMap_obj_comp hM hh a₃).symm.trans (labelMap_obj_comp hM hp a₃)) rfl
    (by rw [hRg₀, hcut, hpin]; exact hFr) hFe
  rw [hc] at hRg' hVg'
  obtain ⟨Rr', Vr', pr, qr, hRr', hRr'₀, hRr'₁, hVr', er⟩ := exists_pushArrow hU huN gammaFold
    hRr hVr rfl ha (by rw [hRr₀, hc₀]; exact hFr)
    (by rw [hRr₁, hc₀]; exact hFP.map_labelHom gammaFold (huN _) (hU _) ha)
  obtain ⟨hFa, hFo⟩ := hV.isBoundary
  obtain ⟨hcx, hcy⟩ := imageAt_ends_of_row hR
  have hk₀ : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κc = labelCut gammaFold κP := by
    rw [← hc, ← labelCut_cutsAt, hcut]
  have hk₁ : cutsAt (const ⦋0⦌ ⦋1⦌ 1) κc =
      labelCut fstLabel (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κg) := by
    rw [← hc, ← labelCut_cutsAt]
  obtain ⟨L, hL, hL₀, hL₁⟩ := exists_rowWithPins (φ := φ) κc
    (x := labelPin gammaFold (labelPin headPair x₃)) (y := endOf R.edge)
    ((imageAt_labelPin_eq gammaFold hxr).trans (congrArg _ hk₀.symm)) hcy
    (markOf_labelPin gammaFold (a' := (labelMap hM gammaFold).obj _) rfl hxra) R.end_eq
  obtain ⟨VL, hVL⟩ := exists_isRowValue (R := L) (hW 1) (hu 1) hL
    (by rw [hL₀, hk₀]; exact hFr) (by rw [hL₁]; exact hFo)
  obtain ⟨S, VS, hS, hS₀, hS₁, hVS, _⟩ := exists_stillArrow hW hu
    (hcy.trans (congrArg _ hk₁)) (imageAt_labelPin_eq fstLabel (imageAt_ends_of_row hRg).2)
    R.end_eq (markOf_labelPin fstLabel rfl hxEa) (hk₁ ▸ hFo) hFe
  have e₀ : cutsAt (δ (2 : Fin 3)) (cutsAt (σ (0 : Fin 2)) κc) =
      labelCut gammaFold (stillCut 1 κP) := by
    rw [stillCut, labelCut_cutsAt, ← hk₀, cutsAt_cutsAt, cutsAt_cutsAt]
    exact congrArg (cutsAt · κc) (by decide)
  have e₁ : cutsAt (δ (0 : Fin 3)) (cutsAt (σ (1 : Fin 2)) κc) =
      stillCut 1 (labelCut fstLabel (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κg)) := by
    rw [← hk₁, stillCut, cutsAt_cutsAt, cutsAt_cutsAt]
    exact congrArg (cutsAt · κc) (by decide)
  have ek : ∀ (i : Fin 3) (v : Fin 2), δ i ≫ σ v = 𝟙 ⦋1⦌ →
      cutsAt (δ i) (cutsAt (σ v) κc) = κc := fun i v h ↦
    (cutsAt_cutsAt _ _ κc).trans ((congrArg (cutsAt · κc) h).trans (cutsAt_id κc))
  have hcomp₀ := IsRowValue.homMk_comp_of_pins (hW 1) (hu 1) (cutsAt (σ (0 : Fin 2)) κc)
    (f := Rr') (g := R) (l := L) (by rw [e₀]; exact hRr') (by rw [ek 0 0 (by decide)]; exact hR)
    (by rw [ek 1 0 (by decide)]; exact hL)
    (by rw [hRr'₁, hRr₁, hR₀]) (by rw [hRr'₀, hRr₀, hL₀]) hL₁.symm
    (by rw [e₀]; exact hVr') (by rw [ek 0 0 (by decide)]; exact hV)
    (by rw [ek 1 0 (by decide)]; exact hVL)
  have hcomp₁ := IsRowValue.homMk_comp_of_pins (hW 1) (hu 1) (cutsAt (σ (1 : Fin 2)) κc)
    (f := L) (g := S) (l := Rg') (by rw [ek 2 1 (by decide)]; exact hL)
    (by rw [e₁]; exact hS) (by rw [ek 1 1 (by decide)]; exact hRg')
    (hL₁.trans hS₀.symm) (by rw [hL₀, hRg'₀, hRg₀, hpin]) (by rw [hS₁, hRg'₁])
    (by rw [ek 2 1 (by decide)]; exact hVL) (by rw [e₁]; exact hVS)
    (by rw [ek 1 1 (by decide)]; exact hVg')
  rw [hcomp₀] at hcomp₁
  refine ⟨eqToIso (UnderUnits.push_obj_mk hU headPair rfl F₃) ≪≫
    asIso (BicatCoslice.homMk (X := (⟨_, _⟩ : BicatCoslice (U twoLabel)))
      (Y := ⟨aP, FP⟩) Rr Vr), j.symm ≪≫ asIso (BicatCoslice.homMk
      (X := (⟨o, Fo⟩ : BicatCoslice (U oneLabel)))
      (Y := ⟨_, (labelHom hM fstLabel (hU _) rfl).obj FE⟩) S VS) ≪≫ eqToIso qg,
    ?_⟩
  simp only [Functor.map_comp, eqToHom_map, eg, hcomp₁, er, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, asIso_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc]

omit hx₃ hx₃a hF₃ hf₁ hg₀ hRf hRf₁ hVf hRg hRg₀ hVg

include hU hW hu hue huN in
/-- **Snakes of curves give folded snakes** of the value of their cap. -/
theorem hasFoldedSnake_of_rows
    {κl : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌} {κf₀ κg₀ κl₀ κe : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌}
    (hf₁ : cutsAt (const ⦋0⦌ ⦋1⦌ 1) κf = labelCut foldLast κ₃)
    (hg₀ : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κg = labelCut foldHead κ₃)
    (hP : labelCut headPair κ₃ = κP) (hc : labelCut fstLabel κg = κc)
    (hs₂ : cutsAt (δ (2 : Fin 3)) κs = labelCut gammaFold κf)
    (hs₀ : cutsAt (δ (0 : Fin 3)) κs = labelCut gammaFold κg)
    (hl₀ : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κl = labelCut lastLabel κ₃)
    (hl₁ : cutsAt (const ⦋0⦌ ⦋1⦌ 1) κl = labelCut fstLabel κP)
    (γf : SSet.Edge (labelCut fstLabel κf) (stillCut 1 κf₀))
    (γg : SSet.Edge (labelCut sndLabel κg) (stillCut 1 κg₀))
    (γs : SSet.Edge (cutsAt (δ (1 : Fin 3)) κs) (stillCut 1 κs₀))
    (γl : SSet.Edge κl (stillCut 1 κl₀))
    (he : labelCut sndLabel (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κf) = κe)
    (hE : ∀ {a : LabelBicat hM (1 : ℕ)} {x : levelPoint (pinned (labelCells M 1)) 0}
      {Fa : U (1 : ℕ) ⟶ a}, imageAt (pinnedι _) x = (curveCells φ 1 0 0).app (op ⦋0⦌) κe →
      markOf (pinnedMark _) x = a.mark → IsBoundary W (u 1) κe x Fa.edge →
      Nonempty ((⟨a, Fa⟩ : BicatCoslice (U (1 : ℕ))) ≅ UnderUnits.base (1 : ℕ)))
    {aP : LabelBicat hM twoLabel} {xP : levelPoint (pinned (labelCells M 2)) 0}
    {FP : U twoLabel ⟶ aP}
    (hxP : imageAt (pinnedι _) xP = (curveCells φ 2 0 0).app (op ⦋0⦌) κP)
    (hxPa : markOf (pinnedMark _) xP = aP.mark) (hFP : IsBoundary W (u 2) κP xP FP.edge)
    {a o : LabelBicat hM oneLabel} (ha : (labelMap hM gammaFold).obj aP = a) {R : a ⟶ o}
    {Fo : U oneLabel ⟶ o}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) κc)
    (hR₀ : startOf R.edge = labelPin gammaFold xP)
    {V : (labelHom hM gammaFold (hU _) ha).obj FP ≫ R ⟶ Fo} (hV : IsRowValue W (u 1) κc V)
    (j : (⟨o, Fo⟩ : BicatCoslice (U oneLabel)) ≅ UnderUnits.base oneLabel) :
    UnderUnits.HasFoldedSnake hU ⟨aP, FP⟩
      (eqToHom (UnderUnits.push_obj_mk hU gammaFold ha FP) ≫
        BicatCoslice.homMk (X := ⟨a, (labelHom hM gammaFold (hU _) ha).obj FP⟩)
          (Y := (⟨o, Fo⟩ : BicatCoslice (U oneLabel))) R V ≫ j.hom) := by
  -- the point over three labels and the two halves at it
  obtain ⟨a₃, x₃, F₃, hx₃, hx₃a, hF₃⟩ :=
    exists_boundaryAt (e := U threeLabel) (hW 3) (hu 3) (hue 3) κ₃
  obtain ⟨aS, xS, FS, hxS, hxSa, hFS⟩ :=
    exists_boundaryAt (e := U twoLabel) (hW 2) (hu 2) (hue 2) (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κf)
  obtain ⟨aE, xE, FE, hxE, hxEa, hFE⟩ :=
    exists_boundaryAt (e := U twoLabel) (hW 2) (hu 2) (hue 2) (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κg)
  obtain ⟨Rf, hRf, hRf₀, hRf₁⟩ := exists_rowWithPins (φ := φ) (a := aS) κf hxS
    ((imageAt_labelPin_eq foldLast hx₃).trans (congrArg _ hf₁.symm)) hxSa
    (markOf_labelPin foldLast (a' := (labelMap hM foldLast).obj a₃) rfl hx₃a)
  obtain ⟨Vf, hVf⟩ := exists_isRowValue (R := Rf) (hW 2) (hu 2) hRf (by rw [hRf₀]; exact hFS)
    (by rw [hRf₁, hf₁]; exact hF₃.map_labelHom foldLast (huN foldLast) (hU _) rfl)
  obtain ⟨Rg, hRg, hRg₀, hRg₁⟩ := exists_rowWithPins (φ := φ) (b := aE) κg
    ((imageAt_labelPin_eq foldHead hx₃).trans (congrArg _ hg₀.symm)) hxE
    (markOf_labelPin foldHead (a' := (labelMap hM foldHead).obj a₃) rfl hx₃a) hxEa
  obtain ⟨Vg, hVg⟩ := exists_isRowValue (R := Rg) (hW 2) (hu 2) hRg
    (by rw [hRg₀, hg₀]; exact hF₃.map_labelHom foldHead (huN foldHead) (hU _) rfl)
    (by rw [hRg₁]; exact hFE)
  have := isIso_push_of_path hU hW hu hue huN fstLabel γf hRf hVf
  have := isIso_push_of_path hU hW hu hue huN sndLabel γg hRg hVg
  have hiso := isIso_fold_comp_fold hU hW hu hue huN hF₃ hf₁ hg₀ hRf hRf₁ hVf hRg hRg₀ hVg hs₂
    hs₀ γs
  obtain ⟨r, i, hri⟩ := exists_capFace hU hW hu huN hx₃ hx₃a hF₃ hg₀ hRg hRg₀ hVg hP hc
    (hRg₁ ▸ hxEa) hxP hxPa hFP ha hR hR₀ hV j
  obtain ⟨k⟩ := nonempty_iso_of_path hW hu hue γl
    ((imageAt_labelPin_eq lastLabel hx₃).trans (congrArg _ hl₀.symm))
    ((imageAt_labelPin_eq fstLabel hxP).trans (congrArg _ hl₁.symm))
    (markOf_labelPin lastLabel rfl hx₃a) (markOf_labelPin fstLabel rfl hxPa)
    (hl₀ ▸ hF₃.map_labelHom lastLabel (huN _) (hU _) rfl)
    (hl₁ ▸ hFP.map_labelHom fstLabel (huN _) (hU _) rfl)
  obtain ⟨u₁⟩ := hE ((imageAt_labelPin_eq sndLabel hxS).trans (congrArg _ he))
    (markOf_labelPin sndLabel (a' := (labelMap hM sndLabel).obj aS) rfl hxSa)
    (he ▸ hFS.map_labelHom sndLabel (huN _) (hU _) rfl)
  refine ⟨⟨a₃, F₃⟩, ⟨aS, FS⟩, ⟨aE, FE⟩, _, _, r, i,
    ⟨eqToIso (UnderUnits.push_obj_mk hU lastLabel rfl F₃) ≪≫ k ≪≫
      eqToIso (UnderUnits.push_obj_mk hU fstLabel rfl FP).symm⟩,
    ⟨eqToIso (UnderUnits.push_obj_mk hU sndLabel rfl FS) ≪≫ u₁⟩, ?_, ?_, hiso, hri⟩
  · simp only [Functor.map_comp, eqToHom_map]
    infer_instance
  · simp only [Functor.map_comp, eqToHom_map]
    infer_instance

end FusionFieldTheory.Extension
