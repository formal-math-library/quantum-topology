/-
The value on the upper half of a circle with its middle points moved along a loop of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedPair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcMemberAt
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice

/-!
# Points moved along parameters

For shifted cells with parameters whose rows do not depend on them and which on curves without
points do not either, a loop of parameters moves the upper half of a circle to itself with still
outer cut. So the value on this half absorbs the tensor of the cells of the loop at its two points.

## Main definitions and results

* `FusionFieldTheory.CircleValue.plainCurves`: curves without colours at a parameter.
* `FusionFieldTheory.CircleValue.exists_rowValue_movedParameters`: **points moved along a loop
  of parameters.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow CobordismLow.Slices
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index model)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.Extension
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.CircleValue

open SimplexCategory (δ const)
open scoped Bicategory

variable {K : SSet.{0}}

/-- Curves without colours at a parameter. -/
abbrev plainCurves (s : K _⦋0⦌) :
    Opens.fieldBord (colouredFrameType PUnit.{1}) ⟶ curves ⋙ tensorRight K :=
  Extension.forgetColour PUnit.{1} ≫ familyPoint s curves

/-- A path of curves without colours stands still. -/
theorem plainCurves_colourEdge (s : K _⦋0⦌) {X : Type} [TopologicalSpace X]
    (G : C(I × X, PUnit.{1})) {d : Local.Index 1}
    (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌) :
    ((plainCurves s).app d).app (op ⦋1⦌) (colourEdge G c) =
      ((curves ⋙ tensorRight K).obj d).σ 0 (((plainCurves s).app d).app (op ⦋0⦌)
        (((recolour (ContinuousMap.const X PUnit.unit)).app d).app (op ⦋0⦌) c)) :=
  (congrArg _ (colourEdge_eq_σ G (ContinuousMap.const X PUnit.unit) c fun _ _ ↦ rfl)).trans
    (SSet.σ_naturality_apply _ 0 _)

/-- An edge of curves with an edge of parameters. -/
def withParameters {d : Local.Index 1} (x : ((curves ⋙ tensorRight K).obj d) _⦋1⦌)
    (l : Δ[1] ⟶ K) : ((curves ⋙ tensorRight K).obj d) _⦋1⦌ :=
  (x.1, SSet.yonedaEquiv l)

/-- Its ends are those of the curves, at the ends of the parameters. -/
theorem δ_withParameters {s : K _⦋0⦌} {l : Δ[1] ⟶ K}
    (hl : ∀ i, intervalVertex i ≫ l = SSet.const s) {d : Local.Index 1}
    (x : ((curves ⋙ tensorRight K).obj d) _⦋1⦌) (z : (curves.obj d) _⦋0⦌) (i : Fin 2)
    (h : ((curves ⋙ tensorRight K).obj d).δ i x = (z, s)) :
    ((curves ⋙ tensorRight K).obj d).δ i (withParameters x l) = (z, s) := by
  refine Prod.ext (congrArg Prod.fst h :) ?_
  change K.δ i (SSet.yonedaEquiv l) = s
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective l
  rw [Equiv.apply_symm_apply]
  refine SSet.yonedaEquiv.symm.injective ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h' := hl 1
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h'
    simp only [SSet.yonedaEquiv_symm_zero] at h' ⊢
    exact h'
  · have h' := hl 0
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h'
    simp only [SSet.yonedaEquiv_symm_zero] at h' ⊢
    exact h'

/-- Curves without colours at a parameter are the curves there. -/
theorem plainCurves_app_zero (s : K _⦋0⦌) {d : Local.Index 1}
    (c : ((Opens.fieldBord (colouredFrameType PUnit.{1})).obj d) _⦋0⦌) :
    ((plainCurves s).app d).app (op ⦋0⦌) c =
      ((((Extension.forgetColour PUnit.{1}).app d).app (op ⦋0⦌) c), s) :=
  Prod.ext rfl (SSet.yonedaEquiv_const (X := K) s)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {W : joinIndex ⋙ (curves ⋙ tensorRight K) ⟶ onLevels shiftLevels ⋙ model C}
  {φ : forgetLast ⋙ curves ⟶ model C}

/-- Shifted cells with parameters whose outer faces are rows without parameters are strict
boundaries. -/
theorem isStrictBoundary_parameters {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ) (m : ℕ) :
    IsStrictBoundary (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) W m
      ((unitVertices C p).app (Index.mk m (cellIndex 0 0)) ≫
        (model C).map (headCell m 0 0)) :=
  isStrictBoundary_of_eq _ W _ hh (ht.trans (NatTrans.ext (funext fun d ↦ by
    change fst _ _ ≫ curves.map _ ≫ φ.app d = curves.map _ ▷ K ≫ fst _ _ ≫ φ.app d
    rw [whiskerRight_fst_assoc]))) m

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {h₁ : 𝟙_ SSet.{0} ⟶ (model C).obj (Index.mk 1 (cellIndex 0 0))}
  {h₂ : 𝟙_ SSet.{0} ⟶ (model C).obj (Index.mk 2 (cellIndex 0 0))}
  {u₁ : levelPoint (pinned (labelCells (model C) 1)) 0}
  {u₂ : levelPoint (pinned (labelCells (model C) 2)) 0}
  {e₀ : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ model C}

/-- **Points moved along a loop of parameters.** For cells with parameters whose rows do not
depend on them and which do not on curves without points, the value on the upper half of a circle
absorbs the tensor of the inverses of the cells of a loop of parameters at its two points, pinned
still. -/
theorem exists_rowValue_movedParameters
    (hW₁ : IsStrictBoundary
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) W 1 h₁)
    (hW₂ : IsStrictBoundary
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) W 2 h₂)
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    (he : Functor.whiskerLeft joinIndex (emptyFamilyIncl K) ≫ W =
      Functor.whiskerLeft joinIndex (emptyFamilyPoint K) ≫ e₀)
    {s : K _⦋0⦌} {l : Δ[1] ⟶ K} (hl : ∀ i, intervalVertex i ≫ l = SSet.const s)
    {xP : levelPoint (pinned (labelCells (model C) 2)) 0}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 2 0 0).app
        (op ⦋0⦌) (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
          (middlePath (plainCurves s) (ContinuousMap.const I PUnit.unit))))
    {e₁ e₂ e a₁ a₂ a o : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM a₁ a₂ a) {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary W u₂ (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
      (middlePath (plainCurves s) (ContinuousMap.const I PUnit.unit))) xP Fm.edge)
    {G : a ⟶ o}
    (hG : mapPoint (pinnedι _) G.edge =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
        (op ⦋0⦌) (cutsAt (δ (0 : Fin 3))
          (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))))
    (hGs : startOf G.edge = labelPin gammaFold xP) {F₂ : e ⟶ o}
    {Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ G ⟶ F₂}
    (hVg : IsRowValue W u₁ (cutsAt (δ (0 : Fin 3))
      (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))) Vg) :
    ∃ (w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
        (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm)
      (w₂ : (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm ≅
        (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm),
      IsBoundaryIso W u₁
          ((((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
            (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)),
              SSet.yonedaEquiv l)) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌)
          (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP)) w₁ ∧
        IsBoundaryIso W u₁
          ((((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
            (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)),
              SSet.yonedaEquiv l)) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌)
          (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin sndLabel xP)) w₂ ∧
        (((TensorObj.pairIso t t').app Fm).inv ≫
          (TensorObj.tensor t t').map (Prod.mkHom w₁.inv w₂.inv) ≫
            ((TensorObj.pairIso t t').app Fm).hom) ▷ G ≫ Vg = Vg := by
  let q := plainCurves s
  let γ₀ := ContinuousMap.const I PUnit.unit.{1}
  let γ := withParameters (movedPair q γ₀) l
  let κ₁ := withParameters (movedUpperPath q γ₀) l
  set φK := Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ
  set z := ((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ₀) with hz
  set κ := cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle PUnit.unit))
  have hcell : ∀ (m n : ℕ) (x : ((curves ⋙ tensorRight K).obj (lineIndex m ⦋n⦌)) _⦋1⦌)
      (c : (curves.obj (lineIndex m ⦋n⦌)) _⦋0⦌), x.1 = (curves.obj _).σ 0 c →
      (curveCells φK m n 0).app (op ⦋1⦌) x = ((labelCells (model C) m _⦋n⦌) _⦋0⦌).σ 0
        ((curveCells φ m n 0).app (op ⦋0⦌) c) := fun m n x c hx ↦ by
    rw [curveCells_whiskerLeft]
    exact (congrArg ((curveCells φ m n 0).app (op ⦋1⦌)) hx).trans
      (SSet.σ_naturality_apply (curveCells φ m n 0) 0 c)
  have hend : ∀ {m n : ℕ} (G : C(I × ℝ, PUnit.{1}))
      (c : ((Opens.fieldBord (colouredFrameType ℝ)).obj (lineIndex m ⦋n⦌)) _⦋0⦌) (i : Fin 2),
      ((curves ⋙ tensorRight K).obj (lineIndex m ⦋n⦌)).δ i
          (((plainCurves s).app _).app (op ⦋1⦌) (colourEdge G c)) =
        ((((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌)
          (((recolour (ContinuousMap.const ℝ PUnit.unit)).app _).app (op ⦋0⦌) c), s)) := by
    intro m n G c i
    rw [plainCurves_colourEdge, ← plainCurves_app_zero]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
    · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
  let cu := ((Extension.forgetColour PUnit.{1}).app (lineIndex 1 ⦋1⦌)).app (op ⦋0⦌)
    (((recolour (ContinuousMap.const ℝ PUnit.unit)).app _).app (op ⦋0⦌) lineArrowVertex)
  have hcu : κ = (cu, s) :=
    (δ_movedUpperPath q γ₀ rfl 1).symm.trans (hend _ _ 1)
  have hcu₁ : (movedUpperPath q γ₀).1 =
      (curves.obj _).σ 0 cu :=
    congrArg Prod.fst (plainCurves_colourEdge s _ _)
  have hempty : ∃ x : (emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌,
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ = ((emptyFamilyIncl K).app _).app (op ⦋0⦌) (x, s) ∧
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ₁ = ((emptyFamilyIncl K).app _).app (op ⦋1⦌)
        ((emptyLines.obj _).σ 0 x, SSet.yonedaEquiv l) := by
    refine ⟨⟨cutsAt (F := curves) (const ⦋0⦌ ⦋1⦌ 1) cu, ?_⟩, ?_, ?_⟩
    · have e : const ⦋0⦌ ⦋1⦌ 1 = δ (0 : Fin 2) := by decide
      rw [e]
      exact total_map_lineArrow_target
    · exact (congrArg (cutsAt _) hcu).trans rfl
    · exact Prod.ext ((congrArg (cutsAt (F := curves) (const ⦋0⦌ ⦋1⦌ 1)) hcu₁).trans
        (SSet.σ_naturality_apply (curves.map _) 0 cu)) rfl
  obtain ⟨x₀, hx₀, hx₁⟩ := hempty
  have hγ : ∀ i, ((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ i γ = z := fun i ↦ by
    rw [hz, ← δ_movedPair q γ₀ rfl i]
    exact (δ_withParameters hl _ _ i (hend _ _ i)).trans (hend _ _ i).symm
  have hκ : ∀ i, ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋1⦌)).δ i κ₁ = κ := fun i ↦
    (δ_withParameters hl _ cu i (hend _ _ i)).trans hcu.symm
  have hγs : (curveCells φK 2 0 0).app (op ⦋1⦌) γ = ((labelCells (model C) 2 _⦋0⦌) _⦋0⦌).σ 0
      ((curveCells φK 2 0 0).app (op ⦋0⦌) z) := by
    refine (hcell 2 0 γ _ (congrArg Prod.fst (plainCurves_colourEdge s _ _))).trans ?_
    rw [hz, ← δ_movedPair q γ₀ rfl 1, curveCells_whiskerLeft]
    exact congrArg _ (congrArg ((curveCells φ 2 0 0).app (op ⦋0⦌))
      (congrArg Prod.fst (hend _ _ 1)).symm)
  have hκs : (curveCells φK 1 1 0).app (op ⦋1⦌) κ₁ = ((labelCells (model C) 1 _⦋1⦌) _⦋0⦌).σ 0
      ((curveCells φK 1 1 0).app (op ⦋0⦌) κ) := by
    refine (hcell 1 1 κ₁ cu hcu₁).trans ?_
    rw [hcu, curveCells_whiskerLeft]
    rfl
  have hlast : IsBoundaryIso W u₁ (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ₁)
      (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 (endOf G.edge)) (Iso.refl F₂) := by
    rw [hx₁]
    have hP : IsBoundary e₀ u₁ (imageCurve (emptyFamilyPoint K) (x₀, s)) (endOf G.edge)
        F₂.edge := by
      refine (isBoundary_whiskerLeft_iff (emptyFamilyPoint K) e₀).1 ?_
      rw [← he]
      refine (isBoundary_whiskerLeft_iff (emptyFamilyIncl K) W).2 ?_
      have h := hVg.isBoundary.2
      rw [hx₀] at h
      exact h
    have := isBoundaryIso_refl_of_still (q := emptyFamilyPoint K) (W₀ := e₀) hP
      (κ := ((emptyLines.obj _).σ 0 x₀, SSet.yonedaEquiv l))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) rfl
    rw [← he] at this
    obtain ⟨E, hE, hh⟩ := this
    refine ⟨E, ?_, hh⟩
    have hE' := (isPinnedBox_whiskerLeft_iff (emptyFamilyIncl K) W).1 hE
    change IsPinnedBox W E (cutsAt _ (imageCurve (emptyFamilyIncl K) _)) _
    convert hE' using 1
    exact cutsAt_imageCurve _ _ _
  obtain ⟨w₁, w₂, hw₁, hw₂, h⟩ := hVg.exists_absorbed_loop hW₁ hW₂ hu₁ hu₂ hfst hsnd hfold hγ hγs
    hκ hκs (Prod.ext (congrArg Prod.fst (cutsAt_movedUpperPath_fold q γ₀) :) rfl) hxP t t'
    hFm hG hGs
    hlast
  have e₁ : (((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)),
        SSet.yonedaEquiv l) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌) =
      labelCut fstLabel γ :=
    Prod.ext ((congrArg Prod.fst (labelCut_movedPair_fst q γ₀)).trans
      (congrArg Prod.fst (plainCurves_colourEdge s _ _))).symm rfl
  have e₂ : (((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)),
        SSet.yonedaEquiv l) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌) =
      labelCut sndLabel γ :=
    Prod.ext ((congrArg Prod.fst (labelCut_movedPair_snd q γ₀)).trans
      (congrArg Prod.fst (plainCurves_colourEdge s _ _))).symm rfl
  exact ⟨w₁, w₂, e₁ ▸ hw₁, e₂ ▸ hw₂, h⟩

end FusionFieldTheory.CircleValue
