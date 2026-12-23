/-
The label of a constant circle with one middle point moved along a loop of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ChangedCup
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedParameters
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.RepinnedMiddle

/-!
# The moved reference circle

Let halves of the constant circle at a parameter be read as the halves of a selected circle.  With
the middle pinned over two labels, the moves of both points along one loop of parameters fix the
second half.  When these moves are as many as the loops, any other move of the middle changes the
cup, so the halves pasted with it are read as a label which gets nothing from the selected one.

## Main results

* `FusionFieldTheory.CircleValue.exists_middlePins`: pins and boundaries over two labels.
* `FusionFieldTheory.CircleValue.cutsAt_circleChain_middle`: the middle cut is the fold of two.
* `FusionFieldTheory.CircleValue.exists_label_of_movedPoint`: **the moved reference circle.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism CobordismLow CobordismLow.Slices
open MonoidalCategory (tensorRight)
open HigherCat hiding cellIndex
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index model)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open SimplexCategory (δ const)
open TensorCat TensorCat.FinBimodCat
open scoped unitInterval Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

section Middle

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Index.mk 2 (cellIndex 0 0))}
  {u₁ : levelPoint (pinned (labelCells M 1)) 0} {u₂ : levelPoint (pinned (labelCells M 2)) 0}

/-- **Pins over two labels.**  Over a cut of two labels there are pins, with a boundary from the
head between objects over two labels, the fold of which starts at the given object. -/
theorem exists_middlePins (hW₂ : IsStrictBoundary φ W 2 h₂)
    (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0) (hfold : labelPin gammaFold u₂ = u₁)
    {e : LabelBicat hM oneLabel} (hue : markOf (pinnedMark _) u₁ = e.mark)
    (z : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌) :
    ∃ (xP : levelPoint (pinned (labelCells M 2)) 0) (e₁ e₂ a₁ a₂ a : LabelBicat hM oneLabel)
      (t : TensorObj hM e₁ e₂ e) (t' : TensorObj hM a₁ a₂ a) (Fm : t.pair ⟶ t'.pair),
      imageAt (pinnedι _) xP = (curveCells φ 2 0 0).app (op ⦋0⦌) z ∧
      markOf (pinnedMark _) (labelPin gammaFold xP) = a.mark ∧
      IsBoundary W u₂ z xP Fm.edge := by
  let xP : levelPoint (pinned (labelCells M 2)) 0 :=
    pinPoint ((curveCells φ 2 0 0).app (op ⦋0⦌) z)
  let p : LabelBicat hM twoLabel := ⟨markOf (pinnedMark _) u₂⟩
  let p' : LabelBicat hM twoLabel := ⟨markOf (pinnedMark _) xP⟩
  have he : (labelMap hM gammaFold).obj p = e := by
    have h := (markOf_labelPin gammaFold (a' := (labelMap hM gammaFold).obj p) rfl
      (x := u₂) rfl).symm.trans ((congrArg (markOf _) hfold).trans hue)
    obtain ⟨m⟩ := e
    exact congrArg MarkedBicat.mk h
  obtain ⟨Fm, hFm⟩ := exists_isBoundary (a := p') (e := p) hW₂ hu₂ rfl
    (x := xP) (mapPoint_pinnedι_pinPoint _) rfl
  exact ⟨xP, _, _, _, _, _, ⟨p, rfl, rfl, he⟩, ⟨p', rfl, rfl, rfl⟩, Fm, mapPoint_pinnedι_pinPoint _,
    markOf_labelPin gammaFold rfl rfl, hFm⟩

end Middle

/-- The middle cut of a constant circle is the fold of the two points of its middle. -/
theorem cutsAt_circleChain_middle {Y : Type} [TopologicalSpace Y] {F : Local.Diagram 1}
    (q : Opens.fieldBord (colouredFrameType Y) ⟶ F) (γ : C(I, Y)) :
    cutsAt (const ⦋0⦌ ⦋2⦌ 1) (circleChain q (ContinuousMap.const UnitCircle (γ 0))) =
      labelCut gammaFold ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)) := by
  have h : cutsAt (const ⦋0⦌ ⦋1⦌ 0) ((F.obj (lineIndex 1 ⦋1⦌)).δ 1 (upperPath q γ)) =
      labelCut gammaFold ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)) :=
    (SSet.δ_naturality_apply _ 1 (upperPath q γ)).trans
      ((congrArg _ (cutsAt_upperPath_fold q γ)).trans
        (SSet.δ_naturality_apply (F.map (labelLine gammaFold ⦋0⦌)) 1 _).symm)
  rw [δ₁_upperPath] at h
  exact ((cutsAt_cutsAt _ _ _).trans (congrArg (cutsAt · _) (by decide))).symm.trans h

section Moved

universe w v o

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {D : Type o} [Bicategory.{w, v} D]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k D} {c : FinBimodCat k (vect k) E}
  {adj : R.one c ⊣ R.one P.evaluation} {X : R.pt (vect k) ⟶ R.pt E} {cap : R.one c ⟶ X}
  {cup : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {K : SSet.{0}}
  {W : joinIndex ⋙ (curves ⋙ tensorRight K) ⟶ onLevels shiftLevels ⋙ model C}
  {φ : forgetLast ⋙ curves ⟶ model C}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ (model C).obj (Index.mk 1 (cellIndex 0 0))}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ (model C).obj (Index.mk 2 (cellIndex 0 0))}
  {u₁ : levelPoint (pinned (labelCells (model C) 1)) 0}
  {u₂ : levelPoint (pinned (labelCells (model C) 2)) 0}
  {empty : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ model C}

set_option maxHeartbeats 800000 in
/-- **The moved reference circle.**  Halves of the constant circle at a parameter, read as the
halves of a selected circle, have halves through given pins over two labels.  If the tensors of
the cells of a family of loops at the two points are distinct, the halves pasted with any other
tensor of a cell at the first point and the identity are read as a label to which nothing comes
from the selected one. -/
theorem exists_label_of_movedPoint (h : Boundary.CircleHalves P R adj cap cup)
    {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)} (S : Boundary.LoopSelection h A)
    {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite c P.evaluation Q)
    (L : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [L.functor.Additive]
    (hL : ∀ Y, R.two Y ▷ R.one P.evaluation ≫ h.adj'.counit =
      (R.comp cQ).hom ≫ R.two (L.functor.obj Y) ≫ (R.unit (vect k)).hom)
    (Φ : LabelBicat hM oneLabel ⥤ᵖ D) [∀ x y, (Φ.mapFunctor x y).Faithful]
    (hW₁ : IsStrictBoundary
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) W 1 h₁)
    (hW₂ : IsStrictBoundary
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) W 2 h₂)
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    (he : Functor.whiskerLeft joinIndex (emptyFamilyIncl K) ≫ W =
      Functor.whiskerLeft joinIndex (emptyFamilyPoint K) ≫ empty)
    {s : K _⦋0⦌} {e a b b' : LabelBicat hM oneLabel} (hue : markOf (pinnedMark _) u₁ = e.mark)
    (η₀ : Bicategory.Equivalence (Φ.obj a) (R.pt (vect k)))
    (η₁ : Bicategory.Equivalence (Φ.obj b) (R.pt E)) {f T : a ⟶ b} {g : b ⟶ a}
    (j₁ : Φ.map f ≅ (η₀.hom ≫ R.one c) ≫ η₁.inv)
    (j₂ : Φ.map g ≅ η₁.hom ≫ R.one P.evaluation ≫ η₀.inv)
    (m : Φ.map T ≅ (η₀.hom ≫ X) ≫ η₁.inv) (cf : f ⟶ T) (cg : T ≫ g ⟶ 𝟙 a)
    (hcf : Φ.map₂ cf ≫ m.hom = j₁.hom ≫ (η₀.hom ◁ cap) ▷ η₁.inv)
    (hcg : Φ.map₂ cg ≫ (Φ.mapId a).hom ≫ η₀.unit.hom ≫ η₀.hom ◁ (λ_ η₀.inv).inv =
      (conjugateMapCompIso Φ η₀ η₁ m j₂).hom ≫ η₀.hom ◁ (cup ▷ η₀.inv))
    {Fa : e ⟶ a} (hFa : IsInvertible Fa) {F₁ : e ⟶ b} (w : Fa ≫ T ≅ F₁)
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
        (op ⦋0⦌) (cutsAt (δ (2 : Fin 3))
          (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
        (op ⦋0⦌) (cutsAt (δ (0 : Fin 3))
          (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))))
    (hfg : endOf f.edge = startOf g.edge)
    (hVf : IsRowValue W u₁ (cutsAt (δ (2 : Fin 3))
      (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit)))
        (Fa ◁ cf ≫ w.hom))
    (hVg : IsRowValue W u₁ (cutsAt (δ (0 : Fin 3))
      (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit)))
        (w.inv ▷ g ≫ (α_ Fa T g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom))
    {xP : levelPoint (pinned (labelCells (model C) 2)) 0}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 2 0 0).app
        (op ⦋0⦌) (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
          (middlePath (plainCurves s) (ContinuousMap.const I PUnit.unit))))
    (hxb : markOf (pinnedMark _) (labelPin gammaFold xP) = b'.mark)
    {e₁ e₂ a₁ a₂ : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM a₁ a₂ b') {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary W u₂ (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
      (middlePath (plainCurves s) (ContinuousMap.const I PUnit.unit))) xP Fm.edge)
    (l : G → ((Δ[1] : SSet.{0}) ⟶ K)) (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (w₁ : G → ((labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
      (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm))
    (w₂ : G → ((labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm ≅
      (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm))
    (hw₁ : ∀ γ, IsBoundaryIso W u₁
      ((((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
        (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0))),
          SSet.yonedaEquiv (l γ)) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌)
      (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP)) (w₁ γ))
    (hw₂ : ∀ γ, IsBoundaryIso W u₁
      ((((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
        (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1))),
          SSet.yonedaEquiv (l γ)) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌)
      (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin sndLabel xP)) (w₂ γ))
    (hinj : Function.Injective fun γ ↦ ((TensorObj.pairIso t t').app Fm).inv ≫
      (TensorObj.tensor t t').map (Prod.mkHom (w₁ γ).inv (w₂ γ).inv) ≫
        ((TensorObj.pairIso t t').app Fm).hom)
    (x : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ⟶
      (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm) [IsIso x]
    (hne : ∀ γ, ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom (w₁ γ).inv (w₂ γ).inv) ≫
          ((TensorObj.pairIso t t').app Fm).hom ≠
      ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom x (𝟙 _)) ≫
          ((TensorObj.pairIso t t').app Fm).hom) :
    ∃ (f' : a ⟶ b') (g' : b' ⟶ a)
      (Vf : Fa ≫ f' ⟶ (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm)
      (Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ g' ⟶ Fa)
      (θ : f' ≫ g' ⟶ 𝟙 a) (y : Q ⟶ regular (vect k))
      (i : Φ.map (f' ≫ g') ≅ η₀.hom ≫ R.one Q ≫ η₀.inv),
      mapPoint (pinnedι _) f'.edge =
        (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
          (op ⦋0⦌) (cutsAt (δ (2 : Fin 3))
            (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
          (op ⦋0⦌) (cutsAt (δ (0 : Fin 3))
            (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))) ∧
      startOf f'.edge = startOf f.edge ∧ endOf f'.edge = labelPin gammaFold xP ∧
      startOf g'.edge = labelPin gammaFold xP ∧ endOf g'.edge = endOf g.edge ∧
      IsRowValue W u₁ (cutsAt (δ (2 : Fin 3))
        (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))) Vf ∧
      IsRowValue W u₁ (cutsAt (δ (0 : Fin 3))
        (circleChain (plainCurves s) (ContinuousMap.const UnitCircle PUnit.unit))) Vg ∧
      (∀ z : L.functor.obj S.label ⟶ y, z = 0) ∧
      (α_ Fa f' g').inv ≫ (Vf ≫ ((TensorObj.pairIso t t').app Fm).inv ≫
          (TensorObj.tensor t t').map (Prod.mkHom x (𝟙 _)) ≫
            ((TensorObj.pairIso t t').app Fm).hom) ▷ g' ≫ Vg = Fa ◁ θ ≫ (ρ_ Fa).hom ∧
      Φ.map₂ θ ≫ (Φ.mapId a).hom ≫ η₀.unit.hom ≫ η₀.hom ◁ (λ_ η₀.inv).inv =
        i.hom ≫ η₀.hom ◁ ((R.two y ≫ (R.unit (vect k)).hom) ▷ η₀.inv) := by
  let q := plainCurves s
  let γ₀ := ContinuousMap.const I PUnit.unit.{1}
  set κ := circleChain q (ContinuousMap.const UnitCircle PUnit.unit) with hκ
  have hmid : cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ =
      labelCut gammaFold (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
        (middlePath q γ₀)) := cutsAt_circleChain_middle q γ₀
  -- the halves at the pins over two labels
  obtain ⟨f', g', F₁', Vf, Vg, θ₁, τ, hf', hg', hf's, hf't, hg's, hg't, hVf', hVg', hτinj, hτiso,
      hτfix, hτ⟩ := exists_repinnedMiddle (b' := b') hW₁ hu₁ hue κ hf hg hfg hVf hVg
    (y := labelPin gammaFold xP)
    (by rw [hmid]; exact imageAt_labelPin_eq gammaFold hxP) hxb
  obtain rfl : F₁' = (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm := by
    refine hVf'.isBoundary.2.eq ?_
    rw [hf't, show cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) κ) = cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ
      from (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) (by decide)), hmid]
    exact hFm.map_labelHom gammaFold hfold t.fold_eq t'.fold_eq
  -- moves of both points along one loop fix the second half
  let pm (ψ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ⟶ _)
      (ψ' : (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm ⟶ _) :=
    ((TensorObj.pairIso t t').app Fm).inv ≫ (TensorObj.tensor t t').map (Prod.mkHom ψ ψ') ≫
      ((TensorObj.pairIso t t').app Fm).hom
  have hiso : ∀ ψ ψ', IsIso ψ → IsIso ψ' → IsIso (pm ψ ψ') := fun ψ ψ' _ _ ↦ by
    have : IsIso (Prod.mkHom ψ ψ') := (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
    exact IsIso.comp_isIso' (Iso.isIso_inv _)
      (IsIso.comp_isIso' (Functor.map_isIso _ (Prod.mkHom ψ ψ')) (Iso.isIso_hom _))
  have hfix : ∀ γ, pm (w₁ γ).inv (w₂ γ).inv ▷ g' ≫ Vg = Vg := fun γ ↦ by
    obtain ⟨v₁, v₂, hv₁, hv₂, hv⟩ := exists_rowValue_movedParameters hW₁ hW₂ hu₁ hu₂ hfst hsnd
      hfold he (hl γ) hxP t t' hFm hg' hg's hVg'
    rwa [hv₁.unique (hw₁ γ), hv₂.unique (hw₂ γ)] at hv
  have hD : ∀ γ, IsIso (pm (w₁ γ).inv (w₂ γ).inv) := fun γ ↦
    hiso _ _ inferInstance inferInstance
  have : IsIso (τ (pm x (𝟙 _))) := hτiso _ (hiso _ _ inferInstance inferInstance)
  obtain ⟨θ, y, i, hy, hθ, hread⟩ := Boundary.exists_label_of_changedCup h S cQ L hL Φ η₀ η₁ j₁ j₂
    m cf cg hcf hcg hFa w (fun γ ↦ τ (pm (w₁ γ).inv (w₂ γ).inv)) (fun γ ↦ hτiso _ (hD γ))
    (hτinj.comp hinj) (fun γ ↦ hτfix _ (hfix γ)) (M := τ (pm x (𝟙 _)))
    fun γ e ↦ hne γ (hτinj e)
  refine ⟨f', g', Vf, Vg, θ₁.hom ≫ θ, y, Φ.map₂Iso θ₁ ≪≫ i, hf', hg', hf's, hf't, hg's, hg't,
    hVf', hVg', hy, ?_, ?_⟩
  · refine (hτ (pm x (𝟙 _))).trans ?_
    rw [Category.assoc, hθ, Bicategory.whiskerLeft_comp_assoc]
  · rw [PrelaxFunctor.map₂_comp, Category.assoc, hread]
    simp

end Moved

end FusionFieldTheory.CircleValue

end
