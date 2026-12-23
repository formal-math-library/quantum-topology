/-
The moves of the middle of the constant circle of a selected point along the loops.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.FaithfulPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedParameters
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.PairImages

/-!
# Distinct moves of the middle

With the middle of the constant circle at the member pinned over two labels, the cells of the loops
at its two points move the fold of the two boundaries differently for different elements, and never
as a non-trivial cell of the first boundary alone does.  For the two boundaries are the regular
ones of the cap between invertible 1-morphisms, below which pairs of cells are determined by their
tensor product.

## Main results

* `FusionFieldTheory.CircleValue.labelCut_middlePath_plainCurves`: the two points of the middle.
* `FusionFieldTheory.SelectedPointData.injective_middleMoves`: **distinct moves.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CobordismLow HigherBord Canon.Bordism
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model Index)
open CobordismLow.Slices (forgetLast middlePoint)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Codiagonal (lifts proj onLevels shiftLevels lineIndex)
open FusionFieldTheory.Extension (IsBoundary IsBoundaryIso headValue curveCells labelCut labelPin
  imageAt_labelPin_eq)
open scoped Bicategory unitInterval

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- At a parameter the two images of the middle are the two points of the middle. -/
theorem labelCut_middlePath_plainCurves {K : SSet.{0}} (s : K _⦋0⦌) (β : Fin 2) :
    labelCut (![fstLabel, sndLabel] β) (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
        (middlePath (plainCurves s) (ContinuousMap.const I PUnit.unit))) =
      ((((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint β)), s) := by
  rw [← δ_movedPair (plainCurves s) (ContinuousMap.const I PUnit.unit) rfl 1]
  refine (SSet.δ_naturality_apply ((curves ⋙ tensorRight K).map
    (Extension.labelLine (![fstLabel, sndLabel] β) ⦋0⦌)) 1 _).trans ?_
  fin_cases β
  · refine (congrArg _ ((labelCut_movedPair_fst _ _).trans (plainCurves_colourEdge s _ _))).trans
      ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).trans ((plainCurves_app_zero s _).trans ?_))
    exact Prod.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl) rfl
  · refine (congrArg _ ((labelCut_movedPair_snd _ _).trans (plainCurves_colourEdge s _ _))).trans
      ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).trans ((plainCurves_app_zero s _).trans ?_))
    exact Prod.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl) rfl

end FusionFieldTheory.CircleValue

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

open CircleValue (curves plainCurves middlePath unitVertices) in
/-- **Distinct moves.**  If the cap's second boundary is read at every downward segment, the cells
of the loops at the two points of the middle of the constant circle at the member move the fold
differently for different elements, and never as a non-trivial cell of the first point alone; the
cell of a non-trivial element at the first point is non-trivial. -/
theorem SelectedPointData.injective_middleMoves
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
    (h : ∀ (n : DimensionOne.Lists.Name)
      (d : (DimensionOne.openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌),
      (DimensionOne.toListBord.app _).app (op ⦋0⦌) d =
        DimensionOne.Lists.familyVertex (DimensionOne.Lists.singlePoint false n) →
      ∀ {x y : LabelBicat hN oneLabel} (f : x ⟶ y),
      SSet.π₀.mk (mapPoint (pinnedι (labelCells (model (A ⋙ truncation 2 1)) 1)) f.edge) =
        SSet.π₀.mk ((CircleValue.familyAt (S.lifting.values ≫ Functor.whiskerLeft
            (onLevels shiftLevels) (Canon.InjectiveReplacement.map
              (Functor.uncurry.map (Functor.whiskerRight ι (truncation 2 1))))) 1
          (CircleValue.pointAt ((CircleValue.openCurves.app _).app (op ⦋0⦌) d))).app (op ⦋0⦌)
            S.lifting.base) →
      ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ x)
        (V : y ⟶ S.cap.x (VecG.finTensorCat k ω).mop),
        IsInvertible U ∧ IsInvertible V ∧ Nonempty (U ≫ f ≫ V ≅ S.cap.v))
    {u₁ : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 1)) 0}
    {u₂ : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 2)) 0}
    (hu₁ : imageAt (pinnedι _) u₁ = headValue
      ((unitVertices _ pp).app (Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    {xP : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 2)) 0}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells (Functor.whiskerLeft forgetLast
          (Canon.mapSpace.proj curves (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))) ≫
            strictHom u) 2 0 0).app (op ⦋0⦌)
        (((curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))).obj
          (lineIndex 2 ⦋0⦌)).δ 1
            (middlePath (plainCurves S.lifting.base) (ContinuousMap.const I PUnit.unit))))
    {e₁ e₂ e a₁ a₂ a' : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (t : TensorObj (Local.isSymmetricMonoidalComplete_curry_model hC) e₁ e₂ e)
    (t' : TensorObj (Local.isSymmetricMonoidalComplete_curry_model hC) a₁ a₂ a')
    {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary (F := curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₂
      (((curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))).obj
        (lineIndex 2 ⦋0⦌)).δ 1
          (middlePath (plainCurves S.lifting.base) (ContinuousMap.const I PUnit.unit))) xP Fm.edge)
    (w₁ : G → ((labelHom _ fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
      (labelHom _ fstLabel t.fst_eq t'.fst_eq).obj Fm))
    (w₂ : G → ((labelHom _ sndLabel t.snd_eq t'.snd_eq).obj Fm ≅
      (labelHom _ sndLabel t.snd_eq t'.snd_eq).obj Fm))
    (hw₁ : ∀ γ, IsBoundaryIso
      (F := curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₁
      ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
        (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)),
          SSet.yonedaEquiv (circleProj ≫ S.lifting.loop γ))
      (((pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋0⦌) _⦋0⦌).σ 0
        (labelPin fstLabel xP)) (w₁ γ))
    (hw₂ : ∀ γ, IsBoundaryIso
      (F := curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₁
      ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
        (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)),
          SSet.yonedaEquiv (circleProj ≫ S.lifting.loop γ))
      (((pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋0⦌) _⦋0⦌).σ 0
        (labelPin sndLabel xP)) (w₂ γ)) :
    Function.Injective (fun γ ↦ ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom (w₁ γ).inv (w₂ γ).inv) ≫
          ((TensorObj.pairIso t t').app Fm).hom) ∧
      (∀ γ, γ ≠ 1 → (w₁ γ).inv ≠ 𝟙 _) ∧
      ∀ x : (labelHom _ fstLabel t.fst_eq t'.fst_eq).obj Fm ⟶
          (labelHom _ fstLabel t.fst_eq t'.fst_eq).obj Fm,
        IsIso x → x ≠ 𝟙 _ → ∀ γ,
          ((TensorObj.pairIso t t').app Fm).inv ≫
              (TensorObj.tensor t t').map (Prod.mkHom (w₁ γ).inv (w₂ γ).inv) ≫
                ((TensorObj.pairIso t t').app Fm).hom ≠
            ((TensorObj.pairIso t t').app Fm).inv ≫
              (TensorObj.tensor t t').map (Prod.mkHom x (𝟙 _)) ≫
                ((TensorObj.pairIso t t').app Fm).hom := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have q₀ := CircleValue.labelCut_middlePath_plainCurves S.lifting.base 0
  have q₁ := CircleValue.labelCut_middlePath_plainCurves S.lifting.base 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at q₀ q₁
  have hz₀ := (imageAt_labelPin_eq fstLabel hxP).trans (congrArg _ q₀)
  have hz₁ := (imageAt_labelPin_eq sndLabel hxP).trans (congrArg _ q₁)
  have hb₀ := hFm.map_labelHom fstLabel hfst t.fst_eq t'.fst_eq
  rw [q₀] at hb₀
  have hb₁ := hFm.map_labelHom sndLabel hsnd t.snd_eq t'.snd_eq
  rw [q₁] at hb₁
  obtain ⟨⟨hinj₁, hone₁⟩, U₀, U₁, hU₀, hU₁, ⟨iu⟩⟩ :=
    S.exists_iso_cap_middlePoint hF harr hu₁ hz₀ hb₀ hw₁
  obtain ⟨⟨hinj₂, hone₂⟩, V₀, V₁, hV₀, hV₁, ⟨iv⟩⟩ :=
    S.exists_iso_cap_secondPoint h hu₁ hz₁ hb₁ hw₂
  have := (Extension.full_faithful_modelMap (hM' := hN) (hM := hM) hF harr e₁ a₁).2
  have := (Extension.full_faithful_modelMap (hM' := hN) (hM := hM) hF harr e₂ a₂).2
  obtain ⟨hi, hne⟩ := Boundary.injective_pairMove t t'
    (fun h' ↦ S.cap.eq_of_tensor_map_eq _ t t' hU₀ hU₁ iu hV₀ hV₁ iv h') w₁ w₂ hinj₁
    fun γ e ↦ by rw [hinj₂ (e.trans hone₂.symm), hone₁]
  refine ⟨hi, fun γ hγ e ↦ hγ (hinj₁ ?_), fun x hx hx' γ ↦ (hne x hx hx' γ).symm⟩
  exact (Iso.symm_eq_iff.1 (Iso.ext e : (w₁ γ).symm = (Iso.refl _).symm)).trans hone₁.symm

end FusionFieldTheory
