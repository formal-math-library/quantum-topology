/-
The labels of constant circles of a selected point with one middle point moved along a loop.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.DistinctMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReferenceCircle
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReferenceHalves
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.HeadPins

/-!
# Circles of a selected point moved along a loop

At the member of a selected point the two middle points of the constant circle are, with colours
forgotten, a point and a reversed point, whose boundaries are those of the cap and at which the
loops of the family act faithfully.  So moving one of the points along a loop other than the
neutral one changes the cup: the halves pasted with this move are read as a label to which nothing
comes from the selected one.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_label_of_loop`: **a point moved along a loop.**
-/

open CategoryTheory Simplicial Opposite CobordismLow HigherBord Canon.Bordism
open MonoidalCategory (tensorRight)
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (Index model)
open CobordismLow.Slices (forgetLast middlePoint)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.Codiagonal (lifts proj pointIndex joinIndex onLevels shiftLevels lineIndex)
open FusionFieldTheory.Extension
open FusionFieldTheory.TwoDim
open SimplexCategory (δ const)
open scoped unitInterval Bicategory

noncomputable section

namespace FusionFieldTheory

open CircleValue (curves plainCurves circleChain middlePath unitVertices headCell)
open CobordismLow.Slices (UnitCircle)
open TensorCat.FinBimodCat (Composite regular)
open TensorCat.FinTensorCat (vect)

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

set_option maxHeartbeats 4000000 in
-- The clauses are long types.
/-- **A point moved along a loop.**  At the member the constant
circle has halves at pins over two labels which, pasted with the tensor of the inverse cell of a
loop other than the neutral one at the first point and the identity, are read as a label to which
nothing comes from the selected one, provided the cap's second boundary is read at every downward
segment. -/
theorem SelectedPointData.exists_label_of_loop
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
    (hsecond : ∀ (n : DimensionOne.Lists.Name)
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
    {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite c T.evaluation Q)
    (Tr : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [Tr.functor.Additive]
    (hTr : ∀ Y, S.cap.reading.two Y ▷ S.cap.reading.one T.evaluation ≫ S.halves.adj'.counit =
      (S.cap.reading.comp cQ).hom ≫ S.cap.reading.two (Tr.functor.obj Y) ≫
        (S.cap.reading.unit (vect k)).hom)
    {e : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (hue : markOf (pinnedMark _) (pinPoint (headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (headCell 1 0 0)) 0)) = e.mark)
    {γ : G} (hγ : γ ≠ 1) :
    let K := lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)
    let φK := Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ strictHom u
    let head (n : ℕ) := pinPoint (headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk n (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (headCell n 0 0)) 0)
    let κ := circleChain (plainCurves S.lifting.base) (ContinuousMap.const UnitCircle PUnit.unit)
    let z := ((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
      (middlePath (plainCurves S.lifting.base) (ContinuousMap.const I PUnit.unit))
    ∃ (Fa : e ⟶ a) (xP : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 2)) 0)
      (e₁ e₂ a₁ a₂ o : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
      (t : TensorObj (Local.isSymmetricMonoidalComplete_curry_model hC) e₁ e₂ e)
      (t' : TensorObj (Local.isSymmetricMonoidalComplete_curry_model hC) a₁ a₂ o)
      (Fm : t.pair ⟶ t'.pair)
      (v : (labelHom _ fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
        (labelHom _ fstLabel t.fst_eq t'.fst_eq).obj Fm)
      (r : a ⟶ o) (r' : o ⟶ a)
      (Vf : Fa ≫ r ⟶ (labelHom _ gammaFold t.fold_eq t'.fold_eq).obj Fm)
      (Vg : (labelHom _ gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ r' ⟶ Fa)
      (θ : r ≫ r' ⟶ 𝟙 a) (y : Q ⟶ regular (vect k))
      (i : (partLabels hN hC ι).map (r ≫ r') ≅ S.e₀.hom ≫ S.cap.reading.one Q ≫ S.e₀.inv),
      IsInvertible Fa ∧
      imageAt (pinnedι _) xP = (curveCells φK 2 0 0).app (op ⦋0⦌) z ∧
      IsBoundary (F := curves ⋙ tensorRight K) S.lifting.joinCells (head 2) z xP Fm.edge ∧
      IsBoundaryIso (F := curves ⋙ tensorRight K) S.lifting.joinCells (head 1)
        ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
          (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)),
          SSet.yonedaEquiv (circleProj ≫ S.lifting.loop γ))
        (((pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋0⦌) _⦋0⦌).σ 0
          (labelPin fstLabel xP)) v ∧
      mapPoint (pinnedι _) r.edge =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) r'.edge =
        (curveCells φK 1 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf r.edge = endOf r'.edge ∧ endOf r.edge = labelPin gammaFold xP ∧
      startOf r'.edge = labelPin gammaFold xP ∧
      IsRowValue (F := curves ⋙ tensorRight K) S.lifting.joinCells (head 1)
        (cutsAt (δ (2 : Fin 3)) κ) Vf ∧
      IsRowValue (F := curves ⋙ tensorRight K) S.lifting.joinCells (head 1)
        (cutsAt (δ (0 : Fin 3)) κ) Vg ∧
      (∀ z : Tr.functor.obj S.selection.label ⟶ y, z = 0) ∧
      (α_ Fa r r').inv ≫ (Vf ≫ ((TensorObj.pairIso t t').app Fm).inv ≫
          (TensorObj.tensor t t').map (Prod.mkHom v.inv (𝟙 _)) ≫
            ((TensorObj.pairIso t t').app Fm).hom) ▷ r' ≫ Vg = Fa ◁ θ ≫ (ρ_ Fa).hom ∧
      (partLabels hN hC ι).map₂ θ ≫ ((partLabels hN hC ι).mapId a).hom ≫ S.e₀.unit.hom ≫
          S.e₀.hom ◁ (λ_ S.e₀.inv).inv =
        i.hom ≫
          S.e₀.hom ◁ ((S.cap.reading.two y ≫ (S.cap.reading.unit (vect k)).hom) ▷ S.e₀.inv) := by
  intro K φK head κ z
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let W : joinIndex ⋙ (curves ⋙ tensorRight K) ⟶
      onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1) := S.lifting.joinCells
  have hv : ∀ g : @Quiver.Hom SegalGamma _ ((2 : ℕ) : SegalGamma) ((1 : ℕ) : SegalGamma),
      labelPin g (head 2) = head 1 := fun g ↦
    (mapPoint_pinnedMap_pinPoint _ _).trans (congrArg _
      (map_headValue (unitVertices (D ⋙ truncation 2 1) pp) g))
  have hW : ∀ n, IsStrictBoundary φK W n _ := CircleValue.isStrictBoundary_parameters
    S.lifting.joinCells_head S.lifting.joinCells_tail
  let s := S.lifting.base
  obtain ⟨f, R, f', j₁, j₂, m, cf, cg, Fa, F₁, w, hFa, hf, hg, hsf, hfg, hVf, hVg, hcf, hcg⟩ :=
    S.exists_referenceHalves (mapPoint_pinnedι_pinPoint _) hue
  obtain ⟨xP, e₁, e₂, a₁, a₂, o, t, t', Fm, hxP, hxo, hFm⟩ :=
    CircleValue.exists_middlePins (hM := hM) (hW 2) (mapPoint_pinnedι_pinPoint _) (hv gammaFold)
      hue z
  -- the two points and their loops
  have hl : ∀ δ' (i : Fin 2), intervalVertex i ≫ circleProj ≫ S.lifting.loop δ' = SSet.const s :=
    fun δ' i ↦ by
    rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
      (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)),
      SSet.const_comp, S.lifting.loop_base]
  have hσ : ∀ (Y : SSet.{0}) (x : Y _⦋0⦌) (i : Fin 2), Y.δ i (Y.σ 0 x) = x := fun Y x i ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) x
    · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) x
  have hloop : ∀ (c : (curves.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌) (δ' : G) (i : Fin 2),
      ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)).δ i
        ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0 c,
          SSet.yonedaEquiv (circleProj ≫ S.lifting.loop δ')) = (c, s) := fun c δ' i ↦
    CircleValue.δ_withParameters (hl δ') (((curves.obj _).σ 0 c,
      K.σ 0 s) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌) c i
        (Prod.ext (hσ _ c i) (hσ _ s i))
  have hcell : ∀ (g : @Quiver.Hom SegalGamma _ ((2 : ℕ) : SegalGamma) ((1 : ℕ) : SegalGamma))
      (c : (curves.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌)
      {x y : LabelBicat hM oneLabel} {F : x ⟶ y}, labelCut g z = (c, s) →
      IsBoundary W (head 1) (c, s) (labelPin g xP) F.edge → ∀ δ' : G, ∃ w : F ≅ F,
        IsBoundaryIso W (head 1)
          ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0 c,
            SSet.yonedaEquiv (circleProj ≫ S.lifting.loop δ'))
          (((pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin g xP))
          w := by
    intro g c x y F hc hb δ'
    refine exists_isBoundaryIso (hW 1) (mapPoint_pinnedι_pinPoint _) ?_ ?_ ?_
    · refine (SSet.σ_naturality_apply _ 0 _).trans
        ((congrArg _ ((imageAt_labelPin_eq g hxP).trans (congrArg _ hc))).trans ?_)
      rw [curveCells_whiskerLeft]
      exact (SSet.σ_naturality_apply (curveCells (strictHom u) 1 0 0) 0 c).symm
    · rw [hloop, hσ]
      exact hb
    · rw [hloop, hσ]
      exact hb
  have q₀ := CircleValue.labelCut_middlePath_plainCurves s 0
  have q₁ := CircleValue.labelCut_middlePath_plainCurves s 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at q₀ q₁
  have hb₁ := hFm.map_labelHom fstLabel (hv fstLabel) t.fst_eq t'.fst_eq
  rw [q₀] at hb₁
  have hb₂ := hFm.map_labelHom sndLabel (hv sndLabel) t.snd_eq t'.snd_eq
  rw [q₁] at hb₂
  choose w₁ hw₁ using hcell fstLabel _ q₀ hb₁
  choose w₂ hw₂ using hcell sndLabel _ q₁ hb₂
  -- faithfulness
  have hff := Extension.full_faithful_modelMap (hM' := hN) (hM := hM) hF harr
  have : ∀ x y, ((partLabels hN hC ι).mapFunctor x y).Faithful := fun x y ↦ (hff x y).2
  obtain ⟨hinj, hne₁, hne⟩ := S.injective_middleMoves hF harr hsecond
    (mapPoint_pinnedι_pinPoint _) (hv fstLabel) (hv sndLabel) hxP t t' hFm w₁ w₂ hw₁ hw₂
  have hvγ : (w₁ γ).inv ≠ 𝟙 _ := hne₁ γ hγ
  obtain ⟨r, r', Vf, Vg, θ, y, i, hr, hr', hrs, hrt, hr's, hr't, hVf', hVg', hy, hθ, hread⟩ :=
    CircleValue.exists_label_of_movedPoint S.halves S.selection cQ Tr hTr (partLabels hN hC ι)
      (hW 1) (hW 2) (mapPoint_pinnedι_pinPoint _) (mapPoint_pinnedι_pinPoint _) (hv fstLabel)
      (hv sndLabel) (hv gammaFold) S.lifting.exists_joinCells_point.choose_spec hue S.e₀ S.e₁ j₁
      j₂ m cf cg hcf hcg hFa w hf hg hfg hVf hVg hxP hxo t t' hFm
      (fun δ' ↦ circleProj ≫ S.lifting.loop δ') hl w₁ w₂ hw₁ hw₂ hinj (w₁ γ).inv
      (hne _ inferInstance hvγ)
  exact ⟨Fa, xP, e₁, e₂, a₁, a₂, o, t, t', Fm, w₁ γ, r, r', Vf, Vg, θ, y, i, hFa, hxP, hFm,
    hw₁ γ, hr, hr', hrs.trans (hsf.trans hr't.symm), hrt, hr's, hVf', hVg', hy, hθ, hread⟩

end FusionFieldTheory
