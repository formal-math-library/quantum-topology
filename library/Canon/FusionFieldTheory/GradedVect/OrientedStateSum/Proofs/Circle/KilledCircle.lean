/-
Coloured circles of a loop that moves a point non-trivially.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedLabel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.TransportedCircle

/-!
# Circles killed by the selected label

Let cells on coloured curves with rows which forget the colours be joined, on curves with
parameters in the colours, to the cells of the lifts over rows which stand still.  Where a loop of
parameters other than the neutral one has the colours of a loop, the value of the coloured cells on
the circle with these colours is read as a label to which nothing comes from the selected one.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_killedCircle`: **killed circles.**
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
/-- **Killed circles.**  Coloured cells joined on parameters to the cells of the lifts have, on a
circle coloured by a non-neutral loop, a value read as a label to which nothing comes from the
selected one. -/
theorem SelectedPointData.exists_killedCircle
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
    {γ : G} (hγ : γ ≠ 1) {Y : Type} [TopologicalSpace Y] {M : SSet.{0}}
    (kY : M ⟶ extComplex Y) (l : M ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
    {W : joinIndex ⋙ fieldBord (CobordismLow.Slices.colouredFrameType Y) ⟶
      onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (hh : W ≫ CircleValue.headRestrict _ = CircleValue.pointFrom _ ≫ unitVertices _ pp)
    (ht : W ≫ CircleValue.tailRestrict _ = Functor.whiskerRight Codiagonal.joinRight _ ≫
      Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ strictHom u)
    (hj : CircleValue.IsJoinedStill (X := curves ⋙ tensorRight M) pp
      (Canon.mapSpace.proj (forgetLast ⋙ curves) M ≫ strictHom u)
      (Functor.whiskerLeft joinIndex (CircleValue.colourCurves kY) ≫ W)
      (Functor.whiskerLeft CircleValue.joinCurves
        ((MonoidalCategory.tensoringRight SSet.{0}).map l) ≫ S.lifting.joinCells))
    (d : C(I, Y)) (hd : d 0 = d 1) {sL : M _⦋0⦌} {eL : M _⦋1⦌} (heL : ∀ j, M.δ j eL = sL)
    (hsk : kY.app (op ⦋0⦌) sL =
      (ContinuousMap.const (ExtSimplex 0) (d 0) : C(ExtSimplex 0, Y)))
    (hek : ∀ t : I,
      (show C(ExtSimplex 1, Y) from kY.app (op ⦋1⦌) eL) (ExtSimplex.edgePoint t) = d t)
    (hle : l.app (op ⦋1⦌) eL = SSet.yonedaEquiv (circleProj ≫ S.lifting.loop γ)) :
    let φY := Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ strictHom u
    let head (n : ℕ) := pinPoint (headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Index.mk n (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (headCell n 0 0)) 0)
    let κ := circleChain (𝟙 _) (CobordismLow.Slices.loopColour d hd)
    ∃ (Fa Fb : e ⟶ a) (w : Fa ≅ Fb) (o : LabelBicat
        (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel) (r : a ⟶ o) (r' : o ⟶ a)
      (r₀ : a ⟶ a) (j : r₀ ≅ r ≫ r') (θ : r ≫ r' ⟶ 𝟙 a) (y : Q ⟶ regular (vect k))
      (i : (partLabels hN hC ι).map (r ≫ r') ≅ S.e₀.hom ≫ S.cap.reading.one Q ≫ S.e₀.inv),
      IsInvertible Fa ∧
      mapPoint (pinnedι _) r₀.edge =
        (curveCells φY 1 1 0).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) κ) ∧
      startOf r₀.edge = startOf r.edge ∧ endOf r₀.edge = endOf r'.edge ∧
      IsRowValue (F := fieldBord (CobordismLow.Slices.colouredFrameType Y)) W (head 1)
        (cutsAt (δ (1 : Fin 3)) κ) (Fa ◁ (j.hom ≫ θ) ≫ (ρ_ Fa).hom ≫ w.hom) ∧
      (∀ z : Tr.functor.obj S.selection.label ⟶ y, z = 0) ∧
      (partLabels hN hC ι).map₂ θ ≫ ((partLabels hN hC ι).mapId a).hom ≫ S.e₀.unit.hom ≫
          S.e₀.hom ◁ (λ_ S.e₀.inv).inv =
        i.hom ≫
          S.e₀.hom ◁ ((S.cap.reading.two y ≫ (S.cap.reading.unit (vect k)).hom) ▷ S.e₀.inv) := by
  intro φY head κ
  let K := lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)
  obtain ⟨Fa, xP, e₁, e₂, a₁, a₂, o, t, t', Fm, v, r, r', Vf, Vg, θ, y, i, hFa, hxP, hFm, hv₁, hr,
    hr', hrs, hrt, hr's, hVf, hVg, hy, hθ, hread⟩ :=
    S.exists_label_of_loop hF harr hsecond cQ Tr hTr hue hγ
  have hsL : l.app (op ⦋0⦌) sL = S.lifting.base := by
    rw [← heL 0]
    refine (SSet.δ_naturality_apply l 0 eL).trans ((congrArg _ hle).trans ?_)
    have h' : intervalVertex 1 ≫ circleProj ≫ S.lifting.loop γ = SSet.const S.lifting.base := by
      rw [← Category.assoc, show intervalVertex 1 ≫ circleProj = SSet.const circleBase from
        (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex 1)),
        SSet.const_comp, S.lifting.loop_base]
    obtain ⟨x₀, hε⟩ := SSet.yonedaEquiv.symm.surjective (circleProj ≫ S.lifting.loop γ)
    rw [← hε, intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h'
    rw [← hε, Equiv.apply_symm_apply]
    refine SSet.yonedaEquiv.symm.injective ?_
    simp only [SSet.yonedaEquiv_symm_zero] at h' ⊢
    exact h'
  have hlab : ∀ g : @Quiver.Hom SegalGamma _ ((2 : ℕ) : SegalGamma) ((1 : ℕ) : SegalGamma),
      labelPin g (head 2) = head 1 := fun g ↦
    (mapPoint_pinnedMap_pinPoint _ _).trans (congrArg _
      (map_headValue (unitVertices (D ⋙ truncation 2 1) pp) g))
  obtain ⟨Fa', Fb', wa, wc, r₀, j, hr₀, hr₀s, hr₀t, hval⟩ :=
    CircleValue.exists_rowValue_transportedCircle (φ := strictHom u) (W := S.lifting.joinCells)
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) hh ht kY l hj
      (mapPoint_pinnedι_pinPoint _) (mapPoint_pinnedι_pinPoint _) (hlab fstLabel) (hlab sndLabel)
      (hlab gammaFold) d hd heL hsk hek (xP := xP) (by rw [hsL]; exact hxP) t t' (Fm := Fm)
      (by rw [hsL]; exact hFm) (f := r) (g := r') (by rw [hsL]; exact hr)
      (by rw [hsL]; exact hr') hrt hr's (Vf := Vf) (Vg := Vg) (by rw [hsL]; exact hVf)
      (by rw [hsL]; exact hVg) (w₁ := v) (by rw [hle]; exact hv₁) hθ
  exact ⟨Fa', Fb', wa.symm ≪≫ wc, o, r, r', r₀, j, θ, y, i,
    hFa.of_iso wa, hr₀, hr₀s, hr₀t, hval, hy, hread⟩

end FusionFieldTheory
