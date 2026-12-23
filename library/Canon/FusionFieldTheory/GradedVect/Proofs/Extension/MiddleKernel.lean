/-
Trivial loops of the middle where the boundary at the middle restricts to a constant.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MiddleLift
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleConjugates
import Canon.FusionFieldTheory.Proofs.Boundary.RepinnedLoops

/-!
# Constant boundaries at the middle have trivial loops

Where, along a map of the circle into the parameters, the boundary of the collapsed family at the
middle of the cut circle restricts to the image of a constant, the loop of every lift with
constant pins of the values at the middle corner is trivial.

## Main results

* `FusionFieldTheory.Extension.pathArrow_eq_id_of_repinned`: trivial loops with other pins.
* `FusionFieldTheory.Extension.pathArrow_middle_eq_id_of_iso_restrict`: **the trivial loop.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed
open MonoidalCategory (tensorRight)
open HigherCat hiding cellIndex pinned pinnedMap
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices circleVertex capColour)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex pointIndex)
open FusionFieldTheory.CircleValue (joinCurves collapsedCurves familyAt headRestrict tailRestrict
  pointFrom unitVertices cylinderStart cylinderStop cylinderProj)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Repins

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {S : SSet.{0}}

include hrows hcols in
/-- A loop of one lift with constant pins is trivial as soon as that of another one is. -/
theorem pathArrow_eq_id_of_repinned {Φ Ψ : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌}
    {y y' : Fin 2 → levelPoint (pinned Y) 0}
    (h : Φ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
      Ψ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    (hy : ∀ v : Fin 2, Φ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (hy' : ∀ v : Fin 2, Ψ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v))
    {s : S _⦋0⦌} {l : Δ[1] ⟶ S} (hl : ∀ i, intervalVertex i ≫ l = SSet.const s)
    (hid : (pathArrow (l ≫ Φ)).map (constMap (pinned Y _⦋1⦌)) = HoArrow.id (Φ.app (op ⦋0⦌) s)) :
    (pathArrow (l ≫ Ψ)).map (constMap (pinned Y _⦋1⦌)) = HoArrow.id (Ψ.app (op ⦋0⦌) s) := by
  have harrow : ∀ T : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌, ∃ (a b : MarkedBicat
      (isMarked_pinned hrows hcols)) (f : a ⟶ b), f.edge = T.app (op ⦋0⦌) s :=
    fun T ↦ ⟨⟨_⟩, ⟨_⟩, ⟨T.app (op ⦋0⦌) s, rfl, rfl⟩, rfl⟩
  obtain ⟨a, b, f, hf⟩ := harrow Φ
  obtain ⟨a', b', f', hf'⟩ := harrow Ψ
  obtain ⟨D₀, D₁, κ, hD₀, -, hconj⟩ := Boundary.exists_conj_of_repinned (hrows := hrows)
    (hcols := hcols) rfl h.symm hy hy' s hf hf'
  have hend : ∀ (T : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌) (i : Fin 2),
      pathEnd (l ≫ T) i = T.app (op ⦋0⦌) s := fun T i ↦
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T) (hl i)).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  obtain ⟨φ', hφ'⟩ : ∃ φ' : f' ⟶ f', HoPoint.arrow (p := f'.point) (q := f'.point) φ' =
      (pathArrow (l ≫ Ψ)).map (constMap (pinned Y _⦋1⦌)) :=
    HoPoint.exists_arrow_eq (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1) _
      ((constMap_app_zero_apply _ _).trans ((hend Ψ 0).trans hf'.symm))
      ((constMap_app_zero_apply _ _).trans ((hend Ψ 1).trans hf'.symm))
  have hφ : HoPoint.arrow (p := f.point) (q := f.point) (𝟙 f) =
      (pathArrow (l ≫ Φ)).map (constMap (pinned Y _⦋1⦌)) :=
    (HoPoint.arrow_id _).trans ((congrArg HoArrow.id hf).trans hid.symm)
  have e := hconj l hl (𝟙 f) φ' hφ hφ'
  rw [Bicategory.id_whiskerRight, Category.id_comp] at e
  have e' : D₀ ◁ φ' = 𝟙 (D₀ ≫ f') :=
    ((Iso.cancel_iso_hom_left κ _ _).1 ((Category.comp_id _).trans e)).symm
  obtain rfl : φ' = 𝟙 f' :=
    Boundary.whiskerLeft_injective hD₀ (e'.trans (Bicategory.whiskerLeft_id _ _).symm)
  exact hφ'.symm.trans ((HoPoint.arrow_id _).trans (congrArg HoArrow.id hf'))

end Repins

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete D)
  {S : SSet.{0}} {hMS : IsSymmetricMonoidalComplete (Functor.curry.obj (model D ⋙ ihom S))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model D ⋙ ihom circle))}
  {p : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  (W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model D)
  {WS : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model D ⋙ ihom S)}
  {HS : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    onLevels shiftLevels ⋙ (model D ⋙ ihom S)}
  (hHS₀ : cylinderStart joinCurves ≫ HS = familyHom W (𝟙 S))
  (hHS₁ : cylinderStop joinCurves ≫ HS = Functor.whiskerLeft joinIndex CircleValue.collapse ≫ WS)
  (hHSh : HS ≫ headRestrict (model D ⋙ ihom S) =
    pointFrom _ ≫ unitVertices D p ≫ constPower (onLevels colLevels ⋙ model D) S)
  (hHSt : HS ≫ tailRestrict (model D ⋙ ihom S) =
    cylinderProj joinCurves ≫ familyHom W (𝟙 S) ≫ tailRestrict (model D ⋙ ihom S))
  (hh : W ≫ headRestrict (model D) = pointFrom _ ≫ unitVertices D p)
  {φt : joinCurves ⟶ model D}
  (htl : W ≫ tailRestrict (model D) = Canon.mapSpace.proj joinCurves S ≫ φt)

include hHS₀ hHS₁ hHSh hHSt hh htl in
/-- **The trivial loop.** If along a map of the circle into the parameters the boundary at the
middle of the cut circle restricts to the image of a constant, the loop of every lift with
constant pins of the values at the middle corner is trivial. -/
theorem pathArrow_middle_eq_id_of_iso_restrict (s : directionSimplices _⦋0⦌)
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {f₁ : a ⟶ b}
    {q₀ : levelPoint (pinned (diagramCells (model D))) 0}
    {P₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model D) S)) oneLabel).obj a ⟶
      (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model D) S)) oneLabel).obj a}
    {Q₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model D) S)) oneLabel).obj a ⟶
      (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model D) S)) oneLabel).obj b}
    {V : P₁ ≫ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model D) S)) oneLabel).map f₁ ⟶ Q₁}
    (hV : IsRowValue WS (targetPin (constPower (model D) S) (m := 1) q₀)
      (cutsAt (SimplexCategory.δ (2 : Fin 3)) (TwoDim.topCurve CircleValue.collapse s)) V)
    {Ξ : S ⟶ (pinned (labelCells (model D) 1) _⦋1⦌) _⦋0⦌}
    {q : Fin 2 → levelPoint (pinned (labelCells (model D) 1)) 0}
    (hΞ : Ξ ≫ ((pinnedι (labelCells (model D) 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (CircleValue.pointAt
        ((CircleValue.curves.map (CircleValue.corner 1)).app (op ⦋0⦌)
          (((forgetColour Slices.Directions).app _).app (op ⦋0⦌) (circleVertex capColour)))))
    (hΞv : ∀ v : Fin 2, Ξ ≫ vertexApp (pinned (labelCells (model D) 1)) (op ⦋1⦌) (op ⦋0⦌) v =
      SSet.const (q v))
    {s₀ : S _⦋0⦌} {r : circle ⟶ S} (hr : ∀ i, intervalVertex i ≫ circleProj ≫ r = SSet.const s₀)
    {n : a ⟶ b}
    (i : Nonempty ((targetMap hMS hM (Functor.curry.map
        (Functor.whiskerLeft (model D) (pre r))) oneLabel).map Q₁ ≅
      (targetMap hMS hM (Functor.curry.map (Functor.whiskerLeft (model D) (pre r))) oneLabel).map
        ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
          (Functor.curry.map (constPower (model D) S)) oneLabel).map n))) :
    (pathArrow ((circleProj ≫ r) ≫ Ξ)).map (constMap (pinned (labelCells (model D) 1) _⦋1⦌)) =
      HoArrow.id (Ξ.app (op ⦋0⦌) s₀) := by
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have : SSet.KanComplex ((labelCells (model D) 1 _⦋0⦌) _⦋0⦌) :=
    (isSegalSpace_cells_row hZ oneLabel (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have hb := hV.isBoundary.2
  have e : endOf ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
      (Functor.curry.map (constPower (model D) S)) oneLabel).map f₁).edge =
      targetPin (constPower (model D) S) (m := 1) (endOf f₁.edge) :=
    (congrArg endOf (edge_targetHom (F := Functor.curry.map (constPower (model D) S)) rfl rfl
      f₁)).trans (levelMap_mapPoint _ _ _)
  rw [e] at hb
  obtain ⟨T, T', y, hT, hTv, hT', hy, hTT'⟩ := exists_middleLift W hh htl hHS₀ hHS₁ hHSh hHSt s₀ s
    (q := ![q₀, endOf f₁.edge]) (E := Q₁.edge) hb
  have hbase : r.app (op ⦋0⦌) circleBase = s₀ := by
    have := congrArg SSet.yonedaEquiv (hr 0)
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at this
    rwa [show SSet.yonedaEquiv (intervalVertex (0 : Fin 2) ≫ circleProj) = circleBase from
      (congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).trans
        (congrArg SSet.const (circleProj_app_vertex 0)))).trans (SSet.yonedaEquiv_const _)] at this
  have hcT : (pathArrow ((circleProj ≫ r) ≫ T)).map
      (constMap (pinned (labelCells (model D) 1) _⦋1⦌)) = HoArrow.id (T.app (op ⦋0⦌) s₀) := by
    have key := pathArrow_map_eq_id_of_iso (hMK := hM) hF hZ hTv (E := Q₁.edge) hT
      (fun v ↦ (hb.column v).trans ((degenerateColumn_zero _).trans (by fin_cases v <;> rfl))) r
      (edge_targetHom (F := Functor.curry.map (Functor.whiskerLeft (model D) (pre r))) rfl rfl Q₁)
      (E₀ := n.edge) (by
        refine (edge_targetHom (F := Functor.curry.map (Functor.whiskerLeft (model D) (pre r)))
          rfl rfl _).trans ((congrArg (mapPoint _) (edge_targetHom
            (F := Functor.curry.map (constPower (model D) S)) rfl rfl n)).trans ?_)
        refine (mapPoint_comp _ _ _).symm.trans (congrArg (fun t ↦ mapPoint t n.edge) ?_)
        exact (Bridge.pinnedMap_comp _ _).trans (congrArg pinnedMap (congrArg
          (fun t ↦ diagramCellsMap t) (constPower_whiskerLeft_pre (model D) r)))) i
    rwa [hbase] at key
  have hseg := (isMarked_label hZ oneLabel).isPinned.segal 1
  have hidc : ∀ U : S ⟶ (pinned (labelCells (model D) 1) _⦋1⦌) _⦋0⦌,
      (pathArrow ((SSet.const s₀ : Δ[1] ⟶ S) ≫ U)).map
        (constMap (pinned (labelCells (model D) 1) _⦋1⦌)) = HoArrow.id (U.app (op ⦋0⦌) s₀) :=
    fun U ↦ by
      rw [SSet.const_comp, ← Boundary.map_constMap_pathArrow_const hseg ⟨_⟩, HoPoint.arrow_id]
  have hcT' := eq_of_pathArrow_eq hseg hTT' hr (l' := SSet.const s₀)
    (fun _ ↦ SSet.comp_const _ _) (hcT.trans (hidc T).symm)
  exact pathArrow_eq_id_of_repinned (hrows := isSegalSpace_cells_row hZ oneLabel)
    (hcols := isSegalSpace_cells_column hZ oneLabel) (hT'.trans hΞ.symm) hy hΞv hr
    (hcT'.trans (hidc T'))

end FusionFieldTheory.Extension
