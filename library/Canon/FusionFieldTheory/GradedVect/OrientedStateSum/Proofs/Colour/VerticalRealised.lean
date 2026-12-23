import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LevelsAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.HomLines

/-!
# Vertical edges of the levels from arrows of arrows out of the unit

Two squares between arrows from the unit to an object are 1-morphisms of the space of arrows
there. When these are adjoint, two edges of the strict line of the levels over the point of the
grid whose undercategory parts are the vertical lines of the two squares are adjoint in the total
spaces.

## Main results

* `CobordismLow.DimensionTwo.DualPart.nonempty_adjunction_valueArr_map`: adjunctions of edges
  with constant pins go along maps of bisimplicial spaces.
* `FusionFieldTheory.CosliceTwo.exists_adjunction_strictTotal_of_unitArrows`: **adjoint squares
  give adjoint vertical edges.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (isMarked_cells)
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace (Y'.obj a)} {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)}

/-- Adjunctions of edges with constant pins go along maps of bisimplicial spaces. -/
theorem nonempty_adjunction_valueArr_map (φ : Y ⟶ Y') {e e' : levelPoint Y 1}
    {f f' : levelPoint Y' 1} (hf : Bridge.mapPoint φ e = f) (hf' : Bridge.mapPoint φ e' = f')
    {x y : levelPoint Y 0} {x' y' : levelPoint Y' 0}
    {hx : startOf e = x} {hy : endOf e = y} {hy' : startOf e' = y} {hx' : endOf e' = x}
    {kx : startOf f = x'} {ky : endOf f = y'} {ky' : startOf f' = y'} {kx' : endOf f' = x'}
    (adj : Nonempty (Bicategory.Adjunction (valueArr hr hc e hx hy) (valueArr hr hc e' hy' hx'))) :
    Nonempty (Bicategory.Adjunction (valueArr hr' hc' f kx ky) (valueArr hr' hc' f' ky' kx')) := by
  obtain ⟨adj⟩ := adj
  refine FusionFieldTheory.CosliceTwo.nonempty_adjunction_of_edge_eq (hr := hr') (hc := hc') ?_ ?_
    ((mapPoint_pinnedMap_pinAt φ e).trans (congrArg pinAt hf))
    ((mapPoint_pinnedMap_pinAt φ e').trans (congrArg pinAt hf'))
    ⟨(pinnedMarkMap φ hr hc hr' hc').pseudofunctor.mapAdjunction adj⟩
  · exact (congrArg (Bridge.mapPoint φ) hx.symm).trans ((levelMap_mapPoint φ _ e).symm.trans
      ((congrArg (levelMap _) hf).trans kx))
  · exact (congrArg (Bridge.mapPoint φ) hy.symm).trans ((levelMap_mapPoint φ _ e).symm.trans
      ((congrArg (levelMap _) hf).trans ky))

end CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.CosliceTwo

open MarkedDecalage (lowerRows lowerMap)

variable {W : SimplicialObject (SimplicialObject SSet.{0})}

/-- A cell of height zero as one of the constant rows. -/
abbrev lowerPoint {n : ℕ} (e : levelPoint W n) : levelPoint (lowerRows W) n := e

/-- The constant rows agree with the space at height zero. -/
theorem mapPoint_lowerMap {n : ℕ} (e : levelPoint W n) :
    mapPoint (lowerMap W) (lowerPoint e) = e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (lowerMap_app_zero W (op ⦋n⦌)) (op ⦋0⦌)) e

/-- A cell of height zero with constant pins has them in the constant rows. -/
theorem pointPin_pinAt {n : ℕ} (e : levelPoint W n) :
    pointPin (pinAt e) = pinAt (lowerPoint e) := by
  have := isIso_pinnedMap_lowerMap W (op ⦋n⦌)
  have h : Function.Injective
      (fun x : levelPoint (pinned (lowerRows W)) n ↦ mapPoint (Bridge.pinnedMap (lowerMap W)) x) :=
    Function.LeftInverse.injective (g := fun y ↦ pointPin y) fun x ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.hom_inv_id (((Bridge.pinnedMap (lowerMap W)).app (op ⦋n⦌)).app (op ⦋0⦌)))
          (op ⦋0⦌)) x
  exact h ((mapPoint_pointPin _).trans ((congrArg pinAt (mapPoint_lowerMap e).symm).trans
    (mapPoint_pinnedMap_pinAt (lowerMap W) _).symm))

variable {W' V : SimplicialObject (SimplicialObject SSet.{0})} (ψ : lowerRows W ⟶ W') (φ : W' ⟶ V)

/-- The faces of the image of a cell of height zero are the images of its faces. -/
theorem levelMap_mapPoint_lowerRows {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (e : levelPoint W n) :
    levelMap θ (mapPoint φ (mapPoint ψ (lowerPoint e))) =
      mapPoint φ (mapPoint ψ (lowerPoint (levelMap θ e))) :=
  (levelMap_mapPoint φ θ _).trans (congrArg (mapPoint φ) (levelMap_mapPoint ψ θ _))

/-- The image of a cell of height zero with constant pins has constant pins. -/
theorem mapPoint_pointPin_pinAt {n : ℕ} (e : levelPoint W n) :
    mapPoint (Bridge.pinnedMap φ) (mapPoint (Bridge.pinnedMap ψ) (pointPin (pinAt e))) =
      pinAt (mapPoint φ (mapPoint ψ (lowerPoint e))) := by
  rw [pointPin_pinAt, mapPoint_pinnedMap_pinAt, mapPoint_pinnedMap_pinAt]

variable {hr : ∀ a, IsSegalSpace (W.obj a)}
  {hc : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)} {hr' : ∀ a, IsSegalSpace (W'.obj a)}
  {hc' : ∀ b, IsSegalSpace (W' ⋙ (evaluation _ _).obj b)} {hV : ∀ a, IsSegalSpace (V.obj a)}
  {hV' : ∀ b, IsSegalSpace (V ⋙ (evaluation _ _).obj b)}
  {Y : SimplicialObject (SimplicialObject SSet.{0})} {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- Edges of height zero over the images of adjoint edges are adjoint over them. -/
theorem nonempty_adjunction_pointArr_valueArr {Y' : SimplicialObject (SimplicialObject SSet.{0})}
    (η : Y ⟶ Y') (η' : Y' ⟶ V) {s₀ s : levelPoint Y 1}
    (h₀ : startOf s = endOf s₀) (h₁ : endOf s = startOf s₀)
    (adj : Nonempty (valueArr hY hY' s₀ rfl rfl ⊣ valueArr hY hY' s h₀ h₁))
    {e₀ e : levelPoint W 1} (k₀ : startOf e = endOf e₀) (k₁ : endOf e = startOf e₀)
    (he₀ : mapPoint φ (mapPoint ψ (lowerPoint e₀)) = mapPoint η' (mapPoint η s₀))
    (he : mapPoint φ (mapPoint ψ (lowerPoint e)) = mapPoint η' (mapPoint η s)) :
    let F := pinnedMarkMap φ hr' hc' hV hV'
    let v₀ := pointArr (hr := hr) (hc := hc) (hr' := hr') (hc' := hc') ψ (valueArr hr hc e₀ rfl rfl)
    let v := pointArr (hr := hr) (hc := hc) (hr' := hr') (hc' := hc') ψ (valueArr hr hc e k₀ k₁)
    Nonempty (F.pseudofunctor.map v₀ ⊣ F.pseudofunctor.map v) := by
  intro F v₀ v
  let im {n : ℕ} (d : levelPoint W n) :=
    mapPoint φ (mapPoint ψ (lowerPoint d))
  have hends : ∀ (d : levelPoint W 1) (θ : ⦋0⦌ ⟶ ⦋1⦌), levelMap θ (im d) = im (levelMap θ d) :=
    fun d θ ↦ levelMap_mapPoint_lowerRows ψ φ θ d
  obtain ⟨a⟩ := nonempty_adjunction_valueArr_map (hr' := hV) (hc' := hV') (η ≫ η') (f := im e₀)
    (f' := im e) he₀.symm he.symm (x' := im (startOf e₀)) (y' := im (endOf e₀))
    (kx := hends e₀ _) (ky := hends e₀ _) (ky' := (hends e _).trans (congrArg im k₀))
    (kx' := (hends e _).trans (congrArg im k₁)) adj
  exact nonempty_adjunction_of_edge_eq (hr := hV) (hc := hV') rfl rfl
    (mapPoint_pointPin_pinAt ψ φ e₀).symm (mapPoint_pointPin_pinAt ψ φ e).symm ⟨a⟩

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

/-- The undercategory part of a cell of the strict line at the point of the grid. -/
abbrev pointUnder (r : ℕ) {n : ℕ}
    (e : levelPoint (lineCells (levels Z) (r : SegalGamma) 1) n) :
    levelPoint (lineCells (underLevels Z) (r : SegalGamma) 0) n :=
  mapPoint (lineMap (toUnder Z) (r : SegalGamma) 0) (mapPoint (pointToTop (levels Z) r)
    (lowerPoint e))

include hZ hZ' in
/-- **Adjoint squares between arrows out of the unit give adjoint vertical edges.** -/
theorem exists_adjunction_strictTotal_of_unitArrows {r : ℕ}
    {hr : ∀ a, IsSegalSpace ((((familyObj (levels Z)).obj (r : SegalGamma)).cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (((familyObj (levels Z)).obj (r : SegalGamma)).cells 1 ⋙
      (evaluation _ _).obj b)}
    {u : (levelSpace Z 0).Obj} {y : (levelSpace Z r).Obj}
    (hX : IsCompleteNFoldSegal (unitArrows Z r u y))
    {S₀ S : levelPoint (NUpleSimplicialSpace.cells 1 (unitArrows Z r u y)) 1}
    (h₀ : startOf S = endOf S₀) (h₁ : endOf S = startOf S₀)
    (adj : Nonempty
      (valueArr (fun a ↦ hX.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b ↦ hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) S₀ rfl rfl ⊣
        valueArr _ _ S h₀ h₁))
    {e₀ e : levelPoint (lineCells (levels Z) (r : SegalGamma) 1) 1}
    (k₀ : startOf e = endOf e₀) (k₁ : endOf e = startOf e₀)
    (he₀ : pointUnder r e₀ = mapPoint (linesToUnder Z r) (mapPoint (homLines Z r u y) S₀))
    (he : pointUnder r e = mapPoint (linesToUnder Z r) (mapPoint (homLines Z r u y) S)) :
    let F := pinnedMarkMap (strictTotal (levels Z) r) (isSegalSpace_levelsLine_column hZ hZ' r)
      (isSegalSpace_levelsLine_row hZ hZ' r) hr hc
    let v₀ := valueArr (isSegalSpace_levelsLine_column hZ hZ' r)
      (isSegalSpace_levelsLine_row hZ hZ' r) e₀ rfl rfl
    let v := valueArr (isSegalSpace_levelsLine_column hZ hZ' r)
      (isSegalSpace_levelsLine_row hZ hZ' r) e k₀ k₁
    Nonempty (F.pseudofunctor.map v₀ ⊣ F.pseudofunctor.map v) := by
  intro F v₀ v
  have h := nonempty_adjunction_pointArr_valueArr
    (hr := isSegalSpace_levelsLine_column hZ hZ' r) (hc := isSegalSpace_levelsLine_row hZ hZ' r)
    (hr' := isSegalSpace_topLine_column hZ hZ' r) (hc' := isSegalSpace_topLine_row hZ hZ' r)
    (hV := isSegalSpace_underLine_column hZ hZ' r) (hV' := isSegalSpace_underLine_row hZ hZ' r)
    (pointToTop (levels Z) r) (lineMap (toUnder Z) (r : SegalGamma) 0) (homLines Z r u y)
    (linesToUnder Z r) h₀ h₁ adj (e₀ := e₀) (e := e) k₀ k₁
  unfold pointUnder at he₀ he
  exact exists_adjunction_strictTotal_of_toUnder hZ hZ' v₀ v
    (h (by with_reducible exact he₀) (by with_reducible exact he)).some

end FusionFieldTheory.CosliceTwo
