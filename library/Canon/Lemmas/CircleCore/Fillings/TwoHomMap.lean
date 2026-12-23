import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.CircleCore.Fillings.TwoHom

/-!
# States under strict functors

A strict symmetric monoidal functor acts on fillings, and the comparison of the states on a closed
curve with the 2-morphisms from the identity of the unit to the curve is natural in it.

## Main definition

* `AdditionalLemmas.CircleCore.fillingsMap`

## Main result

* `AdditionalLemmas.CircleCore.toTwoHom_comp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

section Strict

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)} {W W' : NUpleSimplicialSpace.{u} n}

/-- Maps of cells with constant ends to arrows are natural. -/
theorem toHomSpace_comp (q : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap q x = x')
    (hy : objMap q y = y') {a : W ⟶ X.curry _⦋1⦌} (h₀) (h₁) {a' : W' ⟶ Y.curry _⦋1⦌} (h₀') (h₁')
    (ψ : W ⟶ W') (h : a ≫ (curryMap q).app _ = ψ ≫ a') :
    toHomSpace (x := x) (y := y) a h₀ h₁ ≫ homSpaceMapOfEq q hx hy =
      ψ ≫ toHomSpace (x := x') (y := y') a' h₀' h₁' := by
  subst hx hy
  exact lift_comp_hoPullbackFunctor_map _ _ _ _ _ _ _ _ h (toPoint_unique _ _)

/-- Maps of arrows around a commuting square of maps agree. -/
theorem homSpaceMap_square {A B C D : NUpleSimplicialSpace.{u} (n + 1)} {l : A ⟶ B} {g : B ⟶ C}
    {p : A ⟶ D} {l' : D ⟶ C} (h : l ≫ g = p ≫ l') {x y : A.Obj} {x' y' : D.Obj}
    (hx : objMap p x = x') (hy : objMap p y = y') (hx' : objMap g (objMap l x) = objMap l' x')
    (hy' : objMap g (objMap l y) = objMap l' y') :
    homSpaceMap l x y ≫ homSpaceMapOfEq g hx' hy' =
      homSpaceMapOfEq p hx hy ≫ homSpaceMap l' x' y' := by
  have key {v v' : A ⟶ C} (hv : v = v') {a b : C.Obj} (ha : objMap v x = a) (hb : objMap v y = b)
      (ha' : objMap v' x = a) (hb' : objMap v' y = b) :
      homSpaceMapOfEq v ha hb = homSpaceMapOfEq v' ha' hb' := by
    subst hv
    rfl
  exact (homSpaceMapOfEq_comp l g rfl rfl hx' hy' hx' hy').symm.trans
    ((key h _ _ (congrArg (objMap l') hx) (congrArg (objMap l') hy)).trans
      (homSpaceMapOfEq_comp p l' hx hy rfl rfl _ _))

end Strict

section Unit

variable {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hR' : ∀ K L, Subsingleton (((R'.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)
  (e' : (R'.obj (0 : ℕ)).Obj) (q : R ⟶ R')

include hR' in
/-- Strict functors keep the unit. -/
theorem objMap_gammaBase : objMap (q.app m) (gammaBase R e m) = gammaBase R' e' m :=
  (objMap_app_gammaBase q e m).trans (congrArg (fun e => gammaBase R' e m)
    (Subsingleton.elim (h := hR' _ _) _ _))

/-- Arrows with the unit at both ends become endomorphisms of the unit naturally. -/
theorem loopCellsToHom_comp :
    loopCellsToHom (m := m) hR e ≫ homSpaceMapOfEq (q.app m) (objMap_gammaBase hR' e e' q)
        (objMap_gammaBase hR' e e' q) = loopCellsMap q ≫ loopCellsToHom hR' e' := by
  unfold loopCellsToHom
  exact toHomSpace_comp _ _ _ _ _ _ _ _ rfl

include hR' in
/-- Strict functors keep the identity of the unit. -/
theorem objMap_loopCellsMap_unitLoop :
    objMap (loopCellsMap q) (unitLoop (m := m) e) = unitLoop e' := by
  let K := (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1))
  have h := congrArg (fun t => (t.app (op K)).app (op ⦋0⦌)
    (((R.obj (0 : ℕ)).map (toZero K).op).app _ e)) (q.naturality (SegalGamma.unitHom m))
  have := hR' (op K) (op ⦋0⦌)
  exact Subtype.ext (h.trans (congrArg (((R'.map (SegalGamma.unitHom m)).app (op K)).app (op ⦋0⦌))
    (Subsingleton.elim _ _)))

/-- Strict functors send cells of the unit to cells of the unit. -/
theorem unitCells_le_gridsHom (j) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    unitCells R j k ≤ (unitCells R' j k).preimage (((gridsHom q).app j).app k) := by
  rintro l _ ⟨x, rfl⟩
  exact ⟨_, congrArg (fun t => (t.app k).app l x)
    ((gridsHom q).naturality (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2)).symm⟩

/-- Strict functors send fillings to fillings. -/
theorem isFilling_map {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} {k l}
    {T : (((grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).obj k).obj l} (hT : IsFilling s T) :
    IsFilling (objMap ((gridsHom q).app _) s) ((((gridsHom q).app _).app k).app l T) := by
  have key {j} (φ : (m, op ⦋1⦌, op ⦋a + 1⦌) ⟶ j) {A : (((grids R).obj j).obj k).Subcomplex}
      {B : (((grids R').obj j).obj k).Subcomplex}
      (hAB : A ≤ B.preimage (((gridsHom q).app j).app k))
      (hT : (((grids R).map φ).app k).app l T ∈ A.obj l) :
      (((grids R').map φ).app k).app l ((((gridsHom q).app _).app k).app l T) ∈ B.obj l := by
    have h := congrArg (fun t => (t.app k).app l T) ((gridsHom q).naturality φ)
    exact (show _ = _ from h) ▸ hAB l hT
  exact ⟨key _ (constCells_le_preimage _ _ k) hT.1, key _ (unitCells_le_gridsHom q _ k) hT.2.1,
    fun i => key _ (unitCells_le_gridsHom q _ k) (hT.2.2 i)⟩

/-- A strict functor on fillings. -/
def fillingsMap {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {s' : ((grids R').obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : objMap ((gridsHom q).app _) s = s') :
    Fillings s ⟶ Fillings s' where
  app k := SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ ((gridsHom q).app _).app k) (by
    rintro l _ ⟨T, rfl⟩
    exact hs ▸ isFilling_map q T.2)
  naturality k k' φ := by
    ext l T
    exact Subtype.ext (congrArg (fun t => t.app l T.1) (((gridsHom q).app _).naturality φ))

/-- Strict functors that compose to the identity do so on fillings. -/
theorem fillingsMap_comp_eq_id {q' : R' ⟶ R} (h : q ≫ q' = 𝟙 R) {a : ℕ}
    {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} {s' : ((grids R').obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (hs : objMap ((gridsHom q).app _) s = s') (hs' : objMap ((gridsHom q').app _) s' = s) :
    fillingsMap q hs ≫ fillingsMap q' hs' = 𝟙 _ := by
  have key {q : R ⟶ R} (h : q = 𝟙 R) (j) : (gridsHom q).app j = 𝟙 _ := by
    subst h
    rfl
  ext k l T
  refine Subtype.ext ?_
  exact congrArg (fun t => (t.app k).app l T.1) (key h (m, op ⦋1⦌, op ⦋a + 1⦌))

end Unit

section Three

variable {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m : SegalGamma}
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hR' : ∀ K L, Subsingleton (((R'.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)
  (e' : (R'.obj (0 : ℕ)).Obj) (q : R ⟶ R')

/-- Strict functors send closed curves, as endomorphisms of the unit, to their values. -/
theorem objMap_loopCellsToHom {c : (loopCells (n := 1) R m).Obj}
    {c' : (loopCells (n := 1) R' m).Obj} (hc : objMap (loopCellsMap q) c = c') :
    objMap (homSpaceMapOfEq (q.app m) (objMap_gammaBase hR' e e' q) (objMap_gammaBase hR' e e' q))
      (objMap (loopCellsToHom (n := 1) hR e) c) = objMap (loopCellsToHom (n := 1) hR' e') c' :=
  hc ▸ congrArg (fun t => objMap t c) (loopCellsToHom_comp (n := 1) hR hR' e e' q)

/-- **States become 2-morphisms naturally** in strict functors. -/
theorem toTwoHom_comp {c : (loopCells (n := 1) R m).Obj} {c' : (loopCells (n := 1) R' m).Obj}
    (hc : objMap (loopCellsMap q) c = c')
    (hs : objMap ((gridsHom (n := 1) q).app _) (curve c.1) = curve c'.1) :
    Fillings.toTwoHom (n := 1) hR e c ≫
        HigherFusion.twoHomMap (q.app m) (objMap_gammaBase hR' e e' q) (objMap_gammaBase hR' e e' q)
          (objMap_loopCellsToHom hR hR' e e' q (objMap_loopCellsMap_unitLoop (n := 1) hR' e e' q))
          (objMap_loopCellsToHom hR hR' e e' q hc) =
      fillingsMap (n := 1) q hs ≫ Fillings.toTwoHom (n := 1) hR' e' c' := by
  have h₁ := homSpaceMap_square (loopCellsToHom_comp (m := m) (n := 1) hR hR' e e' q)
    (objMap_loopCellsMap_unitLoop (n := 1) hR' e e' q) hc
    (objMap_loopCellsToHom hR hR' e e' q (objMap_loopCellsMap_unitLoop (n := 1) hR' e e' q))
    (objMap_loopCellsToHom hR hR' e e' q hc)
  have h₂ := toHomSpace_comp (loopCellsMap q) (objMap_loopCellsMap_unitLoop (n := 1) hR' e e' q) hc
    (Fillings.toLoops_source (n := 1) hR e) (Fillings.toLoops_target c)
    (Fillings.toLoops_source (n := 1) hR' e') (Fillings.toLoops_target c')
    (fillingsMap (n := 1) q hs) rfl
  unfold Fillings.toTwoHom HigherFusion.twoHomMap
  rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc]

end Three

end AdditionalLemmas.CircleCore

end
