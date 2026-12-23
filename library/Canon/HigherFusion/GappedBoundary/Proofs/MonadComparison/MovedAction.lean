/-
The action of a right module moved along an arrow.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionTransport
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingCells
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictPoints

/-!
# The moved action

When cells move the values of one right module at a witness and a step to those of another along
an arrow, the action of the second, read in the homotopy bicategory, is that of the first whiskered
by the arrow, conjugated by the comparison at a witness of the moved module.

## Main results

* `HigherFusion.exists_moved_action`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open HigherFusion.SplitColimits (readIso₃ tripleAt witnessAt_congr)
open Canon (MultiSimplex)
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Values

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) {a b : ℕ}

/-- The vertices of a value are degenerate on the objects. -/
theorem cellEnd_cubeValue {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o)
    (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) (v : Fin (a + 1)) :
    cellEnd X v (K := op (arrowIndex b)) (cubeValue μ w) =
      objVertex X (o v) (op (arrowIndex b)) :=
  (SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv
    ((SSet.const_comp _ _).symm.trans
      ((N.comp_curry_eq (N.const_unnestedMap_vertices μ w hw) v).trans (Category.id_comp _))))

/-- The value at a cell over two objects has constant paths. -/
theorem valueAt_arrowsSpan {x y : X.Obj} (w : S.obj (op (biIndex 1 b))) (hw : IsOver μ ![x, y] w)
    (h : ∀ j, cellEnd X j (K := op (arrowIndex b)) (cubeValue μ w) =
      objVertex X (![x, y] j) (op (arrowIndex b))) :
    (arrowsSpan x y).valueAt μ w hw = arrowAt (cubeValue μ w) h :=
  congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)) rfl)

/-- A row is the first vertex of the value at it. -/
theorem IsRow.eq_map_valueAt {o : Fin (a + 1) → X.Obj} {N : ObjectsSpan X o}
    {u : S.obj (op (biIndex a 0))} {A : N.space.Obj} (hA : IsRow μ N u A) :
    A = (N.space.map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌) (N.valueAt μ u hA.1) := by
  rw [← hA.objZero_eq hA.1]
  exact (map_fromZero_objZero A).symm

/-- A witness that is a row has constant paths. -/
theorem IsRow.eq_witnessAt {x y z : X.Obj} {u : S.obj (op (biIndex 2 0))}
    {p : (X.compSpace x y z).Obj} (hp : IsRow μ (compsSpan x y z) u p)
    (h : ∀ j, cellEnd X j (((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
      (cubeValue μ u)) = objVertex X (![x, y, z] j) (op (zeroIndex 2))) :
    p = witnessAt (((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
      (cubeValue μ u)) h := by
  have hv := cellEnd_cubeValue μ (compsSpan x y z) u hp.1
  have e : (compsSpan x y z).valueAt μ u hp.1 = witnessAt (cubeValue μ u) hv :=
    congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)) rfl)
  exact (hp.eq_map_valueAt μ).trans ((congrArg _ e).trans (map_witnessAt _ _ _))

variable {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o)

/-- The ends of the value at a step are its rows. -/
theorem rowEnd_valueAt (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) (r : Fin 2)
    {A : N.space.Obj} (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w) A) :
    rowEnd N.space r (N.valueAt μ w hw) = A := by
  refine Eq.trans ?_ (hA.eq_map_valueAt μ).symm
  rw [← N.map_valueAt w hw (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (N.space.map_comp _ _)
    (op ⦋0⦌)) _)
  rw [← op_comp]
  exact congrArg (fun t => (N.space.map t).app (op ⦋0⦌) _)
    (Quiver.Hom.unop_inj (funext fun i => by
      fin_cases i
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
      · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))

/-- The value at a step is the class of the arrow over it. -/
theorem valueArrow_eq_homMk_levelArrow (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w)
    {A T : N.space.Obj}
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T) :
    valueArrow μ N w hw hA hT = hoCat.homMk (levelArrow (Y := N.space) (N.valueAt μ w hw)
      (rowEnd_valueAt μ N w hw 0 hA) (rowEnd_valueAt μ N w hw 1 hT)) :=
  congrArg hoCat.homMk ((pairsChart_self μ N _ w hw hA hT).trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)) rfl)))

end Values

/-- A square and an associator between four comparisons conjugate an action to its whiskering. -/
theorem inv_comp_eq_of_square {B : Type*} [Bicategory B] {a b c : B} {t : a ⟶ a} {l v : a ⟶ b}
    {k : b ⟶ c} {m v' : a ⟶ c} {θ : v ⟶ l} {θ' : v' ⟶ m} {i : m ≅ l ≫ k} {i₀ : v' ≅ v ≫ k}
    {ip : v ≅ t ≫ l} {iq : v' ≅ t ≫ m} (h : θ' ≫ i.hom = i₀.hom ≫ θ ▷ k)
    (h' : i₀.hom ≫ ip.hom ▷ k ≫ (α_ t l k).hom = iq.hom ≫ t ◁ i.hom) :
    iq.inv ≫ θ' = t ◁ i.hom ≫ (α_ t l k).inv ≫ (ip.inv ≫ θ) ▷ k ≫ i.inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% h', Iso.hom_inv_id_assoc,
    Bicategory.comp_whiskerRight, Category.assoc, Bicategory.hom_inv_whiskerRight_assoc,
    ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- A cell of witnesses with a degenerate second side, whose ends are faces of a triple, exhibits
the arrow over its long side as that over its first whiskered, conjugated by the
comparison at the last end. -/
theorem exists_conj_whisker_of_triple {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    (V : ((X.compSpace x y z).obj (oneIndex (n + 1))) _⦋0⦌)
    {va : ((X.homSpace x y).obj (oneIndex (n + 1))) _⦋0⦌} {π : (X.homSpace y z).Obj}
    {vd : ((X.homSpace x z).obj (oneIndex (n + 1))) _⦋0⦌}
    (ea : ((X.compFirst x y z).app _).app (op ⦋0⦌) V = va)
    (eb : ((X.compSecond x y z).app _).app (op ⦋0⦌) V = constRow π)
    (ed : ((X.compComposite x y z).app _).app (op ⦋0⦌) V = vd)
    {p : (X.compSpace x x y).Obj} {q : (X.compSpace x x z).Obj} (T : (X.tripleSpace x x y z).Obj)
    (kp : objMap (X.tripleFace₃ x x y z) T = p) (kq : objMap (X.tripleFace₂ x x y z) T = q)
    (k₁ : objMap (X.tripleFace₁ x x y z) T = rowEnd (X.compSpace x y z) 0 V)
    (k₀ : objMap (X.tripleFace₀ x x y z) T = rowEnd (X.compSpace x y z) 1 V)
    {t : (X.homSpace x x).Obj} {l tl : (X.homSpace x y).Obj} {M A : (X.homSpace x z).Obj}
    (pa : objMap (X.compFirst x x y) p = t) (pb : objMap (X.compSecond x x y) p = l)
    (pd : objMap (X.compComposite x x y) p = tl) (qa : objMap (X.compFirst x x z) q = t)
    (qb : objMap (X.compSecond x x z) q = M) (qd : objMap (X.compComposite x x z) q = A)
    (ha : rowEnd (X.homSpace x y) 0 va = tl) (ha' : rowEnd (X.homSpace x y) 1 va = l)
    (hd : rowEnd (X.homSpace x z) 0 vd = A) (hd' : rowEnd (X.homSpace x z) 1 vd = M)
    {θ : hoCat.mk tl ⟶ hoCat.mk l} (hθ : θ = hoCat.homMk (levelArrow va ha ha'))
    {θ' : hoCat.mk A ⟶ hoCat.mk M} (hθ' : θ' = hoCat.homMk (levelArrow vd hd hd')) :
    ∃ (τ : (X.compSpace x y z).Obj) (τa : objMap (X.compFirst x y z) τ = l)
      (τb : objMap (X.compSecond x y z) τ = π) (τd : objMap (X.compComposite x y z) τ = M),
      (readIso hX (𝟙 X) q qa qb qd).inv ≫ (readHom hX (𝟙 X) x z).map θ' =
        (readHom hX (𝟙 X) x x).obj (hoCat.mk t) ◁ (readIso hX (𝟙 X) τ τa τb τd).hom ≫
          (α_ _ _ _).inv ≫
          ((readIso hX (𝟙 X) p pa pb pd).inv ≫ (readHom hX (𝟙 X) x y).map θ) ▷
            (readHom hX (𝟙 X) y z).obj (hoCat.mk π) ≫ (readIso hX (𝟙 X) τ τa τb τd).inv := by
  subst hθ hθ'
  have ka₀ := (objMap_rowEnd (X.compFirst x y z) 0 V).trans ((congrArg (rowEnd _ 0) ea).trans ha)
  have ka₁ := (objMap_rowEnd (X.compFirst x y z) 1 V).trans ((congrArg (rowEnd _ 1) ea).trans ha')
  have kb₀ := (objMap_rowEnd (X.compSecond x y z) 0 V).trans
    ((congrArg (rowEnd _ 0) eb).trans (rowEnd_constRow π 0))
  have kb₁ := (objMap_rowEnd (X.compSecond x y z) 1 V).trans
    ((congrArg (rowEnd _ 1) eb).trans (rowEnd_constRow π 1))
  have kd₀ := (objMap_rowEnd (X.compComposite x y z) 0 V).trans
    ((congrArg (rowEnd _ 0) ed).trans hd)
  have kd₁ := (objMap_rowEnd (X.compComposite x y z) 1 V).trans
    ((congrArg (rowEnd _ 1) ed).trans hd')
  have ua := (homSpaceMapOfEq_levelArrow (X.compFirst x y z) V rfl rfl ka₀ ka₁).trans
    (levelArrow_congr ea _ _ ha ha')
  have ub := (homSpaceMapOfEq_levelArrow (X.compSecond x y z) V rfl rfl kb₀ kb₁).trans
    (levelArrow_degenerate _ eb _ _)
  have ud := (homSpaceMapOfEq_levelArrow (X.compComposite x y z) V rfl rfl kd₀ kd₁).trans
    (levelArrow_congr ed _ _ hd hd')
  exact ⟨_, ka₁, kb₁, kd₁, inv_comp_eq_of_square
    (readHom_map_whiskerRight hX (𝟙 X) ka₀ kb₀ kd₀ ka₁ kb₁ kd₁ _ ua ub ud)
    (readIso_assoc hX (𝟙 X) T kp kq k₁ k₀ pa pb pd qa qb qd ka₀ kb₀ kd₀ ka₁ kb₁ kd₁)⟩

/-- The same for 3-fold spaces. -/
theorem exists_conj_whisker_of_triple₃ {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    (V : ((X.compSpace x y z).obj (oneIndex 1)) _⦋0⦌)
    {va : ((X.homSpace x y).obj (oneIndex 1)) _⦋0⦌} {π : (X.homSpace y z).Obj}
    {vd : ((X.homSpace x z).obj (oneIndex 1)) _⦋0⦌}
    (ea : ((X.compFirst x y z).app _).app (op ⦋0⦌) V = va)
    (eb : ((X.compSecond x y z).app _).app (op ⦋0⦌) V = constRow π)
    (ed : ((X.compComposite x y z).app _).app (op ⦋0⦌) V = vd)
    {p : (X.compSpace x x y).Obj} {q : (X.compSpace x x z).Obj} (T : (X.tripleSpace x x y z).Obj)
    (kp : objMap (X.tripleFace₃ x x y z) T = p) (kq : objMap (X.tripleFace₂ x x y z) T = q)
    (k₁ : objMap (X.tripleFace₁ x x y z) T = rowEnd (X.compSpace x y z) 0 V)
    (k₀ : objMap (X.tripleFace₀ x x y z) T = rowEnd (X.compSpace x y z) 1 V)
    {t : (X.homSpace x x).Obj} {l tl : (X.homSpace x y).Obj} {M A : (X.homSpace x z).Obj}
    (pa : objMap (X.compFirst x x y) p = t) (pb : objMap (X.compSecond x x y) p = l)
    (pd : objMap (X.compComposite x x y) p = tl) (qa : objMap (X.compFirst x x z) q = t)
    (qb : objMap (X.compSecond x x z) q = M) (qd : objMap (X.compComposite x x z) q = A)
    (ha : rowEnd (X.homSpace x y) 0 va = tl) (ha' : rowEnd (X.homSpace x y) 1 va = l)
    (hd : rowEnd (X.homSpace x z) 0 vd = A) (hd' : rowEnd (X.homSpace x z) 1 vd = M)
    {θ : hoCat.mk tl ⟶ hoCat.mk l} (hθ : θ = hoCat.homMk (levelArrow va ha ha'))
    {θ' : hoCat.mk A ⟶ hoCat.mk M} (hθ' : θ' = hoCat.homMk (levelArrow vd hd hd')) :
    ∃ (τ : (X.compSpace x y z).Obj) (τa : objMap (X.compFirst x y z) τ = l)
      (τb : objMap (X.compSecond x y z) τ = π) (τd : objMap (X.compComposite x y z) τ = M),
      (readIso₃ hX q qa qb qd).inv ≫ (readHom hX (𝟙 X) x z).map θ' =
        (readHom hX (𝟙 X) x x).obj (hoCat.mk t) ◁ (readIso₃ hX τ τa τb τd).hom ≫
          (α_ _ _ _).inv ≫
          ((readIso₃ hX p pa pb pd).inv ≫ (readHom hX (𝟙 X) x y).map θ) ▷
            (readHom hX (𝟙 X) y z).obj (hoCat.mk π) ≫ (readIso₃ hX τ τa τb τd).inv := by
  with_reducible
    exact exists_conj_whisker_of_triple hX V ea eb ed T kp kq k₁ k₀ pa pb pd qa qb qd ha ha' hd
      hd' hθ hθ'

variable {X : NUpleSimplicialSpace.{0} 3}
  {μ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- **The action of a moved module is the action whiskered by the arrow.** -/
theorem exists_moved_action (hX : IsCompleteNFoldSegal X) {u z s : X.Obj}
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (C : MovingCells μ ν W w z s)
    {p : (X.compSpace u u z).Obj} {q : (X.compSpace u u s).Obj}
    (hp : IsRow μ (compsSpan u u z) W p) (hq : IsRow ν (compsSpan u u s) W q)
    {t : (X.homSpace u u).Obj} {l tl : (X.homSpace u z).Obj} {M A : (X.homSpace u s).Obj}
    (pa : objMap (X.compFirst u u z) p = t) (pb : objMap (X.compSecond u u z) p = l)
    (pd : objMap (X.compComposite u u z) p = tl) (qa : objMap (X.compFirst u u s) q = t)
    (qb : objMap (X.compSecond u u s) q = M) (qd : objMap (X.compComposite u u s) q = A)
    (hw : IsOver μ ![u, z] w) (hw' : IsOver ν ![u, s] w)
    (rA : IsRow μ (arrowsSpan u z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) tl)
    (rT : IsRow μ (arrowsSpan u z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) l)
    (rA' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (rT' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) M)
    {θ : hoCat.mk tl ⟶ hoCat.mk l} (hθ : θ = valueArrow μ (arrowsSpan u z) w hw rA rT)
    {θ' : hoCat.mk A ⟶ hoCat.mk M} (hθ' : θ' = valueArrow ν (arrowsSpan u s) w hw' rA' rT')
    {π : (X.homSpace z s).Obj} (hπ : π = arrowAt C.arrow C.cellEnd_arrow) :
    ∃ (τ : (X.compSpace u z s).Obj) (τa : objMap (X.compFirst u z s) τ = l)
      (τb : objMap (X.compSecond u z s) τ = π) (τd : objMap (X.compComposite u z s) τ = M),
      readAct hX qa qb qd θ' =
        _ ◁ (readIso₃ hX τ τa τb τd).hom ≫ (Bicategory.associator _ _ _).inv ≫
          readAct hX pa pb pd θ ▷ _ ≫ (readIso₃ hX τ τa τb τd).inv := by
  -- the cells over their objects
  let red : ∀ {k : ℕ}, ((X.curry _⦋k⦌).obj (op (arrowIndex 0))) _⦋0⦌ → (X.curry _⦋k⦌).Obj :=
    fun {k} v => ((X.curry _⦋k⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌) v
  let T₀ := red C.triple
  have face : ∀ i : Fin 4, ((X.curry.δ i).app (op (zeroIndex 2))).app (op ⦋0⦌) T₀ =
      red (((X.curry.δ i).app (op (arrowIndex 0))).app (op ⦋0⦌) C.triple) := fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((X.curry.δ i).naturality (fromZero (arrowIndex 0)).op) (op ⦋0⦌)) C.triple
  have vertex : ∀ {k : ℕ} (j : Fin (k + 1)) (o : X.Obj)
      (v : ((X.curry _⦋k⦌).obj (op (arrowIndex 0))) _⦋0⦌),
      cellEnd X j v = objVertex X o (op (arrowIndex 0)) →
      cellEnd X j (red v) = objVertex X o (op (zeroIndex 2)) := fun j o v hv =>
    (cellEnd_natural X j _ v).trans ((congrArg _ hv).trans (map_objVertex X o _))
  have hμW : ∀ j, cellEnd X j (red (cubeValue μ W)) = objVertex X (![u, u, z] j) _ := fun j =>
    vertex j _ _ (cellEnd_cubeValue μ (compsSpan u u z) W hp.1 j)
  have hνW : ∀ j, cellEnd X j (red (cubeValue ν W)) = objVertex X (![u, u, s] j) _ := fun j =>
    vertex j _ _ (cellEnd_cubeValue ν (compsSpan u u s) W hq.1 j)
  have e₃ : ((X.curry.δ (3 : Fin 4)).app _).app (op ⦋0⦌) T₀ = red (cubeValue μ W) :=
    (face 3).trans (congrArg red C.triple₃)
  have e₂ : ((X.curry.δ (2 : Fin 4)).app _).app (op ⦋0⦌) T₀ = red (cubeValue ν W) :=
    (face 2).trans (congrArg red C.triple₂)
  have hT₀ : ∀ j, cellEnd X j T₀ = objVertex X (![u, u, z, s] j) (op (zeroIndex 2)) := fun j => by
    fin_cases j
    · exact (cellEnd_map X (SimplexCategory.δ (3 : Fin 4)) 0 T₀).symm.trans
        ((congrArg (cellEnd X 0) e₃).trans (hμW 0))
    · exact (cellEnd_map X (SimplexCategory.δ (3 : Fin 4)) 1 T₀).symm.trans
        ((congrArg (cellEnd X 1) e₃).trans (hμW 1))
    · exact (cellEnd_map X (SimplexCategory.δ (3 : Fin 4)) 2 T₀).symm.trans
        ((congrArg (cellEnd X 2) e₃).trans (hμW 2))
    · exact (cellEnd_map X (SimplexCategory.δ (2 : Fin 4)) 2 T₀).symm.trans
        ((congrArg (cellEnd X 2) e₂).trans (hνW 2))
  have hμw := cellEnd_cubeValue μ (arrowsSpan u z) w hw
  have hνw := cellEnd_cubeValue ν (arrowsSpan u s) w hw'
  have hsq : ∀ j, cellEnd X j C.square = objVertex X (![u, z, s] j) (oneIndex 1) := fun j => by
    fin_cases j
    · exact (cellEnd_map X (SimplexCategory.δ (2 : Fin 3)) 0 C.square).symm.trans
        ((congrArg (cellEnd X 0) C.square₂).trans (hμw 0))
    · exact (cellEnd_map X (SimplexCategory.δ (2 : Fin 3)) 1 C.square).symm.trans
        ((congrArg (cellEnd X 1) C.square₂).trans (hμw 1))
    · exact (cellEnd_map X (SimplexCategory.δ (1 : Fin 3)) 1 C.square).symm.trans
        ((congrArg (cellEnd X 1) C.square₁).trans (hνw 1))
  -- the witnesses of the rows of the step and the arrow between them
  let V := witnessAt C.square hsq
  let e : ∀ r : Fin 2, (X.compSpace u z s).Obj := fun r => rowEnd (X.compSpace u z s) r V
  have ea : ((X.compFirst u z s).app _).app (op ⦋0⦌) V = (arrowsSpan u z).valueAt μ w hw :=
    (compFirst_witnessAt C.square hsq).trans ((arrowAt_congr C.square₂ _ hμw).trans
      (valueAt_arrowsSpan μ w hw hμw).symm)
  have ed : ((X.compComposite u z s).app _).app (op ⦋0⦌) V = (arrowsSpan u s).valueAt ν w hw' :=
    (compComposite_witnessAt C.square hsq).trans ((arrowAt_congr C.square₁ _ hνw).trans
      (valueAt_arrowsSpan ν w hw' hνw).symm)
  have eb : ((X.compSecond u z s).app _).app (op ⦋0⦌) V = constRow π := by
    subst hπ
    exact (compSecond_witnessAt C.square hsq).trans ((arrowAt_congr C.square₀ _
      (fun j => (cellEnd_natural X j (toZero (oneIndex 1).unop).op C.arrow).trans
        ((congrArg _ (C.cellEnd_arrow j)).trans (map_objVertex X _ _)))).trans
          (map_arrowAt _ _ _).symm)
  -- the triple and its faces
  have kp := (SplitColimits.tripleFace₃_tripleAt T₀ hT₀).trans
    ((witnessAt_congr e₃ _ hμW).trans (hp.eq_witnessAt μ hμW).symm)
  have kq := (SplitColimits.tripleFace₂_tripleAt T₀ hT₀).trans
    ((witnessAt_congr e₂ _ hνW).trans (hq.eq_witnessAt ν hνW).symm)
  have k₁ : objMap (X.tripleFace₁ u u z s) (tripleAt T₀ hT₀) = e 0 :=
    (SplitColimits.tripleFace₁_tripleAt T₀ hT₀).trans ((witnessAt_congr
      ((face 1).trans (C.row 0).symm) _ _).trans (map_witnessAt (rowIndexMap 1 0) _ _).symm)
  have k₀ : objMap (X.tripleFace₀ u u z s) (tripleAt T₀ hT₀) = e 1 :=
    (SplitColimits.tripleFace₀_tripleAt T₀ hT₀).trans ((witnessAt_congr
      ((face 0).trans (C.row 1).symm) _ _).trans (map_witnessAt (rowIndexMap 1 1) _ _).symm)
  exact exists_conj_whisker_of_triple₃ hX V ea eb ed (tripleAt T₀ hT₀) kp kq k₁ k₀
    pa pb pd qa qb qd _ _ _ _
    (hθ.trans (valueArrow_eq_homMk_levelArrow μ (arrowsSpan u z) w hw rA rT))
    (hθ'.trans (valueArrow_eq_homMk_levelArrow ν (arrowsSpan u s) w hw' rA' rT'))

end HigherFusion

end
