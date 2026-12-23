import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Deletion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Faces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Paths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.RideNat
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Shapes
import Mathlib.Order.Fin.Basic

/-!
# Classes of the cells of curves

Deleting visits which go to the base point does not change the class of the cell of a curve, and
the cell of the straight curve has the class of the cell itself, restricted and pushed.

## Main results

* `Canon.Planar.π₀_mk_curveCell_of_deletes`
* `Canon.Planar.π₀_mk_curveVertex_straight`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {p p' : SegalGamma} {A : SimplexCategory}

/-- The inclusions of the lines of a curve with visits deleted. -/
def Curve.Deletes.lineNat {D C : Curve p p' A} (P : Curve.Deletes D C) {K K₀ : SimplexCategory}
    (a : K ⟶ A) : (D.lineFunctor a : Over K ⥤ Over K₀) ⟶ C.lineFunctor a where
  app g := Over.homMk (P.incl (g.hom ≫ a))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  naturality g g' f := Over.OverMorphism.ext
    (P.incl_naturality f.left (by rw [← Category.assoc, Over.w f])).symm

namespace Curve

variable {l l' : SimplexCategory}

theorem straight_card (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) : (straight φ).card ξ = l.len + 1 :=
  (Fintype.card_congr
    { toFun := fun x ↦ x.vtx
      invFun := fun i ↦ (⟨(0 : Fin 1), i, Subsingleton.elim (α := Fin 1) _ _⟩ :
        (straight φ).Point ξ)
      left_inv := fun _ ↦ Point.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin _)

theorem straight_enum (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) (i : Fin ((straight φ).card ξ)) :
    (((straight φ).enum ξ i).vtx : ℕ) = i := by
  let e : Fin ((straight φ).card ξ) ≃o Fin (l.len + 1) :=
    ((straight φ).enum ξ).trans
      { toFun := fun x ↦ x.vtx
        invFun := fun i ↦ ⟨(0 : Fin 1), i, Subsingleton.elim (α := Fin 1) _ _⟩
        left_inv := fun _ ↦ Point.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by
          rw [Point.le_iff]
          show x.vtx ≤ y.vtx ↔ _
          have e : x.idx = y.idx := Subsingleton.elim (α := Fin 1) _ _
          simp [straight, e] }
  exact Fin.coe_orderIso_apply e i

theorem straight_afterValue (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) (J : ℕ) (c : Fin p.card) :
    (straight φ).afterValue ξ J c =
      if h : 1 ≤ J ∧ J ≤ l.len then (φ.toFun c).map fun d ↦ (d, ⟨J - 1, by omega⟩) else none := by
  unfold afterValue
  by_cases h : 1 ≤ J ∧ J ≤ (straight φ).card ξ
  · have hv := straight_enum φ ξ ⟨J - 1, by omega⟩
    simp only [dif_pos h]
    show (cellBelow l ((((straight φ).enum ξ ⟨J - 1, by omega⟩).vtx : ℕ) + 1)).bind _ = _
    rw [hv, Nat.sub_add_cancel h.1, cellBelow]
    by_cases h' : 1 ≤ J ∧ J ≤ l.len
    · rw [dif_pos h', dif_pos h']; rfl
    · rw [dif_neg h', dif_neg h']; rfl
  · rw [straight_card] at h
    rw [dif_neg (by rw [straight_card]; exact h), dif_neg (by omega)]

/-- The inclusion of a simplex into its straight line. -/
def straightIncl (φ : p ⟶ p') (ξ : l ⟶ ⦋0⦌) : l ⟶ (straight φ).lineObj ξ :=
  SimplexCategory.Hom.mk
    { toFun := fun u ↦ ⟨(u : ℕ) + 1, by
        show (u : ℕ) + 1 < (straight φ).card ξ + 1 + 1
        rw [straight_card]
        omega⟩
      monotone' := fun _ _ h ↦ Fin.le_def.2 (Nat.succ_le_succ (Fin.le_def.1 h)) }

theorem straightIncl_naturality (φ : p ⟶ p') {ξ' : l' ⟶ ⦋0⦌} {ξ : l ⟶ ⦋0⦌} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ') :
    straightIncl φ ξ' ≫ (straight φ).lineMap f hf = f ≫ straightIncl φ ξ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦ Fin.ext ?_))
  show (straight φ).linePos f hf ((u : ℕ) + 1) = (f.toOrderHom u : ℕ) + 1
  have hu : 1 ≤ (u : ℕ) + 1 ∧ (u : ℕ) + 1 ≤ (straight φ).card ξ' := by
    rw [straight_card]; omega
  unfold linePos
  rw [dif_pos hu]
  refine congrArg (· + 1) ?_
  have h₁ := straight_enum φ ξ (((straight φ).enum ξ).symm (Point.map f hf
    ((straight φ).enum ξ' ⟨(u : ℕ) + 1 - 1, by omega⟩)))
  rw [OrderIso.apply_symm_apply] at h₁
  rw [← h₁]
  show (f.toOrderHom _ : ℕ) = _
  refine congrArg (fun w ↦ (f.toOrderHom w : ℕ)) (Fin.ext ?_)
  exact (straight_enum φ ξ' _).trans (Nat.add_sub_cancel _ _)

/-- The inclusions into the straight lines. -/
def straightNat (φ : p ⟶ p') {K K₀ : SimplexCategory} (a : K ⟶ ⦋0⦌) (r : K ⟶ K₀)
    (hr : ∀ u, r.toOrderHom u = 0) :
    Over.map r ⟶ ((straight φ).lineFunctor a : Over K ⥤ Over K₀) where
  app g := Over.homMk (straightIncl φ (g.hom ≫ a))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦
      (hr ((g.hom).toOrderHom u)).symm)))
  naturality g g' f := Over.OverMorphism.ext
    (straightIncl_naturality φ f.left (by rw [← Category.assoc, Over.w f])).symm

end Curve

variable {m : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {v v' : MultiSimplex (m + 1)}

/-- Deleting visits which go to the base point keeps the class of the cell. -/
theorem π₀_mk_curveCell_of_deletes {D C : Curve p p' A} (hD : D.IsValid) (hC : C.IsValid)
    (P : Curve.Deletes D C) (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
    (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌)
    (h : (curveFamily C hC r y a x).IsRelativeTensorComposite)
    (h' : (curveFamily D hD r y a x).IsRelativeTensorComposite) :
    SSet.π₀.mk (curveCell C hC r y a hgood x h) = SSet.π₀.mk (curveCell D hD r y a hgood x h') := by
  let rk := (MultiSimplex.firstIndices m).map r
  let ν : (D.lineFunctor a : Over ((MultiSimplex.firstIndices m).obj v' y) ⥤
      Over ((MultiSimplex.firstIndices m).obj v y)) ⟶ C.lineFunctor a := P.lineNat a
  let α : rideOver C rk y a ⟶ rideOver D rk y a := NatTrans.op (piOverMap (rideNat C rk y a ν))
  refine π₀_mk_eq_of_natTrans (rideFold C rk y a hC) (rideFold D rk y a hD) (r (Fin.last m)) x α
    (NatTrans.ext (funext fun g ↦ ?_)) (fun g c j hj i ↦ ?_) _ _ rfl rfl
  · exact rideNat_fold ν (fun z j c ↦ D.afterValue (z.hom ≫ a) j c) (rideFoldMap D rk y a)
      (fun z c j d t ↦ rideFoldMap_eq_some_iff D rk y a z c j (d, t))
      (fun z c j w ↦ P.exists_covers_incl_iff hC (z.hom ≫ a) c j w) g.unop
  · exact rideNat_single ν (fun z j c ↦ D.afterValue (z.hom ≫ a) j c) (rideFoldMap D rk y a)
      (fun z c j d t ↦ rideFoldMap_eq_some_iff D rk y a z c j (d, t))
      (fun z _ i _ hi ↦ P.incl_succ hC (z.hom ≫ a) i hi) g.unop c j hj i

section

variable {k k₀ : MultiSimplex m} (r : k ⟶ k₀) (φ : p ⟶ p')
  {F : ∀ i, Over (k i) ⥤ Over (k₀ i)} (hF : F = fun i ↦ Over.map (r i))

/-- The map of cells of `φ` on a family equal to that of `r`. -/
def pushFold (g : Over k) :
    (levelIndex p m).obj (op ((piOver F).obj g).left) ⟶ (levelIndex p' m).obj (op g.left) :=
  eqToHom (congrArg (fun F : ∀ i, Over (k i) ⥤ Over (k₀ i) ↦
    (levelIndex p m).obj (op ((piOver F).obj g).left)) hF) ≫ levelPush φ g.left

/-- The maps of cells of `φ`, natural. -/
def pushFoldNat : (piOver F).op ⋙ (Over.forget k₀).op ⋙ levelIndex p m ⟶
    (Over.forget k).op ⋙ levelIndex p' m where
  app g := pushFold r φ hF g.unop
  naturality g g' f := by
    subst hF
    show (levelIndex p m).map _ ≫ 𝟙 _ ≫ levelPush φ _ =
      (𝟙 _ ≫ levelPush φ _) ≫ (levelIndex p' m).map _
    simp only [Category.id_comp]
    refine (SegalGamma.smash.map_comp _ _).symm.trans
      ((congrArg SegalGamma.smash.map ?_).trans (SegalGamma.smash.map_comp _ _))
    refine Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
    exact ((SegalGamma.ofSimplices m).map_comp _ _).symm.trans
      ((congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
        ((SegalGamma.ofSimplices m).map_comp _ _))

include hF in
theorem pushFold_eq_some_iff (y : Fin m) (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver F).obj g).left) (d : Fin p'.card)
    (t : MultiSimplex.Cell g.left) :
    (pushFold r φ hF g).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      (if h : (j y : ℕ) < (g.left y).len then (φ.toFun c).map fun d ↦ (d, ⟨j y, h⟩) else none) =
        some (d, t y) ∧ ∀ i, i ≠ y → (t i : ℕ) = j i := by
  subst hF
  refine (levelPush_eq_some_iff φ g.left c d j t).trans ?_
  have hlt : (j y : ℕ) < (g.left y).len := (j y).isLt
  rw [dif_pos hlt, Option.map_eq_some_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨d, h, rfl⟩, fun _ _ ↦ rfl⟩
  · rintro ⟨⟨e, he, h⟩, hne⟩
    have h' := Prod.ext_iff.1 h
    refine ⟨he.trans (congrArg some h'.1), funext fun i ↦ Fin.ext ?_⟩
    rcases eq_or_ne i y with rfl | hi
    · exact (congrArg Fin.val h'.2).symm
    · exact hne i hi

end

/-- **The straight curve acts as the identity**: its cell has the class of the restricted and
pushed cell. -/
theorem π₀_mk_curveVertex_straight (φ : p ⟶ p') (r : v' ⟶ v) (y : Fin m)
    (a : v' y.castSucc ⟶ ⦋0⦌) (hr : ∀ u, (r y.castSucc).toOrderHom u = 0)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
    (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1) (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    SSet.π₀.mk (curveVertex (Curve.straight φ) (Curve.isValid_straight φ) r y a hgood hv x) =
      SSet.π₀.mk (((S.moritaGamma m).map (Prod.mkHom φ r.op : (p, op v) ⟶ (p', op v'))).app _ x) := by
  let rk := (MultiSimplex.firstIndices m).map r
  have hF : otherFamily rk y (Over.map (rk y)) = fun i ↦ Over.map (rk i) :=
    Function.update_eq_self y _
  let ν : Over.map (rk y) ⟶ ((Curve.straight φ).lineFunctor a :
      Over ((MultiSimplex.firstIndices m).obj v' y) ⥤ Over ((MultiSimplex.firstIndices m).obj v y)) :=
    Curve.straightNat φ a (rk y) hr
  let α := NatTrans.op (piOverMap (rideNat (Curve.straight φ) rk y a ν))
  let val := fun (z : Over ((MultiSimplex.firstIndices m).obj v' y)) (j : ℕ) (c : Fin p.card) ↦
    if h : j < z.left.len then (φ.toFun c).map fun d ↦ (d, (⟨j, h⟩ : Fin z.left.len)) else none
  refine π₀_mk_eq_of_natTrans (rideFold (Curve.straight φ) rk y a (Curve.isValid_straight φ))
    (pushFoldNat rk φ hF) (r (Fin.last m)) x α (NatTrans.ext (funext fun g ↦ ?_))
    (fun g c j hj i ↦ ?_) _ _ rfl ?_
  · refine rideNat_fold ν val (pushFold rk φ hF) (pushFold_eq_some_iff rk φ hF y)
      (fun z c J w ↦ ?_) g.unop
    rw [Curve.straight_afterValue]
    constructor
    · rintro ⟨i, ⟨h₁, h₂⟩, hi⟩
      have hi' : (i : ℕ) + 1 = J := by
        have e₁ : (((ν.app z).left).toOrderHom i.castSucc : ℕ) = (i : ℕ) + 1 := rfl
        have e₂ : (((ν.app z).left).toOrderHom i.succ : ℕ) = (i : ℕ) + 1 + 1 := rfl
        omega
      have hlt : (i : ℕ) < z.left.len := i.isLt
      simp only [val, dif_pos hlt] at hi
      rw [dif_pos ⟨by omega, by omega⟩, ← hi]
      exact congrArg (fun t ↦ (φ.toFun c).map fun d ↦ (d, t)) (Fin.ext (by simp only; omega))
    · intro h
      split_ifs at h with hJ
      refine ⟨⟨(J : ℕ) - 1, show _ < z.left.len by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · show (J : ℕ) - 1 + 1 ≤ J
        omega
      · show (J : ℕ) < (J : ℕ) - 1 + 1 + 1
        omega
      · simp only [val]
        rw [dif_pos (show (J : ℕ) - 1 < z.left.len by omega)]
        exact h
  · exact rideNat_single ν val (pushFold rk φ hF) (pushFold_eq_some_iff rk φ hF y)
      (fun z _ i _ _ ↦ rfl) g.unop c j hj i
  · refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
    have key : ∀ {F : ∀ i, Over ((MultiSimplex.firstIndices m).obj v' i) ⥤
        Over ((MultiSimplex.firstIndices m).obj v i)} (hF : F = fun i ↦ Over.map (rk i)),
        (pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
          (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
          (G := (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
          x.1 (piOver F).op (SSet.stdSimplex.map (r (Fin.last m)) ⊗ₘ 𝟙 _)
          (pushFoldNat rk φ hF)).app (σ, w, w₀) =
        (x.1.transport ((S.gridDiagram m).map φ) r (𝟙 _)).app (σ, w, w₀) := by
      rintro F rfl
      refine congrArg₂ (fun f z ↦ (S.diagram.map f).app d z) (Category.id_comp _) ?_
      refine eq_of_heq (NerveSection.app_heq x.1 (Prod.ext rfl (Prod.ext rfl ?_)))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.stdSimplex.map_id ⦋0⦌) d) w₀).symm
    exact (key hF).symm

end Canon.Planar
