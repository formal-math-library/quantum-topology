import Canon.Lemmas.CobordismSingularities.CubeAdjunct

/-!
# The adjunct at an arrow out of the unit

The adjunct of a strict map out of a product with the cube takes an arrow of the diagram whose
start is at the unit to an arrow out of the unit of the looping, read among all its arrows.

## Main definitions

* `CobordismSingularities.CubeAdjunct.toUnitArrowCell e`: the cell of the arrows of the looping
  onto that of its arrows out of the unit.

## Main results

* `CobordismSingularities.CubeAdjunct.adjunct_app_arrow`: an arrow with start at the unit goes to
  the restriction of the map along the cell that it gives.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismSingularities.CubeAdjunct

variable {n k m : ℕ} (e : k + (m + 1) = n)

/-- The looped cell over the multi-index of the arrows is the cell of the `(k + 1)`-morphisms. -/
theorem cellOf_morphismIndex :
    cellOf e (morphismIndex (m + 1) 1) = morphismIndex n (k + 1) := by
  funext d
  show loopCell k _ d = _
  unfold loopCell
  split
  next h => exact (morphismIndex_of_lt (Nat.lt_succ_of_lt h)).symm
  next h =>
    show morphismIndex (m + 1) 1 _ = _
    simp only [morphismIndex, Fin.val_cast]
    split <;> split <;> first | rfl | omega

/-- The change of name of the cells keeps the vertices. -/
theorem cast_val (d : Fin n) (x) :
    (((eqToHom (cellOf_morphismIndex e) : cellOf e (morphismIndex (m + 1) 1) ⟶ _) d).toOrderHom
      x).val = x.val := by
  rw [Functor.eqToHom_proj]
  exact eqToHom_val _ _

/-- The part of the arrows out of the unit on the looped cell over their multi-index. -/
abbrev arrowMem {l : Fin n → SimplexCategory} (φ : l ⟶ cellOf e (morphismIndex (m + 1) 1)) : Prop :=
  (UnitPart.outOfUnit ⟨k, by omega⟩ (morphismIndex n (k + 1))).Mem
    (φ ≫ eqToHom (cellOf_morphismIndex e))

/-- What is looped goes to the unit in the arrows out of it. -/
theorem arrowMem_of_looped {l : Fin n → SimplexCategory}
    (φ : l ⟶ cellOf e (morphismIndex (m + 1) 1))
    (h : (UnitPart.looped k (cellOf e (morphismIndex (m + 1) 1))).Mem φ) : arrowMem e φ := by
  obtain ⟨d, hd, a, ha⟩ := h
  exact Or.inl ⟨d, hd, _,
    fun x => congrArg
      ((eqToHom (cellOf_morphismIndex e) : _ ⟶ morphismIndex n (k + 1)) d).toOrderHom (ha x)⟩

open scoped Classical in
/-- The cell of the arrows of the looping onto that of the arrows out of the unit. -/
def toUnitArrowCell :
    cellsAt.{u} e (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
      pointedCellDiagram.{u} (UnitPart.outOfUnit ⟨k, by omega⟩ (morphismIndex n (k + 1))) :=
  Functor.whiskerRight
    ({ app := fun X => ↾fun p => ⟨(p.1.1 ≫ eqToHom (cellOf_morphismIndex e),
          if arrowMem e p.1.1 then 0 else p.1.2), fun h => if_pos h⟩
       naturality := fun X Y f => by
        ext ⟨⟨φ, j⟩, hj⟩
        refine Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_)
        show (if arrowMem e (f.2.unop ≫ φ) then (0 : Fin (Nat.succ Y.1))
            else if (UnitPart.looped k (cellOf e (morphismIndex (m + 1) 1))).Mem (f.2.unop ≫ φ)
              then 0 else f.1.hom.toFun j) =
          if (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n) (morphismIndex n (k + 1))).Mem
              (f.2.unop ≫ φ ≫ eqToHom (cellOf_morphismIndex e)) then 0
            else f.1.hom.toFun (if arrowMem e φ then 0 else j)
        have ha : arrowMem e (f.2.unop ≫ φ) = (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n)
            (morphismIndex n (k + 1))).Mem (f.2.unop ≫ φ ≫ eqToHom (cellOf_morphismIndex e)) :=
          congrArg (fun t => (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n)
            (morphismIndex n (k + 1))).Mem t) (Category.assoc _ _ _)
        by_cases h : arrowMem e (f.2.unop ≫ φ)
        · exact (if_pos h).trans (if_pos (ha ▸ h)).symm
        · refine (if_neg h).trans (Eq.trans ?_ (if_neg (ha ▸ h)).symm)
          rw [if_neg fun hl => h (arrowMem_of_looped e _ hl), if_neg fun hφ => h (by
            show (UnitPart.outOfUnit _ _).Mem ((f.2.unop ≫ φ) ≫ _)
            rw [Category.assoc]
            exact UnitPart.comp _ f.2.unop hφ)] } :
      pointedCell (UnitPart.looped k (cellOf e (morphismIndex (m + 1) 1))) ⟶
        pointedCell (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n) (morphismIndex n (k + 1))))
    (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

/-- The map to the cube is that of the arrows forgetting the direction `k`. -/
theorem cast_comp_toLooped :
    eqToHom (cellOf_morphismIndex e) ≫ toLooped n k = toCube e (morphismIndex (m + 1) 1) := by
  funext d
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  show ((toLooped n k d).toOrderHom _).val = _
  by_cases h : d.val < k
  · simp only [toLooped, toCube, dif_pos h]
    exact (eqToHom_val _ _).trans ((cast_val e d x).trans (eqToHom_val _ _).symm)
  · have hy : ∀ y : Fin ((morphismIndex n k d).len + 1), y.val = 0 := fun y => Nat.lt_one_iff.1
      (lt_of_lt_of_eq y.isLt (congrArg (fun t : SimplexCategory => t.len + 1)
        (morphismIndex_of_le (Nat.le_of_not_lt h))))
    exact (hy _).trans (hy _).symm

/-- The last components through the cell of the `(k + 1)`-morphisms are the last components. -/
theorem lastDirections_map_cast {l : Fin n → SimplexCategory}
    (φ : l ⟶ cellOf e (morphismIndex (m + 1) 1)) :
    (lastDirections e).map (φ ≫ eqToHom (cellOf_morphismIndex e)) ≫
        eqToHom (lastDirections_morphismIndex e) = lastMap e φ := by
  funext j
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  refine Eq.trans ?_ (lastMap_val e φ j x).symm
  show (((eqToHom (lastDirections_morphismIndex e) : _ ⟶ morphismIndex (m + 1) 1) j).toOrderHom
    _).val = _
  rw [Functor.eqToHom_proj]
  exact (eqToHom_val _ _).trans (cast_val e _ _)

/-- On the start of an arrow, and where it is looped, an arrow from the unit is at the unit. -/
theorem spot_arrow_eq (G : SSet.{u}) [GrpObj G]
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (p : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) p)
    (X : SegalGamma) {l : Fin n → SimplexCategory}
    (φ : l ⟶ cellOf e (morphismIndex (m + 1) 1)) (j : Fin (Nat.succ X))
    (hj : (UnitPart.looped k (cellOf e (morphismIndex (m + 1) 1))).Mem φ → j = 0)
    (h : arrowMem e φ) :
    (A.map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => j) (lastMap e φ).op :
        (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
          (X, op ((lastDirections e).obj l)))).hom.app _ p =
      (A.map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => 0) (lastMap e φ).op :
        (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
          (X, op ((lastDirections e).obj l)))).hom.app _ p := by
  by_cases hl : (UnitPart.looped k (cellOf e (morphismIndex (m + 1) 1))).Mem φ
  · rw [hj hl]
  let F := A ⋙ Mod.forget _
  let ψ := lastMap e φ
  let z : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) := SegalGamma.ofFun fun _ => 0
  let g : @Quiver.Hom SegalGamma _ (1 : ℕ) X := SegalGamma.ofFun fun _ => j
  have hψ : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).Mem ψ := by
    refine Or.inr fun x => Fin.ext ((lastMap_val e φ 0 x).trans ?_)
    let kn : Fin n := ⟨k, by omega⟩
    have hk : ∀ y, (((φ ≫ eqToHom (cellOf_morphismIndex e)) kn).toOrderHom y).val = 0 :=
      fun y => by
        refine congrArg Fin.val (h.resolve_left (fun ⟨d, hd, a, ha⟩ => hl ?_) y)
        exact ⟨d, hd, (φ d).toOrderHom 0, fun w => Fin.ext ((cast_val e d _).symm.trans
          ((congrArg Fin.val ((ha w).trans (ha 0).symm)).trans (cast_val e d _)))⟩
    have h0 : lastDirection e (0 : Fin (m + 1)) = ⟨k, by omega⟩ := Fin.ext (Nat.add_zero k)
    have key : ∀ i : Fin n, i = ⟨k, by omega⟩ → ∀ y, ((φ i).toOrderHom y).val = 0 := by
      rintro _ rfl y
      exact (cast_val e _ _).symm.trans (hk y)
    exact key _ h0 x
  have h1 := congrArg ((F.map (Prod.mkHom g (𝟙 _) :
    (((1 : ℕ), op ((lastDirections e).obj l)) : SegalGamma × _) ⟶
      (X, op ((lastDirections e).obj l)))).app (op ⦋0⦌)) (hp ψ hψ)
  simp only [Functor.curry_obj_obj_map, Functor.curry_obj_map_app] at h1
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    ← F.map_comp, ← F.map_comp, ← F.map_comp] at h1
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · exact congrArg (fun t => (F.map t).app (op ⦋0⦌) p)
      (Prod.ext (Category.id_comp g).symm (Category.comp_id ψ.op).symm)
  · refine congrArg (fun t => (F.map t).app (op ⦋0⦌) p) (Prod.ext ?_ ?_)
    · refine SegalGamma.hom_ext fun t => ?_
      induction t using Fin.cases with
      | zero => rfl
      | succ t => exact g.hom.map_point
    · exact (congrArg (ψ.op ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- **The arrows out of the unit.**  The adjunct takes an arrow with start at the unit to the
restriction of the map along the cell that it gives, an arrow out of the unit of the looping. -/
theorem adjunct_app_arrow (G : SSet.{u}) [GrpObj G]
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (α : cubeProductUnitOnBoundary e (A ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C)
    (p : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) p) :
    ((adjunct e C α).app (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).app
        (op ⦋0⦌) p =
      (coherentNat.precomp (toUnitArrowCell e) (Functor.uncurry.obj C)).app _
        ((coherentNat.precomp (cubeProductUnitCell G k e A p hp) _).app _
          (coherentNat.ofNatTrans α)) := by
  classical
  refine (restrict_app_eq_precomp _ _ (toUnitArrowCell e ≫ cubeProductUnitCell G k e A p hp)
    _ p fun X L s => ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.precomp_comp _ _ _) _) _)
  obtain ⟨⟨⟨φ, j⟩, hj⟩⟩ := s
  let j' : Fin (Nat.succ X.1) := if arrowMem e φ then 0 else j
  let F := A ⋙ Mod.forget _
  let h : (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
      ((smashUnital.obj (1 : ℕ)).obj X.1, op ((lastDirections e).obj X.2.unop)) :=
    Prod.mkHom (spot (1 : ℕ) X.1 j) (lastMap e φ).op
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact Eq.trans (congrArg (φ ≫ ·) (cast_comp_toLooped e).symm) (Category.assoc _ _ _).symm
  · refine (ConcreteCategory.congr_hom ((F.map h).naturality (L.unop.const ⦋0⦌ 0).op) p).trans ?_
    refine congrArg ((A.obj _).X.map (L.unop.const ⦋0⦌ 0).op) ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.map_comp _ _) (op ⦋0⦌)) p)
    have e1 : h = Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => j) (lastMap e φ).op :=
      Prod.ext (spot_one _ _) rfl
    have e2 : (F.map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => j) (lastMap e φ).op :
        (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
          (X.1, op ((lastDirections e).obj X.2.unop)))).app (op ⦋0⦌) p =
      (F.map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => j') (lastMap e φ).op :
        (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
          (X.1, op ((lastDirections e).obj X.2.unop)))).app (op ⦋0⦌) p := by
      by_cases ha : arrowMem e φ
      · exact (spot_arrow_eq e G A p hp X.1 φ j hj ha).trans (by simp [j', ha]; rfl)
      · simp [j', ha]
    refine Eq.trans (congrArg (fun t => (F.map t).app (op ⦋0⦌) p) e1) (e2.trans ?_)
    refine congrArg (fun t => (F.map t).app (op ⦋0⦌) p) (Prod.ext (Category.id_comp _).symm ?_)
    exact Quiver.Hom.unop_inj (lastDirections_map_cast e φ).symm

end CobordismSingularities.CubeAdjunct
