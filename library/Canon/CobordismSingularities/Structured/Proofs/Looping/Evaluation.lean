import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismSingularities.Structured.FreeBoundaryAction
import Canon.CobordismSingularities.Structured.Proofs.Looping.SuspensionProduct

/-!
# Evaluation of theories with values in a looping

Under the isomorphism of the suspension with the iterated suspension, the cells by which theories
are evaluated at objects and at arrows out of the unit are the suspended cells.  So the
evaluations are weak equivalences when targets with duals see the cells with no looped direction
as equivalences.

## Main results

* `CobordismSingularities.Looping.cubeProductCell_eq`, `cubeProductUnitCell_eq`: the cells.
* `CobordismSingularities.Looping.isWeakEquivalence_precomp_suspensionCell`,
  `isWeakEquivalence_precomp_suspensionUnitCell`: the evaluations.
* `CobordismSingularities.Looping.isWeakEquivalence_precomp_cubeProductCell_framedBlockMod`,
  `isWeakEquivalence_precomp_cubeProductUnitCell_halfIntervalEndMod`: at the standard cells.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Looping

variable {d k : ℕ} (h : k + d = d + k) {A : Local.Diagram d}

/-- On vertices the map forgetting the direction `k` is the identity in the looped ones and zero
in the others. -/
theorem toLooped_val (n k : ℕ) (a : Fin n) (x) :
    ((toLooped n k a).toOrderHom x : ℕ) = if (a : ℕ) < k then (x : ℕ) else 0 := by
  have key : ∀ {x y : SimplexCategory} (p : x = y) (z : Fin (x.len + 1)),
      ((eqToHom p).toOrderHom z).val = z.val := by
    rintro x y rfl z
    rfl
  unfold toLooped
  split
  next h => exact key _ x
  next h => rfl

/-- **The cell of the product is the suspended cell**: at the other name of the index, a map out
of the pointed cell of the product which takes the top element to the identity in the looped
directions and the cell is the suspension of the map given by the cell. -/
theorem suspTower_comp_suspensionIso {c₀ : Fin d → SimplexCategory} {B₀ : UnitPart c₀}
    (hB₀ : ¬ B₀.Mem (𝟙 c₀)) (g : pointedCellDiagram.{0} B₀ ⟶ A)
    (p : (A.obj (topIndex c₀)) _⦋0⦌)
    (hg : (g.app (topIndex c₀)).app (op ⦋0⦌) B₀.top = p)
    {c' : Fin (d + k) → SimplexCategory} {B' : UnitPart c'} (e : towerIndex c₀ k = c')
    (he : ∀ ⦃l : Fin (d + k) → SimplexCategory⦄ (φ : l ⟶ towerIndex c₀ k),
      B'.Mem (φ ≫ eqToHom e) ↔ (towerPart B₀ k).Mem φ)
    (v : c' ⟶ morphismIndex (d + k) k)
    (hval : ∀ (a : Fin (d + k)) x, ((v a).toOrderHom x : ℕ) = if (a : ℕ) < k then (x : ℕ) else 0)
    (f : topIndex c₀ ⟶ topIndex ((lastDirections h).obj c'))
    (ec : (lastDirections h).obj c' = c₀) (hf : f = Prod.mkHom (𝟙 _) (eqToHom ec).op)
    (hv) (hp) :
    suspTower g k ≫ (suspensionIso h A).hom =
      cellMapHom (eqToHom e) he ≫
        pointedProductCell (F := inLastDirections h A) _ ((A.map f).app _ p) v hv hp := by
  classical
  refine UnitPart.hom_ext ?_
  show ((suspensionIso h A).hom.app _).app _
    (((suspTower g k).app _).app _ (towerPart B₀ k).top) = _
  rw [suspTower_app_top_eq, hg]
  subst e hf
  refine Subtype.ext ?_
  refine (congrArg (fun q : (towerIndex c₀ k ⟶ towerIndex (morphismIndex d 0) k) ×
      (A.obj ((restrictIndex (shiftPlace d k)).obj (topIndex (towerIndex c₀ k)))) _⦋0⦌ =>
    (q.1 ≫ (eqToIso (towerIndex_morphismIndex_zero d k)).hom,
      ((eqToIso (restrictIndex_shiftPlace_comp h A)).hom.app
        (topIndex (towerIndex c₀ k))).app (op ⦋0⦌) q.2))
    (iterSuspProductIso_towerCell A (c₀ := c₀) p k)).trans (Prod.ext ?_ ?_)
  · refine funext fun a => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
      Fin.ext ?_))
    refine ((eqToHom_val (towerIndex_morphismIndex_zero d k) a _).trans
      (towerHom_toObject_val _ k a x)).trans ?_
    exact (hval a x).symm
  · show _ = ((inLastDirections h A).obj (topIndex (towerIndex c₀ k))).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (((inLastDirections h A).map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ =>
        if (towerPart B₀ k).Mem (𝟙 (towerIndex c₀ k)) then 0 else 1)
          (𝟙 (towerIndex c₀ k) ≫ eqToHom rfl).op)).app _ _)
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply,
      if_neg (not_towerPart_id hB₀ k)]
    let P := Functor.prod (𝟭 SegalGamma) (lastDirections h).op
    let m : topIndex (towerIndex c₀ k) ⟶ topIndex (towerIndex c₀ k) :=
      Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))
        (𝟙 (towerIndex c₀ k) ≫ eqToHom rfl).op
    have hm : m = 𝟙 _ := by
      refine Prod.ext (SegalGamma.hom_ext fun t => ?_) ?_
      · induction t using Fin.cases with
        | zero => rfl
        | succ t => fin_cases t; rfl
      · show (𝟙 (towerIndex c₀ k) ≫ eqToHom rfl).op = _
        simp
    have hq : topIndex c₀ = P.obj (topIndex (towerIndex c₀ k)) := congrArg topIndex ec.symm
    let a : topIndex c₀ ⟶ (restrictIndex (shiftPlace d k)).obj (topIndex (towerIndex c₀ k)) :=
      eqToHom (congrArg topIndex (towerIndex_shiftPlace c₀ k).symm)
    let a' : topIndex c₀ ⟶ P.obj (topIndex (towerIndex c₀ k)) :=
      Prod.mkHom (𝟙 _) (eqToHom ec).op
    have ef : a' ≫ P.map m = eqToHom hq := by
      rw [hm, P.map_id]
      refine (Category.comp_id _).trans ?_
      have key : ∀ {a b : Fin d → SimplexCategory} (r : a = b),
          (Prod.mkHom (𝟙 _) (eqToHom r).op : topIndex b ⟶ topIndex a) =
            eqToHom (congrArg topIndex r.symm) := by
        rintro a b rfl
        rfl
      exact key ec
    show (A.map a ≫ (eqToIso (restrictIndex_shiftPlace_comp h A)).hom.app
        (topIndex (towerIndex c₀ k))).app (op ⦋0⦌) p =
      (A.map a' ≫ A.map (P.map m)).app (op ⦋0⦌) p
    have eq : A.map a ≫ (eqToIso (restrictIndex_shiftPlace_comp h A)).hom.app
        (topIndex (towerIndex c₀ k)) = A.map a' ≫ A.map (P.map m) := by
      rw [← A.map_comp, ef, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_map, eqToHom_trans]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) _

/-- Changing the name of a multi-index and back changes nothing. -/
theorem cellMapHom_eqToHom_symm_comp {N : ℕ} {c c' : Fin N → SimplexCategory} {B : UnitPart c}
    {B' : UnitPart c'} {X : Local.Diagram N} (e : c = c')
    (h₁ : ∀ ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ eqToHom e) ↔ B.Mem φ)
    (h₂ : ∀ ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ c'), B.Mem (φ ≫ eqToHom e.symm) ↔ B'.Mem φ)
    (s : pointedCellDiagram.{0} B' ⟶ X) :
    cellMapHom (eqToHom e.symm) h₂ ≫ cellMapHom (eqToHom e) h₁ ≫ s = s := by
  subst e
  rw [← Category.assoc]
  refine (congrArg (· ≫ s) ?_).trans (Category.id_comp s)
  refine NatTrans.ext (funext fun X => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
    fun z => ?_)
  exact congrArg ULift.up (Subtype.ext (Prod.ext
    ((Category.assoc _ _ _).trans ((congrArg (z.down.1.1 ≫ ·) (Category.id_comp _)).trans
      (Category.comp_id _))) rfl))

/-- The looped objects and the tower over the objects are renamed into one another. -/
theorem mem_looped_rename_symm (d k : ℕ) ⦃l : Fin (d + k) → SimplexCategory⦄
    (φ : l ⟶ towerIndex (morphismIndex d 0) k) :
    (UnitPart.looped k (morphismIndex (d + k) k)).Mem
        (φ ≫ eqToHom (morphismIndex_looped_eq d k).symm) ↔
      (towerPart (objectPart d) k).Mem φ := by
  rw [← mem_looped_rename d k, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable {G : SSet.{0}} [GrpObj G]

/-- **The cell of the objects is the suspended cell.** -/
theorem cubeProductCell_eq (A : Local.Index d ⥤ Mod SSet.{0} G)
    (g : pointedCellDiagram.{0} (UnitPart.looped 0 (morphismIndex d 0)) ⟶ A ⋙ Mod.forget _)
    (p : (A.obj (topIndex (zeroIndex d))).X _⦋0⦌)
    (hg : (g.app (topIndex (morphismIndex d 0))).app (op ⦋0⦌)
      (UnitPart.looped 0 (morphismIndex d 0)).top = p) :
    cubeProductCell G k h A p =
      loopedTowerHom g k ≫ (suspensionIso h (A ⋙ Mod.forget _)).hom := by
  have ec : (lastDirections h).obj (morphismIndex (d + k) k) = morphismIndex d 0 :=
    funext fun j => (morphismIndex_of_le (Nat.le_add_right k j)).trans
      (morphismIndex_of_le (Nat.zero_le _)).symm
  rw [loopedTowerHom, Category.assoc]
  refine Eq.trans ?_ (congrArg (cellMapHom _ _ ≫ ·) (suspTower_comp_suspensionIso h
    (fun hm => not_looped_zero _ hm) g p hg (morphismIndex_looped_eq d k).symm
    (mem_looped_rename_symm d k) (𝟙 _) (fun a x => ?_)
    (Prod.mkHom (𝟙 _) (toZero ((lastDirections h).obj (morphismIndex (d + k) k))).op) ec ?_
    (fun _ φ hm => by rwa [Category.comp_id] at hm)
    fun _ φ hm hn => absurd ((Category.comp_id φ).symm ▸ hm) hn)).symm
  · exact (cellMapHom_eqToHom_symm_comp _ _ _ _).symm
  · split
    · rfl
    next ha =>
      have hl : (morphismIndex (d + k) k a).len = 0 :=
        congrArg SimplexCategory.len (morphismIndex_of_le (Nat.not_lt.1 ha))
      have := x.isLt
      show (x : ℕ) = 0
      omega
  · exact congrArg (fun t : (lastDirections h).obj (morphismIndex (d + k) k) ⟶ zeroIndex d =>
      (Prod.mkHom (𝟙 _) t.op :
        topIndex (zeroIndex d) ⟶ topIndex ((lastDirections h).obj (morphismIndex (d + k) k))))
      (hom_morphismIndex_zero_ext (d := d) _ _)

/-- **The cell of the arrows out of the unit is the suspended cell.** -/
theorem cubeProductUnitCell_eq {d : ℕ} (h : k + (d + 1) = d + 1 + k)
    (A : Local.Index (d + 1) ⥤ Mod SSet.{0} G)
    (g : pointedCellDiagram.{0}
      (UnitPart.outOfUnit ⟨0, d.succ_pos⟩ (morphismIndex (d + 1) (0 + 1))) ⟶ A ⋙ Mod.forget _)
    (p : (A.obj (topIndex (morphismIndex (d + 1) 1))).X _⦋0⦌) (hp)
    (hg : (g.app (topIndex (morphismIndex (d + 1) (0 + 1)))).app (op ⦋0⦌)
      (UnitPart.outOfUnit ⟨0, d.succ_pos⟩ (morphismIndex (d + 1) (0 + 1))).top = p) :
    cubeProductUnitCell G k h A p hp =
      outTowerHom d.succ_pos g k ≫ (suspensionIso h (A ⋙ Mod.forget _)).hom := by
  have hk : k < d + 1 + k := Nat.lt_add_of_pos_left d.succ_pos
  have hne : ¬ (UnitPart.outOfUnit ⟨0, d.succ_pos⟩ (morphismIndex (d + 1) (0 + 1))).Mem
      (𝟙 (morphismIndex (d + 1) (0 + 1))) := by
    rintro (h' | h')
    · exact not_looped_zero _ h'
    · have hl : (morphismIndex (d + 1) (0 + 1) ⟨0, d.succ_pos⟩).len = 1 :=
        congrArg SimplexCategory.len (morphismIndex_of_lt Nat.one_pos)
      exact one_ne_zero (congrArg Fin.val (h' ⟨1, by omega⟩))
  have hr : ∀ ⦃l : Fin (d + 1 + k) → SimplexCategory⦄
      (φ : l ⟶ towerIndex (morphismIndex (d + 1) (0 + 1)) k),
      (UnitPart.outOfUnit ⟨k, hk⟩ (morphismIndex (d + 1 + k) (k + 1))).Mem
          (φ ≫ eqToHom (morphismIndex_out_eq (d + 1) k).symm) ↔
        (towerPart (UnitPart.outOfUnit ⟨0, d.succ_pos⟩ (morphismIndex (d + 1) (0 + 1))) k).Mem
          φ := fun l φ => by
    rw [← mem_outOfUnit_rename d.succ_pos k, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  rw [outTowerHom, Category.assoc]
  refine Eq.trans ?_ (congrArg (cellMapHom _ _ ≫ ·) (suspTower_comp_suspensionIso h
    hne g p hg (morphismIndex_out_eq (d + 1) k).symm hr (toLooped (d + 1 + k) k)
    (toLooped_val (d + 1 + k) k)
    (Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex h)).op)
    (lastDirections_morphismIndex h) rfl
    (fun _ φ hm => Or.inl ((looped_comp_toLooped φ).1 hm)) ?_)).symm
  exact (cellMapHom_eqToHom_symm_comp _ _ _ _).symm

/-- **Evaluation at an object is a weak equivalence** when targets with duals see the map out of
the pointed cell given by it as an equivalence. -/
theorem isWeakEquivalence_precomp_suspensionCell {n : ℕ} (hd : 0 < d) (e : k + d = n)
    (A : Local.Index d ⥤ Mod SSet.{0} G)
    (g : pointedCellDiagram.{0} (UnitPart.looped 0 (morphismIndex d 0)) ⟶ A ⋙ Mod.forget _)
    (p : (A.obj (topIndex (zeroIndex d))).X _⦋0⦌)
    (hg : (g.app (topIndex (morphismIndex d 0))).app (op ⦋0⦌)
      (UnitPart.looped 0 (morphismIndex d 0)).top = p)
    (base : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d,
      IsSymmetricMonoidalComplete C → HasDuals C → IsEquivFor C g)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (cubeProductCell G k e A p) (Functor.uncurry.obj C)) := by
  obtain rfl : n = d + k := by omega
  refine (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).2 ?_
  rw [cubeProductCell_eq e A g p hg]
  have := (suspensionIso e (A ⋙ Mod.forget G)).isIso_hom
  exact (isEquivFor_loopedTowerHom hd g base k hC hD).comp
    (.of_isLocal (@isLocal_of_isIso _ _ _ _ this) (isTarget_of_isSymmetricMonoidalComplete hC))

/-- **Evaluation at an arrow out of the unit is a weak equivalence** when targets with duals see
the map out of the pointed cell given by it as an equivalence. -/
theorem isWeakEquivalence_precomp_suspensionUnitCell {n d : ℕ} (e : k + (d + 1) = n)
    (A : Local.Index (d + 1) ⥤ Mod SSet.{0} G)
    (g : pointedCellDiagram.{0}
      (UnitPart.outOfUnit ⟨0, d.succ_pos⟩ (morphismIndex (d + 1) (0 + 1))) ⟶ A ⋙ Mod.forget _)
    (p : (A.obj (topIndex (morphismIndex (d + 1) 1))).X _⦋0⦌) (hp)
    (hg : (g.app (topIndex (morphismIndex (d + 1) (0 + 1)))).app (op ⦋0⦌)
      (UnitPart.outOfUnit ⟨0, d.succ_pos⟩ (morphismIndex (d + 1) (0 + 1))).top = p)
    (base : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1),
      IsSymmetricMonoidalComplete C → HasDuals C → IsEquivFor C g)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (cubeProductUnitCell G k e A p hp) (Functor.uncurry.obj C)) := by
  obtain rfl : n = d + 1 + k := by omega
  refine (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).2 ?_
  rw [cubeProductUnitCell_eq e A g p hp hg]
  have := (suspensionIso e (A ⋙ Mod.forget G)).isIso_hom
  exact (isEquivFor_outTowerHom d.succ_pos g base k hC hD).comp
    (.of_isLocal (@isLocal_of_isIso _ _ _ _ this) (isTarget_of_isSymmetricMonoidalComplete hC))

/-! ### The standard cells -/

section Standard

open HigherBord

variable {n d : ℕ}

/-- **The cell of the standard framed point evaluates by a weak equivalence** into the objects of
the looping, for targets with duals. -/
theorem isWeakEquivalence_precomp_cubeProductCell_framedBlockMod
    (e : k + (d + 1) = n) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (cubeProductCell _ k e
      (Functor.uncurry.obj (framedBlockMod d)) (PBordFrGamma.point (d + 1)))
        (Functor.uncurry.obj C)) :=
  isWeakEquivalence_precomp_suspensionCell (d := d + 1) d.succ_pos e
    (Functor.uncurry.obj (framedBlockMod d))
    (show _ ⟶ Functor.uncurry.obj (framedBlockMod d) ⋙ Mod.forget _ from
      (UnitPart.looped 0 (morphismIndex (d + 1) 0)).cellNat
      (A := PBordFrGamma (d + 1) (d + 1)) (PBordFrGamma.point (d + 1)) (isTrivialOn_looped_zero _))
    (PBordFrGamma.point (d + 1))
    (cellNat_app_top (A := PBordFrGamma (d + 1) (d + 1)) (PBordFrGamma.point (d + 1))
      (isTrivialOn_looped_zero _))
    (fun _ hC hD => isEquivFor_cellNat_standardPoint hC hD) hC hD

/-- **The cell of the half-interval evaluates by a weak equivalence** into the arrows out of the
unit of the looping, for targets with duals. -/
theorem isWeakEquivalence_precomp_cubeProductUnitCell_halfIntervalEndMod
    (e : k + (d + 1) = n) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (hp) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (cubeProductUnitCell _ k e
      (Functor.uncurry.obj (halfIntervalEndMod d))
        ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) hp)
        (Functor.uncurry.obj C)) :=
  isWeakEquivalence_precomp_suspensionUnitCell e (Functor.uncurry.obj (halfIntervalEndMod d))
    (show _ ⟶ Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _ from
      (UnitPart.outOfUnit (halfIntervalEnd d).datum.coneDirection
        (morphismIndex (d + 1) (0 + 1))).cellNat
          ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel)
          ((halfIntervalEnd d).datum.isTrivialOn_cone (halfIntervalEnd d).singularLabel))
    ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) hp
    (cellNat_app_top (A := (halfIntervalEnd d).datum.bord)
      ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel)
      ((halfIntervalEnd d).datum.isTrivialOn_cone (halfIntervalEnd d).singularLabel))
    (fun _ hC hD => isEquivFor_cellNat_halfIntervalEndCone hC hD) hC hD

end Standard

end CobordismSingularities.Looping
