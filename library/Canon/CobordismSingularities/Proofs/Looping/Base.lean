import Canon.CobordismGeneral.DimensionZero.Proofs.Point
import Canon.CobordismProgram.FreeBoundary.Proofs
import Canon.CobordismSingularities.LoopMorphisms
import Canon.CobordismSingularities.Proofs.Assembly.Cells

/-!
# Unlooped shapes: the point and the half-interval

With no looped direction the pointed cell of the objects is the corepresented point and that of
the arrows out of the unit is the arrow with collapsed source.  So the map out of it given by a
point in the component of the standard one is seen as an equivalence by targets with duals, by
the framed cobordism hypothesis, and so is the one given by the half-interval, by the cobordism
hypothesis with free boundaries.

## Main results

* `CobordismSingularities.Looping.isEquivFor_cellNat_point`
* `CobordismSingularities.Looping.isEquivFor_cellNat_halfInterval`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract

noncomputable section

namespace CobordismSingularities.Looping

open CobordismLow.Slices (elementMap elementMap_app_id)

section Cells

variable {N : ℕ} {c : Fin N → SimplexCategory} (B : UnitPart c)

/-- The map from the corepresented cell onto a pointed cell. -/
def cellQuotient : corep (Index.mk 1 c) ⟶ pointedCellDiagram.{0} B :=
  elementMap (F := pointedCellDiagram.{0} B) (d := Index.mk 1 c) B.top

variable {B} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- The value of the map given by a cell at the top element is the cell. -/
theorem cellNat_app_top (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : B.IsTrivialOn p) :
    ((B.cellNat p hp).app (Index.mk 1 c)).app (op ⦋0⦌) B.top = p := by
  rw [UnitPart.cellNat_eq_cellHom p hp (UnitPart.mem_trivialCells_of_isTrivialOn hp)]
  exact UnitPart.cellHom_app_top (F := Functor.uncurry.obj A) p _

/-- On the corepresented cell the map given by a cell is the map of the cell. -/
theorem cellQuotient_cellNat (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : B.IsTrivialOn p) :
    cellQuotient B ≫ B.cellNat p hp =
      elementMap (F := Functor.uncurry.obj A) (d := Index.mk 1 c) p :=
  (CobordismGeneral.Slices.elementMap_comp _ _).trans
    (congrArg (fun q => elementMap q) (cellNat_app_top p hp))

/-- The cells with trivial boundary of the diagram of a `Γ`-object have trivial boundary. -/
theorem isTrivialOn_of_mem_trivialCells {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌}
    (hp : p ∈ (B.trivialCells (Functor.uncurry.obj A)).obj (op ⦋0⦌)) : B.IsTrivialOn p :=
  fun l φ hφ => by
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app ((A.map (SegalGamma.ofFun (m := 1)
    (m' := 1) fun _ => 0)).naturality φ.op) _) p).trans (hp φ hφ)).trans ?_
  show ((A.obj (1 : ℕ)).map φ.op).app _
    (((A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _).app _ p) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- When nothing goes to the unit the pointed cell is the corepresented one. -/
theorem isIso_cellQuotient (hB : ∀ ⦃l⦄ (φ : l ⟶ c), ¬ B.Mem φ) :
    IsIso (cellQuotient B) := by
  suffices ∀ d, IsIso ((cellQuotient B).app d) from NatIso.isIso_of_isIso_app _
  intro d
  suffices ∀ l, IsIso (((cellQuotient B).app d).app l) from NatIso.isIso_of_isIso_app _
  intro l
  refine (isIso_iff_bijective _).2 ⟨fun f g e => ?_,
    fun s => ⟨labelArrow d s.down.1.1 s.down.1.2, UnitPart.map_top d s.down⟩⟩
  have e' := congrArg (fun t => (ULift.down t).1) e
  refine Prod.ext (SegalGamma.hom_ext fun t => ?_) (Quiver.Hom.unop_inj ?_)
  · induction t using Fin.cases with
    | zero => exact f.1.hom.map_point.trans g.1.hom.map_point.symm
    | succ t =>
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      have hv : ∀ k : Index.mk 1 c ⟶ d,
          (((pointedCellDiagram.{0} B).map k).app (op ⦋0⦌) B.top).down.1.2 =
            k.1.hom.toFun (1 : Fin 2) := fun k =>
        (if_neg (hB _)).trans (congrArg k.1.hom.toFun (if_neg (hB _)))
      exact (hv f).symm.trans ((congrArg Prod.snd e').trans (hv g))
  · exact (Category.comp_id _).symm.trans ((congrArg Prod.fst e').trans (Category.comp_id _))

end Cells

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- With no looped direction nothing of the objects goes to the unit. -/
theorem not_looped_zero {N : ℕ} {c l : Fin N → SimplexCategory} (φ : l ⟶ c) :
    ¬ (UnitPart.looped 0 c).Mem φ :=
  fun ⟨_, hd, _⟩ => Nat.not_lt_zero _ hd

/-- Every cell has trivial boundary when there is no looped direction. -/
theorem isTrivialOn_looped_zero {N : ℕ} {c : Fin N → SimplexCategory}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) :
    (UnitPart.looped 0 c).IsTrivialOn p :=
  fun _ φ h => absurd h (not_looped_zero φ)

/-- With no looped direction the map given by a cell is seen as an equivalence with the map of
the cell. -/
theorem isEquivFor_cellNat_looped_zero {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsTarget C) {c : Fin N → SimplexCategory}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌)
    (h : IsEquivFor C (elementMap (F := Functor.uncurry.obj A) (d := Index.mk 1 c) p)) :
    IsEquivFor C ((UnitPart.looped 0 c).cellNat p (isTrivialOn_looped_zero p)) := by
  have := isIso_cellQuotient (B := UnitPart.looped 0 c) fun _ φ => not_looped_zero φ
  refine IsEquivFor.of_comp_left
    (.of_isLocal (isLocal_of_isIso (cellQuotient _)) hC) ?_
  rwa [cellQuotient_cellNat]

/-- **Theories of points are objects**: in dimension zero the map out of the pointed cell given by
the point is seen as an equivalence by every symmetric monoidal complete target. -/
theorem isEquivFor_cellNat_point_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    (hC : IsSymmetricMonoidalComplete C) :
    IsEquivFor C ((UnitPart.looped 0 (zeroIndex 0)).cellNat (PBordFrGamma.point 0)
      (isTrivialOn_looped_zero (PBordFrGamma.point 0))) := by
  refine isEquivFor_cellNat_looped_zero (isTarget_of_isSymmetricMonoidalComplete hC) _ ?_
  have h := CobordismGeneral.DimensionZero.isWeakEquivalence_evalPoint C hC
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (A := PBordFrGamma 0 0)
    (𝟙 (Functor.uncurry.obj (PBordFrGamma 0 0))) C (fun d => isWeakEquivalence_of_isIso _) hC
  have e : PBordFrGamma.evalPoint 0 C = symmMonoidalFun.evalAt C
      (op (zeroIndex 0)) (PBordFrGamma.point 0) := symmMonoidalFun.evalObj_eq C _
  have h' := h.of_homotopyClass_eq ((congrArg HomotopyClass.mk e).trans (hEeval _ _))
  exact (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).1
    ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp _).1
      (IsWeakEquivalence.of_comp_left hE h'))

/-- **Theories are objects**: for a framed bordism in the component of a turned standard point,
the map out of the unlooped pointed cell is seen as an equivalence by targets with duals. -/
theorem isEquivFor_cellNat_point (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {p : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌}
    (hp : SSet.π₀.mk p = SSet.π₀.mk (((turnMap A).app (Index.mk 1 (zeroIndex (n + 1)))).app
      (op ⦋0⦌) (PBordFrGamma.point (n + 1)))) :
    IsEquivFor C ((UnitPart.looped 0 (zeroIndex (n + 1))).cellNat p (isTrivialOn_looped_zero p)) :=
  by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have := isIso_turnMap A
  refine isEquivFor_cellNat_looped_zero hT p (isEquivFor_elementMap_of_π₀_eq hp ?_)
  rw [← CobordismGeneral.Slices.elementMap_comp]
  exact (isEquivFor_pointElement hC hD).comp (.of_isLocal (isLocal_of_isIso _) hT)

section HalfInterval

/-- The part of the arrow that goes to the unit, with no looped direction. -/
abbrev arrowPart (n : ℕ) : UnitPart (arrowIndex n) := UnitPart.outOfUnit 0 (arrowIndex n)

/-- The arrow does not all go to the unit. -/
theorem not_arrowPart_id (n : ℕ) : ¬ (arrowPart n).Mem (𝟙 (arrowIndex n)) := by
  rintro (⟨_, hd, _⟩ | h)
  · exact Nat.not_lt_zero _ hd
  · exact absurd (congrArg Fin.val (h (Fin.last 1))) one_ne_zero

/-- A morphism which goes to the unit factors through the source. -/
theorem eq_of_arrowPart {l : Fin (n + 1) → SimplexCategory} {φ : l ⟶ arrowIndex n}
    (h : (arrowPart n).Mem φ) :
    φ = toZero l ≫ sourceHom n := by
  have h0 : ∀ x, (φ 0).toOrderHom x = 0 :=
    h.resolve_left fun ⟨_, hd, _⟩ => Nat.not_lt_zero _ hd
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  induction i using Fin.cases with
  | zero => exact h0 x
  | succ j => exact Subsingleton.elim (α := Fin 1) _ _

/-- The cells of the bordisms with free boundary over an arrow with empty start have trivial
boundary. -/
theorem mem_trivialCells_of_mem_emptySub {L : SimplexCategoryᵒᵖ}
    (g : ((bdryDiagram n).obj (rowIndex n 1 ⦋1⦌)).obj L)
    (hg : (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app L g)) :
    g ∈ ((arrowPart n).trivialCells (bdryDiagram n)).obj L := by
  intro l φ hφ
  have key : ∀ a : topIndex (arrowIndex n) ⟶ topIndex l, a.2 = φ.op →
      (emptySub n).Mem (((bdryDiagram n).map a).app L g) := fun a ha => by
    let b : rowIndex n 1 ⦋0⦌ ⟶ topIndex l :=
      (a.1, Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)
    have e : a = rowEdge n 1 sourceEnd ≫ b := by
      refine Prod.ext (Category.id_comp _).symm (ha.trans (Quiver.Hom.unop_inj
        ((eq_of_arrowPart hφ).trans (funext fun i => ?_))))
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact Subsingleton.elim (α := Fin 1) _ _
    rw [e, Functor.map_comp]
    exact (emptySub n).mem_app b hg
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => IntSimplex.ext rfl rfl)
    (funext fun β => ?_)))
  exact (key (forgetArrow φ) rfl β).trans (key (partArrow φ) rfl β).symm

/-- An arrow with empty start has trivial boundary. -/
theorem isTrivialOn_arrowPart_of_mem_emptySub (x : ((bdryDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌)
    (hs : (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌) x)) :
    (arrowPart n).IsTrivialOn (A := freeBoundaryBord n) x :=
  isTrivialOn_of_mem_trivialCells (mem_trivialCells_of_mem_emptySub x hs)

/-- The element of the arrow at the index of the point. -/
def arrowBase (n : ℕ) :
    ((pointedCellDiagram.{0} (arrowPart n)).obj (Retract.pointIndex (n + 1))) _⦋0⦌ :=
  ULift.up ⟨(sourceHom n, (0 : Fin 1)), fun _ => rfl⟩

/-- The arrow with collapsed source onto the pointed cell of the arrows out of the unit. -/
def arrowShape (n : ℕ) : pointedArrow n ⟶ pointedCellDiagram.{0} (arrowPart n) :=
  pushout.desc (cellQuotient _) (elementMap (arrowBase n)) (by
    ext d l f
    refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ ?_))
    · exact funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
        induction i using Fin.cases with
        | zero => rfl
        | succ j => exact Subsingleton.elim (α := Fin 1) _ _))
    · refine (if_pos ?_).trans (if_pos ?_).symm
      · exact Or.inr fun x => rfl
      · exact Or.inr fun x => rfl)

/-- On the arrow it is the map onto the pointed cell. -/
theorem inl_arrowShape (n : ℕ) :
    pushout.inl (rowMap n 1 sourceEnd) (Retract.toPoint _) ≫ arrowShape n =
      cellQuotient _ :=
  pushout.inl_desc _ _ _

/-- On the point it is the base element. -/
theorem inr_arrowShape (n : ℕ) :
    pushout.inr (rowMap n 1 sourceEnd) (Retract.toPoint _) ≫ arrowShape n =
      elementMap (arrowBase n) :=
  pushout.inr_desc _ _ _

/-- The inverse on the elements: an element is the arrow moved to it. -/
def arrowShapeInv (n : ℕ) (d : Index (n + 1)) (l : SimplexCategoryᵒᵖ) :
    ((pointedCellDiagram.{0} (arrowPart n)).obj d).obj l → ((pointedArrow n).obj d).obj l :=
  fun s => ((pushout.inl (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l
    ((SegalGamma.ofFun (m := 1) fun _ => s.down.1.2, s.down.1.1.op) : rowIndex n 1 ⦋1⦌ ⟶ d)

/-- The pointed cell of the arrows out of the unit is the arrow with collapsed source. -/
theorem isIso_arrowShape (n : ℕ) : IsIso (arrowShape n) := by
  suffices ∀ d, IsIso ((arrowShape n).app d) from NatIso.isIso_of_isIso_app _
  intro d
  suffices ∀ l, IsIso (((arrowShape n).app d).app l) from NatIso.isIso_of_isIso_app _
  intro l
  have sq := ((IsPushout.of_hasPushout (rowMap n 1 sourceEnd) (Retract.toPoint _)).map
    ((evaluation _ _).obj d)).map ((evaluation _ _).obj l)
  have hinl := fun f : rowIndex n 1 ⦋1⦌ ⟶ d => ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (inl_arrowShape n) d) l) f
  have key : ∀ t, arrowShapeInv n d l (((arrowShape n).app d).app l t) = t := by
    suffices (((arrowShape n).app d).app l ≫ ↾(arrowShapeInv n d l)) =
        𝟙 (((pointedArrow n).obj d).obj l) from fun t => ConcreteCategory.congr_hom this t
    refine sq.hom_ext ?_ ?_
    · ext f
      refine (congrArg (arrowShapeInv n d l) (hinl f)).trans ?_
      by_cases hB : (arrowPart n).Mem (f.2.unop ≫ 𝟙 (arrowIndex n))
      · let g : rowIndex n 1 ⦋0⦌ ⟶ d := (SegalGamma.ofFun (m := 1) fun _ =>
          (0 : Fin (Nat.succ d.1)),
          Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)
        let g' : rowIndex n 1 ⦋0⦌ ⟶ d := (f.1,
          Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)
        have hc := fun h : rowIndex n 1 ⦋0⦌ ⟶ d => ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (pushout.condition (f := rowMap n 1 sourceEnd)
            (g := Retract.toPoint (row n 1 ⦋0⦌))) d) l) h
        have hf' : f.2.unop = toZero _ ≫ sourceHom n :=
          eq_of_arrowPart ((Category.comp_id f.2.unop).symm ▸ hB)
        have hd : ∀ h : rowIndex n 1 ⦋0⦌ ⟶ d, (rowEdge n 1 sourceEnd ≫ h).2 = f.2 := fun h => by
          refine Quiver.Hom.unop_inj (Eq.trans ?_ hf'.symm)
          funext i
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
          induction i using Fin.cases with
          | zero => rfl
          | succ j => exact Subsingleton.elim (α := Fin 1) _ _
        refine Eq.trans ?_ ((hc g).trans (Eq.trans ?_ ((hc g').symm.trans ?_)))
        · refine congrArg (((pushout.inl (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l)
            ?_
          refine Prod.ext (Eq.trans ?_ (Category.id_comp _).symm) ?_
          · exact congrArg (fun j => SegalGamma.ofFun (m := 1) fun _ => j) (if_pos hB)
          · exact (congrArg Quiver.Hom.op (Category.comp_id f.2.unop)).trans (hd g).symm
        · exact congrArg (((pushout.inr (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l)
            (Subsingleton.elim (α := Retract.pointIndex (n + 1) ⟶ d) _ _)
        · refine congrArg (((pushout.inl (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l)
            ?_
          exact Prod.ext (Category.id_comp _) (hd g')
      · refine congrArg (((pushout.inl (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l) ?_
        refine Prod.ext (SegalGamma.hom_ext fun t => ?_)
          (congrArg Quiver.Hom.op (Category.comp_id _))
        induction t using Fin.cases with
        | zero => exact f.1.hom.map_point.symm
        | succ t =>
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact (if_neg hB).trans (congrArg f.1.hom.toFun (if_neg (not_arrowPart_id n)))
    · ext h
      let s : rowIndex n 1 ⦋0⦌ ⟶ d := (SegalGamma.ofFun (m := 1) fun _ => (0 : Fin (Nat.succ d.1)),
          Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (pushout.condition (f := rowMap n 1 sourceEnd) (g :=
            Retract.toPoint (row n 1 ⦋0⦌))) d) l) s
      have hi := ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (inr_arrowShape n) d) l) h
      refine (congrArg (arrowShapeInv n d l) hi).trans (Eq.trans ?_ (hc.trans ?_))
      · refine congrArg (((pushout.inl (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l) ?_
        refine Prod.ext (Eq.trans ?_ (Category.id_comp _).symm) (Quiver.Hom.unop_inj ?_)
        · exact congrArg (fun j => SegalGamma.ofFun (m := 1) fun _ => j)
            (if_pos (Or.inr fun x => rfl))
        · funext i
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
          induction i using Fin.cases with
          | zero => rfl
          | succ j => exact Subsingleton.elim (α := Fin 1) _ _
      · exact congrArg (((pushout.inr (rowMap n 1 sourceEnd) (Retract.toPoint _)).app d).app l)
          (Subsingleton.elim (α := Retract.pointIndex (n + 1) ⟶ d) _ _)
  refine (isIso_iff_bijective _).2 ⟨fun _ _ e => (key _).symm.trans
    ((congrArg (arrowShapeInv n d l) e).trans (key _)), fun s => ⟨arrowShapeInv n d l s, ?_⟩⟩
  refine (hinl _).trans ?_
  obtain ⟨⟨⟨φ, j⟩, hj⟩⟩ := s
  refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.comp_id φ) ?_))
  by_cases hB : (arrowPart n).Mem (φ ≫ 𝟙 _)
  · exact (if_pos hB).trans (hj ((Category.comp_id φ) ▸ hB)).symm
  · exact (if_neg hB).trans
      (congrArg (SegalGamma.ofFun (m := 1) fun _ => j).hom.toFun (if_neg (not_arrowPart_id n)))

/-- An arrow out of the unit of the bordisms with free boundary, out of the pointed cell, is on
the collapse of the empty bordisms the arrow with collapsed source of the cell. -/
theorem arrowShape_cellNat (x : ((bdryDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌)
    (hx : (arrowPart n).IsTrivialOn (A := freeBoundaryBord n) x)
    (hs : (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌) x)) :
    arrowShape n ≫ ((arrowPart n).cellNat (A := freeBoundaryBord n) x hx :
        pointedCellDiagram.{0} (arrowPart n) ⟶ bdryDiagram n) ≫
        pushout.inl (emptySub n).ι (Retract.toPoint _) = arrowMap (emptySub n) x hs := by
  refine eq_arrowMap _ ?_ ?_
  · rw [← Category.assoc, inl_arrowShape]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pushout.inl (emptySub n).ι (Retract.toPoint _))
        (cellQuotient_cellNat (A := freeBoundaryBord n) _ _))
  · rw [← Category.assoc, inr_arrowShape]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pushout.inl _ _)
      (CobordismGeneral.Slices.elementMap_comp (arrowBase n) _)).trans ?_)
    refine (elementMap_inl_of_mem (emptySub n) (fun β => Fin.elim0 β)).trans ?_
    rw [point_hom_ext (Retract.toPoint _) (𝟙 _), Category.id_comp]

/-- The map out of the pointed cell given by an arrow out of the unit is seen as an equivalence
exactly when its arrow with collapsed source is. -/
theorem isEquivFor_cellNat_arrow_iff (hC : IsTarget C)
    (x : ((bdryDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌)
    (hx : (arrowPart n).IsTrivialOn (A := freeBoundaryBord n) x)
    (hs : (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌) x)) :
    IsEquivFor C ((arrowPart n).cellNat (A := freeBoundaryBord n) x hx) ↔
      IsEquivFor C (arrowMap (emptySub n) x hs) := by
  have := isIso_arrowShape n
  have hi : IsEquivFor C (arrowShape n) := .of_isLocal (isLocal_of_isIso _) hC
  have hl : IsEquivFor C (pushout.inl (emptySub n).ι (Retract.toPoint _)) :=
    .of_isLocal isLocal_inl_collapse_emptySub hC
  rw [← arrowShape_cellNat x hx hs]
  exact ⟨fun h => hi.comp (IsEquivFor.comp h hl),
    fun h => IsEquivFor.of_comp_right hl (hi.of_comp_left h)⟩

/-- **Boundary conditions are arrows out of the unit**: the map out of the pointed cell given by
the half-interval is seen as an equivalence by targets with duals. -/
theorem isEquivFor_cellNat_halfInterval (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C ((arrowPart n).cellNat (A := freeBoundaryBord n) (halfInterval n)
      (isTrivialOn_arrowPart_of_mem_emptySub _ (mem_emptySub_halfInterval n))) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  exact (isEquivFor_cellNat_arrow_iff hT _ _ (mem_emptySub_halfInterval n)).2
    (isEquivFor_halfMap hT
      (isEquivFor_crossingMap hC (cobordism_hypothesis_framed_domain_wall_proved n C hC hD).2)
      (isEquivFor_minusPointMap hC hD))

/-- Arrows out of the unit joined by an edge whose source is empty are seen as equivalences
together. -/
theorem isEquivFor_cellNat_arrow_of_edge
    {g : ((bdryDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌}
    (hg : (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app _ g))
    {x y : ((bdryDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌}
    (hgx : ((bdryDiagram n).obj _).map (SimplexCategory.δ (1 : Fin 2)).op g = x)
    (hgy : ((bdryDiagram n).obj _).map (SimplexCategory.δ (0 : Fin 2)).op g = y)
    (hx : (arrowPart n).IsTrivialOn (A := freeBoundaryBord n) x)
    (hy : (arrowPart n).IsTrivialOn (A := freeBoundaryBord n) y)
    (h : IsEquivFor C ((arrowPart n).cellNat (A := freeBoundaryBord n) y hy)) :
    IsEquivFor C ((arrowPart n).cellNat (A := freeBoundaryBord n) x hx) := by
  let S : SSet.{0} := (arrowPart n).trivialCells (bdryDiagram n)
  let p : S _⦋0⦌ := ⟨x, UnitPart.mem_trivialCells_of_isTrivialOn hx⟩
  let q : S _⦋0⦌ := ⟨y, UnitPart.mem_trivialCells_of_isTrivialOn hy⟩
  have e : SSet.π₀.mk p = SSet.π₀.mk q := SSet.π₀.sound (SSet.Edge.mk
    (⟨g, mem_trivialCells_of_mem_emptySub g hg⟩ : S _⦋1⦌) (Subtype.ext hgx) (Subtype.ext hgy))
  exact (congrArg (IsEquivFor C)
      (UnitPart.cellNat_eq_cellHom (A := freeBoundaryBord n) x hx p.2)).mpr
    ((UnitPart.isEquivFor_cellHom_iff e).2 ((congrArg (IsEquivFor C)
      (UnitPart.cellNat_eq_cellHom (A := freeBoundaryBord n) y hy q.2)).mp h))

end HalfInterval

end CobordismSingularities.Looping
