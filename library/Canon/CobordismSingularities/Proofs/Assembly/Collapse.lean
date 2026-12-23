import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.CobordismSingularities.Proofs.Assembly.Cells
import Canon.CobordismSingularities.Proofs.Assembly.Pairs
import Canon.CobordismSingularities.Proofs.Assembly.Squares

/-!
# Arrows out of the unit with collapsed target

An arrow out of the unit in the `i`-fold looping whose target is collapsed is a closed
`(i + 1)`-morphism: the pointed cells form a pushout square along the inclusion of targets, with
the pointed cell all of whose faces go to the unit at the corner, and every target sees that cell
as the point.  So collapsing the part of closed cells in any pair seen as targets and arrows gives
a diagram seen as the cell of a closed morphism one level higher.  This is the case of an empty
link.

## Main definitions

* `CobordismSingularities.UnitPart.full c`: the part of all morphisms.
* `CobordismSingularities.collapseUnit`, `collapseTarget`, `collapseArrow`: the sides of the
  square.
* `CobordismSingularities.closedToCollapse i w`: the map of the closed cell one level higher to
  a collapsed diagram.

## Main results

* `CobordismSingularities.isPushout_collapseArrow`: the square of pointed cells.
* `CobordismSingularities.isEquivFor_toPoint_full`: the cell at the unit is seen as the point.
* `CobordismSingularities.isEquivFor_comp_closedToCollapse_iff`: maps out of a collapsed diagram.
-/

open CategoryTheory Simplicial Opposite Limits CobordismLow.Local
open HigherCat hiding toPoint
open CobordismProgram.Retract (IsEquivFor toPoint point collapse collapseMap point_hom_ext)

noncomputable section

namespace CobordismSingularities

variable {n : ℕ} {c c' : Fin n → SimplexCategory}

/-- The part of all morphisms: everything goes to the unit. -/
def UnitPart.full (c : Fin n → SimplexCategory) : UnitPart c :=
  ⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩

open scoped Classical in
/-- The map of pointed cells along a map of multi-indices that takes a part into another, sending
to the unit what the larger part contains. -/
def collapseMapCell {B : UnitPart c} {B' : UnitPart c'} (v : c ⟶ c')
    (h : ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ → B'.Mem (φ ≫ v)) :
    pointedCell B ⟶ pointedCell B' where
  app X := ↾fun p => ⟨(p.1.1 ≫ v, if B'.Mem (p.1.1 ≫ v) then 0 else p.1.2), fun hp => if_pos hp⟩
  naturality X Y f := by
    ext p
    refine Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_)
    show (if B'.Mem ((f.2.unop ≫ p.1.1) ≫ v) then (0 : Fin (Nat.succ Y.1))
        else if B.Mem (f.2.unop ≫ p.1.1) then 0 else f.1.hom.toFun p.1.2) =
      if B'.Mem (f.2.unop ≫ p.1.1 ≫ v) then 0
        else f.1.hom.toFun (if B'.Mem (p.1.1 ≫ v) then 0 else p.1.2)
    have e : (f.2.unop ≫ p.1.1) ≫ v = f.2.unop ≫ p.1.1 ≫ v := Category.assoc _ _ _
    by_cases hf : B'.Mem (f.2.unop ≫ p.1.1 ≫ v)
    · rw [if_pos hf, if_pos (e.symm ▸ hf)]
    · rw [if_neg hf, if_neg (e.symm ▸ hf),
        if_neg fun hB => hf (e ▸ h _ hB),
        if_neg fun hB' => hf (B'.comp f.2.unop hB')]

/-- The same map of diagrams of discrete simplicial sets. -/
abbrev collapseMapDiagram {B : UnitPart c} {B' : UnitPart c'} (v : c ⟶ c')
    (h : ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ → B'.Mem (φ ≫ v)) :
    pointedCellDiagram.{0} B ⟶ pointedCellDiagram.{0} B' :=
  Functor.whiskerRight (collapseMapCell v h)
    (uliftFunctor.{0, 0} ⋙ SimplicialObject.const Type)

/-- Sending a closed cell to the unit. -/
abbrev collapseUnit (i : Fin n) :
    pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val)) ⟶
      pointedCellDiagram.{0} (UnitPart.full (morphismIndex n i.val)) :=
  collapseMapDiagram (𝟙 _) fun _ _ _ => trivial

/-- The unit as the target of a closed cell one level higher. -/
abbrev collapseTarget (i : Fin n) :
    pointedCellDiagram.{0} (UnitPart.full (morphismIndex n i.val)) ⟶
      pointedCellDiagram.{0} (UnitPart.looped (i.val + 1) (morphismIndex n (i.val + 1))) :=
  collapseMapDiagram (targetHom i) fun _ φ _ =>
    ⟨i, Nat.lt_succ_self _, ((φ ≫ targetHom i) i).toOrderHom 0, fun _ => Fin.ext
      ((targetHom_self_val i _).trans (targetHom_self_val i _).symm)⟩

/-- What is constant at the start or in an earlier direction is constant in one of the directions
up to that one. -/
theorem looped_succ_of_outOfUnit (i : Fin n) ⦃l : Fin n → SimplexCategory⦄
    (φ : l ⟶ morphismIndex n (i.val + 1))
    (h : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem φ) :
    (UnitPart.looped (i.val + 1) (morphismIndex n (i.val + 1))).Mem φ :=
  h.elim (fun ⟨d, hd, a, ha⟩ => ⟨d, hd.trans (Nat.lt_succ_self _), a, ha⟩)
    fun h0 => ⟨i, Nat.lt_succ_self _, 0, h0⟩

/-- An arrow out of the unit with its target sent to the unit is a closed cell. -/
abbrev collapseArrow (i : Fin n) :
    pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))) ⟶
      pointedCellDiagram.{0} (UnitPart.looped (i.val + 1) (morphismIndex n (i.val + 1))) :=
  collapseMapDiagram (𝟙 _) fun l φ h => by
    rw [Category.comp_id]
    exact looped_succ_of_outOfUnit i φ h

/-- A morphism that is constant at `1` in the direction `i` factors through the targets. -/
theorem exists_comp_targetHom (i : Fin n) {l : Fin n → SimplexCategory}
    (φ : l ⟶ morphismIndex n (i.val + 1)) (h : ∀ x, ((φ i).toOrderHom x).val = 1) :
    ∃ ψ : l ⟶ morphismIndex n i.val, ψ ≫ targetHom i = φ := by
  refine ⟨fun d => if hd : d = i then SimplexCategory.const _ _ 0
    else φ d ≫ eqToHom (by
      have hne : d.val ≠ i.val := fun e => hd (Fin.ext e)
      simp only [morphismIndex]
      split <;> split <;> first | rfl | omega), funext fun d => ?_⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  by_cases hd : d = i
  · subst hd
    exact (targetHom_self_val d _).trans (h x).symm
  · refine (targetHom_ne_val hd _).trans ?_
    have key : ∀ {a b : SimplexCategory} (e : a = b) (y : Fin (a.len + 1)),
        ((eqToHom e).toOrderHom y).val = y.val := by
      rintro a b rfl y
      rfl
    show ((dite (d = i) _ _ : l d ⟶ morphismIndex n i.val d).toOrderHom x).val = _
    rw [dif_neg hd]
    exact key _ _

/-- The inclusion of targets is injective on morphisms into the cells. -/
theorem comp_targetHom_injective (i : Fin n) {l : Fin n → SimplexCategory}
    {ψ ψ' : l ⟶ morphismIndex n i.val} (h : ψ ≫ targetHom i = ψ' ≫ targetHom i) : ψ = ψ' := by
  funext d
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  by_cases hd : d = i
  · subst hd
    have hl : (morphismIndex n d.val d).len = 0 := by
      rw [morphismIndex_of_le le_rfl]
    have h₁ := ((ψ d).toOrderHom x).isLt
    have h₂ := ((ψ' d).toOrderHom x).isLt
    omega
  · exact (targetHom_ne_val hd _).symm.trans ((congrArg
      (fun φ : l ⟶ morphismIndex n (i.val + 1) => ((φ d).toOrderHom x).val) h).trans
        (targetHom_ne_val hd _))

/-- The map of pointed cells of the inclusion of targets is a monomorphism. -/
instance mono_targetCells (i : Fin n) : Mono (targetCells i) := by
  have : ∀ d, Mono ((targetCells i).app d) := fun d => by
    have : ∀ L, Mono (((targetCells i).app d).app L) := fun L =>
      (mono_iff_injective _).2 fun x y e => by
        have e' : (⟨(x.down.1.1 ≫ targetHom i, x.down.1.2), _⟩ : (pointedCell
            (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))).obj d) =
              ⟨(y.down.1.1 ≫ targetHom i, y.down.1.2), _⟩ := congrArg ULift.down e
        have e₁ := congrArg (fun z => z.1.1) e'
        have e₂ := congrArg (fun z => z.1.2) e'
        exact ULift.ext _ _ (Subtype.ext (Prod.ext (comp_targetHom_injective i e₁) e₂))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The sides of the square of pointed cells commute on cells. -/
theorem collapse_square_apply (i : Fin n) (d : Index n) (L : SimplexCategoryᵒᵖ)
    (x : ((pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val))).obj d).obj L) :
    ((collapseTarget i).app d).app L (((collapseUnit i).app d).app L x) =
      ((collapseArrow i).app d).app L (((targetCells i).app d).app L x) := by
  classical
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · show (x.down.1.1 ≫ 𝟙 _) ≫ targetHom i = (x.down.1.1 ≫ targetHom i) ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
  · exact (if_pos ⟨i, Nat.lt_succ_self _, _, fun _ => Fin.ext
      ((targetHom_self_val i _).trans (targetHom_self_val i (0 : Fin (_ + 1))).symm)⟩).trans
        (if_pos (by
          rw [Category.comp_id]
          exact ⟨i, Nat.lt_succ_self _, ((x.down.1.1 ≫ targetHom i) i).toOrderHom 0, fun _ =>
            Fin.ext ((targetHom_self_val i _).trans (targetHom_self_val i _).symm)⟩)).symm

open scoped Classical in
/-- **The square of pointed cells.**  An arrow out of the unit with its target collapsed is a
closed cell one level higher. -/
theorem isPushout_collapseArrow (i : Fin n) :
    IsPushout (collapseUnit i) (targetCells i) (collapseTarget i) (collapseArrow i) := by
  refine Sub.isPushout_of_app ?_ fun d L => ?_
  · exact NatTrans.ext (funext fun d => SSet.hom_ext fun L =>
      ConcreteCategory.hom_ext _ _ fun x => collapse_square_apply i d L x)
  have hr : Function.Injective (((collapseTarget i).app d).app L) := fun x y e => by
    have e' := congrArg (fun z => z.down.1.1) e
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (comp_targetHom_injective i e') ?_))
    exact (x.down.2 trivial).trans (y.down.2 trivial).symm
  have : Mono (((collapseTarget i).app d).app L) := (mono_iff_injective _).2 hr
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x x' e => ?_, fun u a e => ?_⟩
    · exact ConcreteCategory.hom_ext _ _ fun x => collapse_square_apply i d L x
    · exact (mono_iff_injective _).1 (inferInstance : Mono (((targetCells i).app d).app L)) e.2
    · have e₁ : u.down.1.1 ≫ targetHom i = a.down.1.1 ≫ 𝟙 _ := congrArg (fun z => z.down.1.1) e
      rw [Category.comp_id] at e₁
      refine ⟨ULift.up ⟨(u.down.1.1, a.down.1.2), fun hu => a.down.2
        (e₁ ▸ (outOfUnit_comp_targetHom i _).2 hu)⟩, ?_, ?_⟩
      · refine ULift.ext _ _ (Subtype.ext (Prod.ext (Category.comp_id _) ?_))
        exact (if_pos trivial).trans (u.down.2 trivial).symm
      · exact ULift.ext _ _ (Subtype.ext (Prod.ext e₁ rfl))
  · refine Set.eq_univ_of_forall fun z => Or.inr ?_
    refine ⟨ULift.up ⟨(z.down.1.1, z.down.1.2), fun hz => z.down.2
      (looped_succ_of_outOfUnit i _ hz)⟩, ?_⟩
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (Category.comp_id _) ?_))
    show (if _ then (0 : Fin (Nat.succ d.1)) else z.down.1.2) = z.down.1.2
    split
    next h => exact (z.down.2 (by rwa [Category.comp_id] at h)).symm
    next h => rfl
  · intro a a' ha ha' e
    have e₁ : a.down.1.1 ≫ 𝟙 _ = a'.down.1.1 ≫ 𝟙 _ := congrArg (fun z => z.down.1.1) e
    have e₂ : (if (UnitPart.looped (i.val + 1) _).Mem (a.down.1.1 ≫ 𝟙 _) then
        (0 : Fin (Nat.succ d.1)) else a.down.1.2) =
      if (UnitPart.looped (i.val + 1) _).Mem (a'.down.1.1 ≫ 𝟙 _) then 0 else a'.down.1.2 :=
      congrArg (fun z => z.down.1.2) e
    rw [Category.comp_id, Category.comp_id] at e₁
    rw [Category.comp_id, Category.comp_id, ← e₁] at e₂
    refine ULift.ext _ _ (Subtype.ext (Prod.ext e₁ ?_))
    by_cases hL : (UnitPart.looped (i.val + 1) _).Mem a.down.1.1
    · obtain ⟨q, hq, b, hb⟩ := hL
      by_cases hout : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem a.down.1.1
      · exact (a.down.2 hout).trans (a'.down.2 (e₁ ▸ hout)).symm
      · refine absurd ?_ ha
        have hqi : q = i := by
          by_contra hne
          have hne' : q.val ≠ i.val := fun h => hne (Fin.ext h)
          exact hout (Or.inl ⟨q, by omega, b, hb⟩)
        subst hqi
        have hl : (morphismIndex n (q.val + 1) q).len = 1 := by
          rw [morphismIndex_of_lt (Nat.lt_succ_self q.val)]
        have h1 : ∀ x, ((a.down.1.1 q).toOrderHom x).val = 1 := fun x => by
          rw [hb x]
          have h₁ := b.isLt
          have h₂ : b.val ≠ 0 := fun h0 => hout (Or.inr fun y => (hb y).trans (Fin.ext h0))
          omega
        obtain ⟨ψ, hψ⟩ := exists_comp_targetHom q a.down.1.1 h1
        exact ⟨ULift.up ⟨(ψ, a.down.1.2), fun hh => a.down.2
          (hψ ▸ (outOfUnit_comp_targetHom q ψ).2 hh)⟩,
            ULift.ext _ _ (Subtype.ext (Prod.ext hψ rfl))⟩
    · rwa [if_neg hL, if_neg hL] at e₂

/-! ### The cell at the unit -/

/-- The cell all of whose faces go to the unit, read in the diagram corepresented by its
multi-index with no label. -/
def fullToCorep (c : Fin n → SimplexCategory) :
    pointedCellDiagram.{0} (UnitPart.full c) ⟶ corep (Index.mk 0 c) where
  app d :=
    { app := fun _ => ↾fun z => ((SegalGamma.unitHom d.1, z.down.1.1.op) : Index.mk 0 c ⟶ d)
      naturality := fun _ _ _ => rfl }
  naturality d d' f := by
    ext L z
    refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x : Fin 1 => ?_))) rfl
    rw [Subsingleton.elim x 0]
    exact (SegalGamma.unitHom d'.1).hom.map_point.trans
      (SegalGamma.unitHom d.1 ≫ f.1).hom.map_point.symm

/-- It is an isomorphism. -/
instance isIso_fullToCorep (c : Fin n → SimplexCategory) : IsIso (fullToCorep c) := by
  have : ∀ d, IsIso ((fullToCorep c).app d) := fun d => by
    have : ∀ L, IsIso (((fullToCorep c).app d).app L) := fun L => by
      refine (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun a => ?_⟩
      · exact ULift.ext _ _ (Subtype.ext (Prod.ext
          (congrArg (fun a : Index.mk 0 c ⟶ d => a.2.unop) e)
          ((x.down.2 trivial).trans (y.down.2 trivial).symm)))
      ·         exact ⟨ULift.up ⟨((show Index.mk 0 c ⟶ d from a).2.unop, 0), fun _ => rfl⟩,
          Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x : Fin 1 => by
            rw [Subsingleton.elim x 0]
            exact (SegalGamma.unitHom d.1).hom.map_point.trans
              (show Index.mk 0 c ⟶ d from a).1.hom.map_point.symm))) rfl⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The diagram corepresented by a multi-index with no label is locally the point. -/
theorem isLocal_toPoint_corep (c : Fin n → SimplexCategory) :
    IsLocal (toPoint (corep (Index.mk 0 c))) := by
  refine (isLocal_empty_corep c).of_comp_left ?_
  have : IsIso (Sub.lift ((Sub.empty (corep (Index.mk 0 c))).ι ≫ toPoint _) (Sub.empty (point n))
      fun z => z.2.elim) := Sub.isIso_of_isEmpty _ (fun _ _ => ⟨fun x => x.2⟩)
    fun _ _ => ⟨fun x => x.2⟩
  rw [← Sub.lift_ι ((Sub.empty (corep (Index.mk 0 c))).ι ≫ toPoint _) (Sub.empty (point n))
    fun z => z.2.elim]
  exact (isLocal_of_isIso _).comp (isLocal_empty_corep _)

/-- The cell all of whose faces go to the unit is locally the point. -/
theorem isLocal_toPoint_full (c : Fin n → SimplexCategory) :
    IsLocal (toPoint (pointedCellDiagram.{0} (UnitPart.full c))) := by
  rw [point_hom_ext (toPoint _) (fullToCorep c ≫ toPoint _)]
  exact (isLocal_of_isIso _).comp (isLocal_toPoint_corep c)

/-- Every target sees the cell all of whose faces go to the unit as the point. -/
theorem isEquivFor_toPoint_full {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsTarget C) (c : Fin n → SimplexCategory) :
    IsEquivFor C (toPoint (pointedCellDiagram.{0} (UnitPart.full c))) :=
  .of_isLocal (isLocal_toPoint_full c) hC

/-! ### Collapsed diagrams -/

variable {i : Fin n} {P Q X : Diagram n} {j : P ⟶ Q}
  {p : pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val)) ⟶ P}
  {q : pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))) ⟶ Q}

/-- The closed cell one level higher, in a diagram with its part collapsed, for maps of the closed
cell to the part and of the arrow out of the unit to the diagram. -/
def closedToCollapse (i : Fin n)
    {p : pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val)) ⟶ P}
    {q : pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))) ⟶ Q}
    (w : targetCells i ≫ q = p ≫ j) :
    pointedCellDiagram.{0} (UnitPart.looped (i.val + 1) (morphismIndex n (i.val + 1))) ⟶
      collapse j :=
  (isPushout_collapseArrow i).desc (toPoint _ ≫ pushout.inr j (toPoint P))
    (q ≫ pushout.inl j (toPoint P)) (by
      rw [reassoc_of% w, pushout.condition, ← Category.assoc, ← Category.assoc,
        point_hom_ext (collapseUnit i ≫ toPoint _) (p ≫ toPoint P)])

/-- On arrows out of the unit it is the given map. -/
theorem collapseArrow_closedToCollapse (w : targetCells i ≫ q = p ≫ j) :
    collapseArrow i ≫ closedToCollapse i w = q ≫ pushout.inl j (toPoint P) :=
  IsPushout.inr_desc _ _ _ _

/-- On the unit it is the point. -/
theorem collapseTarget_closedToCollapse (w : targetCells i ≫ q = p ≫ j) :
    collapseTarget i ≫ closedToCollapse i w = toPoint _ ≫ pushout.inr j (toPoint P) :=
  IsPushout.inl_desc _ _ _ _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Collapsing targets.**  Where a target sees closed cells and arrows out of the unit as a
diagram and its part, it sees the closed cell one level higher as the collapsed diagram. -/
theorem isEquivFor_closedToCollapse (hC : IsTarget C) [Mono j]
    (w : targetCells i ≫ q = p ≫ j) (hp : IsEquivFor C p) (hq : IsEquivFor C q) :
    IsEquivFor C (closedToCollapse i w) := by
  have hu := isEquivFor_toPoint_full hC (morphismIndex n i.val)
  have h₁ : IsCocartesianFor C (toPoint P) j (pushout.inr j (toPoint P))
      (pushout.inl j (toPoint P)) :=
    isCocartesianFor_of_isPushout hC (IsPushout.of_hasPushout j (toPoint P)).flip
  have e : p ≫ toPoint P = collapseUnit i ≫ toPoint _ := point_hom_ext _ _
  have h₂ : IsCocartesianFor C (collapseUnit i) (targetCells i)
      (toPoint _ ≫ pushout.inr j (toPoint P)) (q ≫ pushout.inl j (toPoint P)) := by
    refine (isCocartesianFor_iff_of_isEquivFor (α := p) (β := toPoint _) (ν := q) (δ := 𝟙 _)
      hp hu hq (.of_isLocal (isLocal_of_isIso _) hC) e.symm w (by simp) (by simp) ?_
      (pushout.condition).symm).2 h₁
    rw [reassoc_of% w, pushout.condition, ← Category.assoc, ← e, Category.assoc]
  exact (isCocartesianFor_iff_isEquivFor_gap hC (isPushout_collapseArrow i) (closedToCollapse i w)
    (collapseTarget_closedToCollapse w) (collapseArrow_closedToCollapse w)).1 h₂

/-- A map out of a collapsed diagram is seen as an equivalence exactly when the closed cell it
gives is. -/
theorem isEquivFor_comp_closedToCollapse_iff (hC : IsTarget C) [Mono j]
    (w : targetCells i ≫ q = p ≫ j) (hp : IsEquivFor C p) (hq : IsEquivFor C q)
    (f : collapse j ⟶ X) :
    IsEquivFor C (closedToCollapse i w ≫ f) ↔ IsEquivFor C f :=
  ⟨(isEquivFor_closedToCollapse hC w hp hq).of_comp_left,
    (isEquivFor_closedToCollapse hC w hp hq).comp⟩

end CobordismSingularities
