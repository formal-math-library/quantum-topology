import Canon.CobordismLow.Structured.Proofs.Local.FiniteSupport
import Canon.CobordismSingularities.LoopMorphisms
import Canon.CobordismSingularities.Proofs.Assembly.Cells
import Canon.CobordismSingularities.Proofs.Looping.Generator
import Canon.CobordismSingularities.Proofs.Looping.SmashPair

/-!
# Pointed cells and one step of looping

Let `c` be a multi-index, and extend a part of its cell to the arrows over it by the morphisms
that are constant in the new direction.  The pointed cell of the
extended part maps to the restriction along `deloopIndex` of the pointed cell of the part: a pair
`(φ, j)` goes to the tail of `φ` and the point of the smash product given by the step of the head
of `φ` and `j`.  This map is a cobase change of a map of corepresentable diagrams without labels,
so it is local.

## Main definitions

* `CobordismSingularities.Looping.extendPart B`: the extended part.
* `CobordismSingularities.Looping.shapeMap B`: the map of diagrams.

## Main results

* `CobordismSingularities.Looping.isLocal_shapeMap`, `isEquivFor_shapeMap`: every target sees it
  as an equivalence.
* `CobordismSingularities.Looping.shapeMap_app_top`: its value at the top element.
* `CobordismSingularities.Looping.extendPart_looped`,
  `CobordismSingularities.Looping.extendPart_outOfUnit`: the boundaries of the looped cells.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow Limits
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Looping

variable {N : ℕ} {c : Fin N → SimplexCategory}

/-- The multi-index with one more first entry `⦋1⦌`, the index of the arrows over `c`. -/
abbrev arrowOver (c : Fin N → SimplexCategory) : Fin (N + 1) → SimplexCategory :=
  (consFunctor N).obj (⦋1⦌, c)

/-- The entries of a map into the arrows over `c` after the first. -/
abbrev tailHom {l : Fin (N + 1) → SimplexCategory} (φ : l ⟶ arrowOver c) :
    (fun d => l d.succ) ⟶ c :=
  fun d => φ d.succ

/-- The extension of a part of the cell `c` to the arrows over it: the morphisms that are constant
in the new direction and those whose tail is in the part. -/
def extendPart (B : UnitPart c) : UnitPart (arrowOver c) :=
  ⟨fun _ φ => (∃ a, ∀ x, (φ 0).toOrderHom x = a) ∨ B.Mem (tailHom φ),
    fun _ _ w _ h => h.imp (fun ⟨a, ha⟩ => ⟨a, fun x => ha ((w 0).toOrderHom x)⟩)
      fun h => B.comp (fun d => w d.succ) h⟩

/-- Extending the boundary of the looped cells gives that of one more looped direction. -/
theorem extendPart_looped (i : ℕ) (c : Fin N → SimplexCategory) :
    extendPart (UnitPart.looped i c) = UnitPart.looped (i + 1) (arrowOver c) := by
  refine Subtype.ext (funext fun l => funext fun φ => propext ⟨?_, ?_⟩)
  · rintro (⟨a, ha⟩ | ⟨d, hd, h⟩)
    exacts [⟨0, i.succ_pos, a, ha⟩, ⟨d.succ, by simpa using hd, h⟩]
  · rintro ⟨d, hd, h⟩
    induction d using Fin.cases with
    | zero => exact Or.inl h
    | succ d => exact Or.inr ⟨d, by simpa using hd, h⟩

/-- Extending the boundary and start of the arrows out of the unit gives that of one more looped
direction. -/
theorem extendPart_outOfUnit (i : Fin N) (c : Fin N → SimplexCategory) :
    extendPart (UnitPart.outOfUnit i c) = UnitPart.outOfUnit i.succ (arrowOver c) := by
  refine Subtype.ext (funext fun l => funext fun φ => propext ?_)
  have h : (extendPart (UnitPart.looped i.val c)).Mem φ ↔
      (UnitPart.looped i.succ.val (arrowOver c)).Mem φ := by
    rw [extendPart_looped, Fin.val_succ]
  exact or_assoc.symm.trans (or_congr h Iff.rfl)

/-- The identity of the arrows is not in the extension when that of the cell is not in the part. -/
theorem not_extendPart_id {B : UnitPart c} (h : ¬ B.Mem (𝟙 c)) :
    ¬ (extendPart B).Mem (𝟙 (arrowOver c)) :=
  fun h' => h'.elim (fun ⟨a, ha⟩ => by
    have e : (0 : Fin 2) = (1 : Fin 2) := (ha (0 : Fin 2)).trans (ha (1 : Fin 2)).symm
    exact absurd e (by decide)) h

/-- The morphisms with one more looped direction have the index of the arrows over the others. -/
theorem morphismIndex_succ (n k : ℕ) :
    morphismIndex (n + 1) (k + 1) = arrowOver (morphismIndex n k) :=
  funext fun d => d.cases rfl fun d => by simp [morphismIndex, arrowOver, consFunctor]

/-- The entry in the new direction of a map into the arrows over `c`, as a map to two points. -/
abbrev headMap {l : Fin (N + 1) → SimplexCategory} (φ : l ⟶ arrowOver c) :
    Fin ((l 0).len + 1) →o Fin 2 :=
  (φ 0).toOrderHom

/-- The point of the smash product given by the step of the head of a morphism and a label. -/
def stepPoint {l : Fin (N + 1) → SimplexCategory} {m : ℕ} (φ : l ⟶ arrowOver c)
    (j : Fin (m + 1)) : Fin ((l 0).len * m + 1) :=
  smashPoint (cutIndex (headMap φ) 1) j

/-- The step of a head constant in the direction `0` is the base point. -/
theorem stepPoint_of_forall_eq {l : Fin (N + 1) → SimplexCategory} {m : ℕ} {φ : l ⟶ arrowOver c}
    (h : ∃ a, ∀ x, (φ 0).toOrderHom x = a) (j : Fin (m + 1)) : stepPoint φ j = 0 := by
  obtain ⟨a, ha⟩ := h
  rw [stepPoint, cutIndex_of_forall_eq (headMap φ) a ha, smashPoint_zero_left]

/-- The functor of indices acts on the points given by steps and labels by composition and the
action on labels. -/
theorem deloopIndex_map_stepPoint {X Y : Local.Index (N + 1)} (f : X ⟶ Y) (φ : X.2.unop ⟶
    arrowOver c)
    (j : Fin (Nat.succ X.1)) :
    ((deloopIndex N).map f).1.hom.toFun (stepPoint φ j) =
      stepPoint (f.2.unop ≫ φ) (f.1.hom.toFun j) := by
  let w := SegalGamma.ofSimplex.map (f.2.unop 0).op
  show (SegalGamma.smash.map (X := (((X.2.unop 0).len : ℕ), (Y.1 : ℕ)))
      (Y := (((Y.2.unop 0).len : ℕ), (Y.1 : ℕ))) (w, 𝟙 _)).hom.toFun
        ((SegalGamma.smash.map (X := (((X.2.unop 0).len : ℕ), (X.1 : ℕ)))
          (Y := (((X.2.unop 0).len : ℕ), (Y.1 : ℕ))) (𝟙 _, f.1)).hom.toFun (stepPoint φ j)) =
      smashPoint (cutIndex ((headMap φ).comp (f.2.unop 0).toOrderHom) 1) (f.1.hom.toFun j)
  refine (congrArg _ (smash_map_smashPoint _ f.1 _ j)).trans
    ((smash_map_smashPoint w _ _ _).trans ?_)
  rw [cutIndex_comp]
  rfl

open scoped Classical in
/-- The map of pointed cells of one step of looping, as a map of diagrams of sets. -/
def shapeNat (B : UnitPart c) :
    pointedCell (extendPart B) ⟶ deloopIndex N ⋙ pointedCell B where
  app X := ↾fun p => ⟨(tailHom p.1.1, stepPoint p.1.1 p.1.2), fun h =>
    (congrArg (stepPoint p.1.1) (p.2 (Or.inr h))).trans (smashPoint_zero_right _)⟩
  naturality X Y f := by
    ext ⟨⟨φ, j⟩, hj⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    show stepPoint (f.2.unop ≫ φ)
        (if (extendPart B).Mem (f.2.unop ≫ φ) then (0 : Fin (Nat.succ Y.1)) else f.1.hom.toFun j) =
      if B.Mem (tailHom (f.2.unop ≫ φ)) then 0
        else ((deloopIndex N).map f).1.hom.toFun (stepPoint φ j)
    split_ifs with h h' h'
    · exact smashPoint_zero_right _
    · rw [deloopIndex_map_stepPoint]
      exact (smashPoint_zero_right _).trans (stepPoint_of_forall_eq (h.resolve_right h') _).symm
    · exact absurd (Or.inr h') h
    · exact (deloopIndex_map_stepPoint f φ j).symm

/-- The map of pointed cells of one step of looping. -/
def shapeMap (B : UnitPart c) :
    pointedCellDiagram.{0} (extendPart B) ⟶ deloopIndex N ⋙ pointedCellDiagram.{0} B :=
  Functor.whiskerRight (shapeNat B) (uliftFunctor.{0, 0} ⋙ SimplicialObject.const Type)

section Local

/-- A map of corepresentable diagrams without labels is local. -/
theorem isLocal_corepMap_zero {k k' : Fin N → SimplexCategory}
    (f : Local.Index.mk 0 k ⟶ Local.Index.mk 0 k') : Local.IsLocal (Local.corepMap f) := by
  refine (Local.isLocal_empty_corep k').of_comp_left ?_
  let e := Local.Sub.lift ((Local.Sub.empty (Local.corep (Local.Index.mk 0 k'))).ι ≫
    Local.corepMap f) (Local.Sub.empty (Local.corep (Local.Index.mk 0 k))) fun z => z.2.elim
  have : IsIso e := Local.Sub.isIso_of_isEmpty e (fun _ _ => ⟨fun z => z.2⟩)
    fun _ _ => ⟨fun z => z.2⟩
  rw [← Local.Sub.lift_ι ((Local.Sub.empty (Local.corep (Local.Index.mk 0 k'))).ι ≫
    Local.corepMap f) (Local.Sub.empty (Local.corep (Local.Index.mk 0 k))) fun z => z.2.elim]
  exact (Local.isLocal_of_isIso e).comp (Local.isLocal_empty_corep k)

variable (B : UnitPart c)

/-- The cell `c` with one more first entry `⦋0⦌`. -/
abbrev flatIndex (c : Fin N → SimplexCategory) : Fin (N + 1) → SimplexCategory :=
  (consFunctor N).obj (⦋0⦌, c)

/-- The projection to the cell with `0` in the direction `0`. -/
def flatten (c : Fin N → SimplexCategory) : arrowOver c ⟶ flatIndex c :=
  (consFunctor N).map (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 c))

/-- The part of a pointed cell at the base point. -/
def basePart {n : ℕ} {k : Fin n → SimplexCategory} (B : UnitPart k) :
    Local.corep (Local.Index.mk 0 k) ⟶ pointedCellDiagram.{0} B :=
  Functor.whiskerRight
    ({ app := fun X => ↾fun a => ULift.up ⟨(a.2.unop, 0), fun _ => rfl⟩
       naturality := fun X Y f => by
        ext a
        refine congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))
        classical
        exact (ite_eq_left_iff.2 fun _ => f.1.hom.map_point).symm } :
      coyoneda.obj (op (Local.Index.mk 0 k)) ⟶ pointedCell B ⋙ uliftFunctor.{0, 0})
    (SimplicialObject.const Type)

/-- The part of the looped pointed cell at the base point. -/
def baseTail : Local.corep (Local.Index.mk 0 (flatIndex c)) ⟶
    deloopIndex N ⋙ pointedCellDiagram.{0} B :=
  Functor.whiskerRight
    ({ app := fun X => ↾fun a => ULift.up ⟨(fun d => a.2.unop d.succ, 0), fun _ => rfl⟩
       naturality := fun X Y f => by
        ext a
        refine congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))
        classical
        exact (ite_eq_left_iff.2 fun _ => ((deloopIndex N).map f).1.hom.map_point).symm } :
      coyoneda.obj (op (Local.Index.mk 0 (flatIndex c))) ⟶
        deloopIndex N ⋙ pointedCell B ⋙ uliftFunctor.{0, 0})
    (SimplicialObject.const Type)

/-- Maps of indices out of an index without labels agree when the maps of multi-indices do. -/
theorem index_zero_hom_ext {n : ℕ} {k : Fin n → SimplexCategory} {d : Local.Index n}
    {a b : Local.Index.mk 0 k ⟶ d} (h : a.2.unop = b.2.unop) : a = b :=
  Prod.ext (SegalGamma.hom_ext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    exact a.1.hom.map_point.trans b.1.hom.map_point.symm) (Quiver.Hom.unop_inj h)

/-- The looped pointed cell is the cobase change of the flattening of the base part. -/
theorem isPushout_shapeMap :
    IsPushout (Local.corepMap ((𝟙 _, (flatten c).op) :
        Local.Index.mk 0 (flatIndex c) ⟶ Local.Index.mk 0 (arrowOver c)))
      (basePart (extendPart B)) (baseTail B) (shapeMap B) := by
  refine Local.Sub.isPushout_of_app ?_ fun X l => ?_
  · ext X l a
    exact congrArg ULift.up (Subtype.ext (Prod.ext (funext fun d =>
      Category.comp_id (a.2.unop d.succ))
      (smashPoint_zero_right _).symm))
  have : Mono (((baseTail B).app X).app l) := (mono_iff_injective _).2 fun a a' e => by
    refine index_zero_hom_ext (funext fun d => ?_)
    induction d using Fin.cases with
    | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
    | succ d => exact congrFun (congrArg (fun q => q.down.1.1) e) d
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨?_, ?_, ?_⟩) (Set.eq_univ_of_forall ?_) ?_
  · ext a
    exact congrArg ULift.up (Subtype.ext (Prod.ext (funext fun d =>
      Category.comp_id (a.2.unop d.succ))
      (smashPoint_zero_right _).symm))
  · intro a a' e
    exact index_zero_hom_ext (congrArg (fun q => q.down.1.1) e.2)
  · rintro r ⟨⟨⟨φ, j⟩, hj⟩⟩ e
    have et := congrArg (fun q => q.down.1.1) e
    have ex : (0 : Fin _) = stepPoint φ j := congrArg (fun q => q.down.1.2) e
    have h0 : j = 0 := (smashPoint_eq_zero_iff.1 ex.symm).elim
      (fun h => hj (Or.inl (exists_forall_eq_of_cutIndex_eq_zero _ h))) id
    refine ⟨(SegalGamma.unitHom _, φ.op), index_zero_hom_ext (funext fun d => ?_),
      congrArg ULift.up (Subtype.ext (Prod.ext rfl h0.symm))⟩
    induction d using Fin.cases with
    | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
    | succ d => exact (Category.comp_id _).trans (congrFun et d).symm
  · rintro ⟨⟨⟨ψ, x⟩, hx⟩⟩
    by_cases h0 : x = 0
    · let φ : X.2.unop ⟶ flatIndex c := fun d => Fin.cases
        (motive := fun d => X.2.unop d ⟶ flatIndex c d)
        (SimplexCategory.const _ ⦋0⦌ 0) (fun d => ψ d) d
      exact Or.inl ⟨(SegalGamma.unitHom _, φ.op),
        congrArg ULift.up (Subtype.ext (Prod.ext rfl h0.symm))⟩
    · obtain ⟨g, j, rfl⟩ := smashPoint_surjective (a := (X.2.unop 0).len) (b := X.1) x
      obtain ⟨f, hf⟩ := exists_cutIndex_eq g
      let φ : X.2.unop ⟶ arrowOver c :=
        fun d => Fin.cases (motive := fun d => X.2.unop d ⟶ arrowOver c d)
        (SimplexCategory.Hom.mk f) (fun d => ψ d) d
      have hj : (extendPart B).Mem φ → j = 0 := by
        rintro (⟨a, ha⟩ | h)
        · exact absurd ((congrArg (smashPoint · j) hf.symm).trans
            (stepPoint_of_forall_eq (φ := φ) ⟨a, ha⟩ j)) h0
        · exact absurd (hx h) h0
      exact Or.inr ⟨ULift.up ⟨(φ, j), hj⟩,
        congrArg ULift.up (Subtype.ext (Prod.ext rfl (congrArg (smashPoint · j) hf)))⟩
  · rintro ⟨⟨⟨φ, j⟩, hj⟩⟩ ⟨⟨⟨φ', j'⟩, hj'⟩⟩ hy hy' e
    have ne : ∀ {φ : X.2.unop ⟶ arrowOver c} {j : Fin (Nat.succ X.1)}
        {hj : (extendPart B).Mem φ → j = 0},
        (ULift.up ⟨(φ, j), hj⟩ : ULift _) ∉ Set.range (((basePart (extendPart B)).app X).app l) →
          stepPoint φ j ≠ 0 := fun {φ j hj} hy h => hy ⟨(SegalGamma.unitHom _, φ.op),
      congrArg ULift.up (Subtype.ext (Prod.ext rfl ((smashPoint_eq_zero_iff.1 h).elim
        (fun h => hj (Or.inl (exists_forall_eq_of_cutIndex_eq_zero _ h))) id).symm))⟩
    have et : tailHom φ = tailHom φ' := congrArg (fun q => q.down.1.1) e
    have ex : stepPoint φ j = stepPoint φ' j' := congrArg (fun q => q.down.1.2) e
    obtain ⟨eg, ej⟩ := smashPoint_injective ex (ne hy)
    have eh := toOrderHom_eq_of_gap eg fun h => ne hy ((congrArg (smashPoint · j)
      h).trans (smashPoint_zero_left _))
    refine congrArg ULift.up (Subtype.ext (Prod.ext (funext fun d => ?_) ej))
    induction d using Fin.cases with
    | zero => exact eh
    | succ d => exact congrFun et d

/-- One step of looping is local on pointed cells. -/
theorem isLocal_shapeMap : Local.IsLocal (shapeMap B) := by
  have : Mono (basePart (extendPart B)) := by
    have : ∀ X, Mono ((basePart (extendPart B)).app X) := fun X => by
      have : ∀ l, Mono (((basePart (extendPart B)).app X).app l) := fun l =>
        (mono_iff_injective _).2 fun a a' e =>
          index_zero_hom_ext (congrArg (fun q => q.down.1.1) e)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  exact Local.isLocal_desc_of_isPushout (isPushout_shapeMap B) (isLocal_corepMap_zero _)

/-- Every target sees one step of looping of pointed cells as an equivalence. -/
theorem isEquivFor_shapeMap {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)}
    (hC : Local.IsTarget C) : IsEquivFor C (shapeMap B) :=
  .of_isLocal (isLocal_shapeMap B) hC

end Local

/-- The map of pointed cells takes the top element to the cell of the generator at the top
element. -/
theorem shapeMap_app_top (B : UnitPart c) :
    ((shapeMap B).app (arrowAt c)).app (op ⦋0⦌) (extendPart B).top =
      ((pointedCellDiagram.{0} B).map (cellArrow c)).app (op ⦋0⦌) B.top := by
  classical
  refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.comp_id _).symm ?_))
  show stepPoint (𝟙 (arrowOver c))
      (if (extendPart B).Mem (𝟙 (arrowOver c)) then (0 : Fin 2) else 1) =
    if B.Mem ((cellArrow c).2.unop ≫ 𝟙 c) then 0
      else (cellArrow c).1.hom.toFun (if B.Mem (𝟙 c) then 0 else 1)
  rw [Category.comp_id]
  by_cases h : B.Mem (𝟙 c)
  · refine ((congrArg (stepPoint _) (if_pos (Or.inr h))).trans
      (smashPoint_zero_right _)).trans (if_pos h).symm
  refine (congrArg (stepPoint _) (if_neg (not_extendPart_id h))).trans
    (Eq.trans ?_ ((if_neg h).trans (congrArg (cellArrow c).1.hom.toFun (if_neg h))).symm)
  have h₁ := congrArg (fun t : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) =>
    (t.hom.toFun (1 : Fin 2)).val) (SegalGamma.oneSmashRightIso.inv_hom_id_app (1 : ℕ))
  refine Fin.ext ((show (stepPoint (𝟙 (arrowOver c)) (1 : Fin 2)).val = 1 from ?_).trans
    ((SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val 1 _).symm.trans h₁).symm)
  show (smashPoint (cutIndex (OrderHom.id (α := Fin 2)) 1) (1 : Fin 2)).val = 1
  decide

end CobordismSingularities.Looping

end
