import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.CobordismSingularities.LoopingLink

/-!
# The arrows out of the unit as a homotopy fibre of the source map

A pointed cell of an arrow out of the unit is that of an arrow of the looping glued along its
source to the diagram of the source at `⟨0⟩`.  So coherent maps out of it are the homotopy fibre
product of the source map of the arrows of the looping with the maps at `⟨0⟩`.

## Main results

* `CobordismSingularities.LoopingSource.isWeakEquivalence_toSourceFibre`: the comparison with
  that homotopy fibre product is a weak equivalence.
* `CobordismSingularities.LoopingSource.isWeakEquivalence_toUnit_zeroObjects`: the maps at `⟨0⟩`
  form a contractible space when `C⟨0⟩` is contractible.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat
open CobordismSingularities.LoopFibres (toUnitCell hom_zero_ext)
open CobordismSingularities.LoopingLink (Ix cellSet val_eqToHom)

noncomputable section

namespace CobordismSingularities.LoopingSource

variable {n : ℕ} (i : Fin n)

/-- The multi-index of the 1-morphisms of the looping. -/
abbrev loopArrowIndex : Fin (n - i.val) → SimplexCategory :=
  morphismIndex (n - i.val) 1

/-- The inclusion of the source of a 1-morphism of the looping. -/
abbrev loopSource : zeroIndex (n - i.val) ⟶ loopArrowIndex i :=
  fun _ => SimplexCategory.const ⦋0⦌ _ 0

/-- The cell of the objects of the looping. -/
abbrev objectCell : Fin n → SimplexCategory := loopCell i.val (zeroIndex (n - i.val))

/-- The cell of the 1-morphisms of the looping. -/
abbrev arrowCell : Fin n → SimplexCategory := loopCell i.val (loopArrowIndex i)

/-- The inclusion of the cell of the objects as the source. -/
abbrev sourceCellHom : objectCell i ⟶ arrowCell i := loopCellHom i.val (loopSource i)

/-- The cell of the objects has one vertex in each direction that is not looped. -/
theorem val_objectCell {d : Fin n} (h : ¬ d.val < i.val)
    (x : Fin ((objectCell i d).len + 1)) : x.val = 0 := by
  have e : objectCell i d = ⦋0⦌ := dif_neg h
  exact Nat.lt_one_iff.1 (lt_of_lt_of_eq x.isLt (congrArg (fun t : SimplexCategory => t.len + 1) e))

/-- Away from the direction `i` the cells of the objects and the arrows have the same entries. -/
theorem objectCell_eq {d : Fin n} (hd : d ≠ i) : objectCell i d = arrowCell i d := by
  show loopCell i.val _ d = loopCell i.val _ d
  unfold loopCell
  split
  next h => rfl
  next h =>
    have hne : d.val ≠ i.val := fun e => hd (Fin.ext e)
    exact (morphismIndex_of_le (show 1 ≤ d.val - i.val by omega)).symm

/-- Away from the direction `i` the source keeps the vertices. -/
theorem val_sourceCellHom_ne {d : Fin n} (hd : d ≠ i) (x) :
    ((sourceCellHom i d).toOrderHom x).val = x.val := by
  by_cases h : d.val < i.val
  · show ((loopCellHom i.val (loopSource i) d).toOrderHom x).val = x.val
    rw [loopCellHom, dif_pos h]
    exact val_eqToHom _ x
  · have hne : d.val ≠ i.val := fun e => hd (Fin.ext e)
    have hy := ((sourceCellHom i d).toOrderHom x).isLt
    have e : arrowCell i d = ⦋0⦌ :=
      (dif_neg h).trans (morphismIndex_of_le (show 1 ≤ d.val - i.val by omega))
    have e' := congrArg (fun t : SimplexCategory => t.len + 1) e
    have hx := val_objectCell i h x
    change (arrowCell i d).len + 1 = 0 + 1 at e'
    omega

/-- In the direction `i` the source is the vertex `0`. -/
theorem val_sourceCellHom_self (x) : ((sourceCellHom i i).toOrderHom x).val = 0 := by
  show ((loopCellHom i.val (loopSource i) i).toOrderHom x).val = 0
  rw [loopCellHom, dif_neg (lt_irrefl _)]
  exact (val_eqToHom _ _).trans rfl

/-- A morphism with start `0` in the direction `i` passes through the source. -/
theorem exists_eq_comp_sourceCellHom {l : Fin n → SimplexCategory} (φ : l ⟶ arrowCell i)
    (hφ : ∀ x, (φ i).toOrderHom x = 0) :
    ∃ ψ : l ⟶ objectCell i, ψ ≫ sourceCellHom i = φ := by
  refine ⟨fun d => if hd : d = i then SimplexCategory.const _ _ 0
    else φ d ≫ eqToHom (objectCell_eq i hd).symm, funext fun d => ?_⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  show ((sourceCellHom i d).toOrderHom _).val = _
  by_cases hd : d = i
  · subst hd
    exact (val_sourceCellHom_self d _).trans (congrArg Fin.val (hφ x)).symm
  · rw [val_sourceCellHom_ne i hd]
    simp only [dif_neg hd]
    exact val_eqToHom _ _

/-- The source is a monomorphism. -/
theorem sourceCellHom_cancel {l : Fin n → SimplexCategory} {ψ ψ' : l ⟶ objectCell i}
    (e : ψ ≫ sourceCellHom i = ψ' ≫ sourceCellHom i) : ψ = ψ' := by
  funext d
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  by_cases hd : d = i
  · subst hd
    exact (val_objectCell d (lt_irrefl _) _).trans (val_objectCell d (lt_irrefl _) _).symm
  · have := congrArg (fun t : l ⟶ arrowCell i => ((t d).toOrderHom x).val) e
    exact (val_sourceCellHom_ne i hd _).symm.trans (this.trans (val_sourceCellHom_ne i hd _))

/-- The part of an arrow out of the unit on its cell. -/
abbrev arrowPart : UnitPart (arrowCell i) := UnitPart.outOfUnit i (arrowCell i)

/-- What passes through the source goes to the unit. -/
theorem arrowPart_sourceCellHom {l : Fin n → SimplexCategory} (ψ : l ⟶ objectCell i) :
    (arrowPart i).Mem (ψ ≫ sourceCellHom i) :=
  Or.inr fun _ => Fin.ext (val_sourceCellHom_self i _)

open scoped Classical in
/-- The cell of an arrow onto that of an arrow out of the unit. -/
def glue : cellSet.{u} (UnitPart.looped i.val (arrowCell i)) ⟶ cellSet.{u} (arrowPart i) where
  app X := ↾fun p => ULift.up ⟨(p.down.1.1,
    if (arrowPart i).Mem p.down.1.1 then 0 else p.down.1.2), fun hp => if_pos hp⟩
  naturality X Y f := by
    ext p
    obtain ⟨⟨⟨φ, j⟩, hj⟩⟩ := p
    refine congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))
    show (if (arrowPart i).Mem (f.2.unop ≫ φ) then (0 : Fin (Nat.succ Y.1))
        else if (UnitPart.looped i.val (arrowCell i)).Mem (f.2.unop ≫ φ) then 0
          else f.1.hom.toFun j) =
      if (arrowPart i).Mem (f.2.unop ≫ φ) then 0
        else f.1.hom.toFun (if (arrowPart i).Mem φ then 0 else j)
    split_ifs with h₁ h₂ h₃ <;> try rfl
    all_goals first
      | exact absurd (Or.inl h₂) h₁
      | exact absurd ((arrowPart i).comp f.2.unop ‹_›) h₁

/-- The source at `⟨0⟩` into the cell of an arrow out of the unit. -/
def unitStart : corepresented.{u} (((0 : ℕ), op (objectCell i)) : Ix n) ⟶
    cellSet.{u} (arrowPart i) where
  app X := ↾fun p => ULift.up ⟨(p.down.2.unop ≫ sourceCellHom i, 0), fun _ => rfl⟩
  naturality X Y f := by
    ext p
    refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_))
    classical
    exact (ite_eq_left_iff.2 fun _ => f.1.hom.map_point).symm

/-- The source of the cell of an arrow. -/
abbrev sourceCell : cellSet.{u} (UnitPart.looped i.val (objectCell i)) ⟶
    cellSet.{u} (UnitPart.looped i.val (arrowCell i)) :=
  Functor.whiskerRight (pointedCellMap (sourceCellHom i)
    (looped_comp_loopCellHom i.val (loopSource i))) uliftFunctor.{u, 0}

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The maps at `⟨0⟩` out of the cell of the objects. -/
abbrev zeroObjects : SSet.{u} :=
  coherentNat (corepresented.{u} (((0 : ℕ), op (objectCell i)) : Ix n) ⋙ discrete)
    (LoopingLink.diagram C)

/-- The maps at `⟨0⟩` as closed cells. -/
abbrev zeroToObjects : zeroObjects i C ⟶
    coherentNat (pointedCellDiagram.{u} (UnitPart.looped i.val (objectCell i)))
      (LoopingLink.diagram C) :=
  coherentNat.res (toUnitCell (UnitPart.looped i.val (objectCell i))) (LoopingLink.diagram C)

/-- An arrow out of the unit is an arrow of the looping and a map at `⟨0⟩` with its source. -/
theorem isPullback_arrowPart :
    IsPullback (coherentNat.res (glue.{u} i) (LoopingLink.diagram C))
      (coherentNat.res (unitStart.{u} i) (LoopingLink.diagram C))
      (coherentNat.res (sourceCell.{u} i) (LoopingLink.diagram C)) (zeroToObjects i C) := by
  classical
  have w : sourceCell.{u} i ≫ glue i = toUnitCell _ ≫ unitStart i := by
    ext X p
    exact congrArg ULift.up (Subtype.ext (Prod.ext rfl
      (if_pos (arrowPart_sourceCellHom i p.down.1.1))))
  refine coherentNat.isPullback_precomp_of_glued (G := LoopingLink.diagram C) _ _ _ _ w ?_ ?_ ?_
  · intro X q
    obtain ⟨⟨⟨φ, j⟩, hj⟩⟩ := q
    refine ⟨ULift.up ⟨(φ, j), fun hb => hj (Or.inl hb)⟩, ?_⟩
    exact congrArg ULift.up
      (Subtype.ext (Prod.ext rfl (ite_eq_right_iff.2 fun hb => (hj hb).symm)))
  · intro X q
    exact ⟨ULift.up ⟨(q.down.2.unop, 0), fun _ => rfl⟩,
      ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl)⟩
  · rintro X ⟨⟨⟨φ, j⟩, hj⟩⟩ ⟨⟨⟨φ', j'⟩, hj'⟩⟩ e
    obtain rfl : φ = φ' := congrArg (fun t => t.down.1.1) e
    have ej : (if (arrowPart i).Mem φ then 0 else j) = if (arrowPart i).Mem φ then 0 else j' :=
      congrArg (fun t => t.down.1.2) e
    by_cases hB : (arrowPart i).Mem φ
    · by_cases hb : (UnitPart.looped i.val (arrowCell i)).Mem φ
      · exact Or.inl (congrArg ULift.up (Subtype.ext (Prod.ext rfl ((hj hb).trans (hj' hb).symm))))
      · obtain ⟨ψ, rfl⟩ := exists_eq_comp_sourceCellHom i φ (hB.resolve_left hb)
        have hk : ∀ k : Fin (Nat.succ X.1),
            ¬ (UnitPart.looped i.val (objectCell i)).Mem ψ ∨ k = 0 :=
          fun _ => Or.inl fun h => hb ((looped_comp_loopCellHom i.val (loopSource i) ψ).2 h)
        exact Or.inr ⟨ULift.up ⟨(ψ, j), fun h => (hk j).resolve_left (not_not.2 h)⟩,
          ULift.up ⟨(ψ, j'), fun h => (hk j').resolve_left (not_not.2 h)⟩, rfl, rfl,
          ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl)⟩
    · rw [if_neg hB, if_neg hB] at ej
      exact Or.inl (congrArg ULift.up (Subtype.ext (Prod.ext rfl ej)))

/-- The source map of the arrows of the looping is a Kan fibration. -/
theorem fibration_res_sourceCell (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) :
    Fibration (coherentNat.res (sourceCell.{u} i) (LoopingLink.diagram C)) := by
  have hα : ∀ X, Function.Injective ((sourceCell.{u} i).app X) := fun X p q e =>
    ULift.ext _ _ (Subtype.ext (Prod.ext
      (sourceCellHom_cancel i (congrArg (fun t => t.down.1.1) e))
      (congrArg (fun t => t.down.1.2) e)))
  have := coherentNat.mono_whiskerRight_discrete (sourceCell.{u} i) hα
  exact coherentNat.fibration_precomp_of_mono _ fun d => kC d.1 d.2

/-- The cell of an arrow out of the unit is the arrow cell of the looping. -/
theorem morphismIndex_eq_arrowCell : morphismIndex n (i.val + 1) = arrowCell i := by
  funext d
  show _ = loopCell i.val _ d
  unfold loopCell
  split
  next h => exact morphismIndex_of_lt (by omega)
  next h =>
    by_cases h' : d.val = i.val
    · exact (morphismIndex_of_lt (by omega)).trans
        (morphismIndex_of_lt (show d.val - i.val < 1 by omega)).symm
    · exact (morphismIndex_of_le (by omega)).trans
        (morphismIndex_of_le (show 1 ≤ d.val - i.val by omega)).symm

/-- From the arrows out of the unit to the homotopy fibre product of the source map of the arrows
of the looping with the maps at `⟨0⟩`. -/
def toSourceFibre : loopUnitArrows i C ⟶
    hoPullback (coherentNat.res (sourceCell.{u} i) (LoopingLink.diagram C)) (zeroToObjects i C) :=
  eqToHom (congrArg (fun c => coherentNat (pointedCellDiagram.{u} (UnitPart.outOfUnit i c))
    (LoopingLink.diagram C)) (morphismIndex_eq_arrowCell i)) ≫
    hoPullback.lift (isPullback_arrowPart i C).w

/-- **The arrows out of the unit are that homotopy fibre product.** -/
theorem isWeakEquivalence_toSourceFibre (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) :
    HigherCat.IsWeakEquivalence (toSourceFibre i C) := by
  have := fibration_res_sourceCell i C kC
  have e : ∀ {X Y : SSet.{u}} (h : X = Y), HigherCat.IsWeakEquivalence (eqToHom h) := by
    rintro X _ rfl
    exact isWeakEquivalence_of_isIso (𝟙 X)
  exact (e _).comp
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_arrowPart i C))

/-- The maps at `⟨0⟩` form a contractible space when `C⟨0⟩` is contractible. -/
theorem isWeakEquivalence_toUnit_zeroObjects
    (cC : ∀ K, HigherCat.IsWeakEquivalence (toUnit ((C.obj (0 : ℕ)).obj K))) :
    HigherCat.IsWeakEquivalence (toUnit (zeroObjects i C)) := by
  refine IsWeakEquivalence.of_comp_left
    (cobar.isWeakEquivalence_unit_app (LoopingLink.diagram C)
      (((0 : ℕ), op (objectCell i)) : Ix n)) ?_
  have h : (cobar.unit (LoopingLink.diagram C)).app (((0 : ℕ), op (objectCell i)) : Ix n) ≫
      toUnit (zeroObjects i C) = toUnit _ := comp_toUnit _
  exact h ▸ cC _

end CobordismSingularities.LoopingSource
