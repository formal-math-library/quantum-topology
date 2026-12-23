import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.FreeMonoidNerve

/-!
# Cells of loopings at the unit

The cells that the looped parts keep, and the unit as a point of a looping.

## Main results

* `CobordismSingularities.LoopFibres.not_looped_id`, `not_outOfUnit_id`: the cells are not sent
  to the unit.
* `CobordismSingularities.LoopFibres.unitLoop_evalAt`: the unit of a looping has the unit as value.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismSingularities.LoopFibres

open HigherCat

variable {n : ℕ}

/-- The unit of `⟨1⟩`. -/
abbrev unitHom : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.ofFun Fin.elim0

/-- Morphisms out of `⟨0⟩` are equal. -/
theorem hom_zero_ext {m : ℕ} (f g : @Quiver.Hom SegalGamma _ (0 : ℕ) m) : f = g :=
  SegalGamma.hom_ext fun j => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    exact f.hom.map_point.trans g.hom.map_point.symm

/-- The generator of a pointed cell whose identity does not go to the unit. -/
abbrev generator {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c)) :
    ((pointedCellDiagram.{u} B).obj (((1 : ℕ), op c) : SegalGamma × _)) _⦋0⦌ :=
  ULift.up ⟨(𝟙 c, (1 : Fin 2)), fun h => absurd h hB⟩

/-- A cell is not constant in a direction in which its index is `⦋1⦌`. -/
theorem not_const_id {c : Fin n → SimplexCategory} {i : Fin n} (h : c i = ⦋1⦌) :
    ¬ ∃ a, ∀ x, ((𝟙 c : c ⟶ c) i).toOrderHom x = a := by
  rintro ⟨a, ha⟩
  have h1 : 0 < (c i).len := by rw [h]; exact Nat.one_pos
  exact Fin.ne_of_val_ne (i := (0 : Fin ((c i).len + 1))) (j := ⟨1, Nat.succ_lt_succ h1⟩)
    zero_ne_one ((ha 0).trans (ha ⟨1, Nat.succ_lt_succ h1⟩).symm)

variable (i : Fin n)

/-- The map of a pointed cell onto the diagram of its multi-index at `⟨0⟩`. -/
def toUnitCell {c : Fin n → SimplexCategory} (B : UnitPart c) :
    pointedCell B ⋙ uliftFunctor.{u, 0} ⟶
      corepresented.{u} (((0 : ℕ), op c) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) where
  app X := ↾fun p => ULift.up (Prod.mkHom (SegalGamma.ofFun Fin.elim0) p.down.1.1.op)
  naturality X Y g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine ULift.ext _ _ (Prod.ext ?_ ?_)
    · exact hom_zero_ext _ _
    · rfl

/-- The unit as a closed `i`-morphism: the maps out of the cell that factor through `⟨0⟩`. -/
noncomputable def unitLoop (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (C.obj (0 : ℕ)).obj (op (morphismIndex n i.val)) ⟶ loopObjects i C :=
  (corepresented.universalElement.{u} (((0 : ℕ), op (morphismIndex n i.val)) :
      SegalGamma × _)).coherentNatSection (Functor.uncurry.obj C) ≫
    coherentNat.res (toUnitCell _) (Functor.uncurry.obj C)

/-- The identity does not go to the unit among the objects of a looping. -/
theorem not_looped_id : ¬ (UnitPart.looped i.val (morphismIndex n i.val)).Mem (𝟙 _) :=
  fun ⟨_, hd, hc⟩ => not_const_id (morphismIndex_of_lt hd) hc

/-- The identity of the next multi-index is not in the boundary of the looping. -/
theorem not_looped_succ_id :
    ¬ (UnitPart.looped i.val (morphismIndex n (i.val + 1))).Mem (𝟙 _) :=
  fun ⟨_, hd, hc⟩ => not_const_id (morphismIndex_of_lt (Nat.lt_succ_of_lt hd)) hc

/-- The identity does not go to the unit among the arrows out of the unit of a looping. -/
theorem not_outOfUnit_id :
    ¬ (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem (𝟙 _) := by
  rintro (h | h)
  · exact not_looped_succ_id i h
  · exact not_const_id (morphismIndex_of_lt (Nat.lt_succ_self _)) ⟨_, h⟩

/-- The value of the unit as a closed `i`-morphism is the unit. -/
theorem unitLoop_evalAt (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    unitLoop i C ≫ coherentNat.evalAt (((1 : ℕ), op (morphismIndex n i.val)) : SegalGamma × _)
        (generator _ (not_looped_id i)) =
      (C.map unitHom).app (op (morphismIndex n i.val)) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine (UniversalElement.coherentNatSection_evalAt_elem _ _ _).trans ?_
  show _ ≫ (C.obj (1 : ℕ)).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end CobordismSingularities.LoopFibres
