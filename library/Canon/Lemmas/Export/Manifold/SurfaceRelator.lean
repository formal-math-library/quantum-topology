import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases

/-!
# Letters of a surface relator

The product of commutators may be written on letters indexed by a sum of two copies of `Fin g` or
by pairs; a relabelling carries the one to the other and presentations along with them.

## Main results

* `Export.map_pairLetters_prod_commutator`: the relabelled product of commutators.
* `Export.presentation_relabel`: a presentation after relabelling the generators.
* `Export.exists_mulEquiv_of_presentation`: a presentation gives the presented group.
-/

open scoped commutatorElement

namespace Export

/-- The two letters of each handle, as a sum and as pairs. -/
def pairLetters (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (·, 0) (·, 1)
  invFun k := if k.2 = 0 then .inl k.1 else .inr k.1
  left_inv k := by cases k <;> simp
  right_inv := fun ⟨i, l⟩ => by fin_cases l <;> simp

/-- Relabelling carries the product of commutators to the product of commutators. -/
theorem map_pairLetters_prod_commutator (g : ℕ) :
    FreeGroup.map (pairLetters g)
        (List.ofFn fun i : Fin g => ⁅(FreeGroup.of (.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (.inr i)⁆).prod =
      (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, (0 : Fin 2)),
        FreeGroup.of (i, (1 : Fin 2))⁆).prod := by
  simp [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement, pairLetters]

/-- Generators with relations stay so after the letters are relabelled. -/
theorem presentation_relabel {α β G : Type*} [Group G] (e : α ≃ β) (v : β → G)
    {R : Set (FreeGroup α)} :
    (Function.Surjective (FreeGroup.lift (v ∘ e)) ↔ Function.Surjective (FreeGroup.lift v)) ∧
      ((FreeGroup.lift (v ∘ e)).ker = Subgroup.normalClosure R ↔
        (FreeGroup.lift v).ker = Subgroup.normalClosure (FreeGroup.map e '' R)) := by
  let E : FreeGroup α ≃* FreeGroup β := FreeGroup.freeGroupCongr e
  have hv : FreeGroup.lift (v ∘ e) = (FreeGroup.lift v).comp E.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun a => by simp [E]
  refine ⟨?_, ?_⟩
  · rw [hv, MonoidHom.coe_comp]
    exact ⟨Function.Surjective.of_comp, fun h => h.comp E.surjective⟩
  · rw [hv, ← MonoidHom.comap_ker, ← show E.toMonoidHom '' R = FreeGroup.map e '' R from rfl,
      ← Subgroup.map_normalClosure R E.toMonoidHom E.surjective]
    constructor
    · intro hk
      rw [← hk]
      exact (Subgroup.map_comap_eq_self_of_surjective (f := E.toMonoidHom) E.surjective _).symm
    · intro hk
      rw [hk]
      exact Subgroup.comap_map_eq_self_of_injective (f := E.toMonoidHom) E.injective _

/-- Generators with relations give an isomorphism from the presented group. -/
theorem exists_mulEquiv_of_presentation {α G : Type*} [Group G] {v : α → G}
    {R : Set (FreeGroup α)} (hs : Function.Surjective (FreeGroup.lift v))
    (hk : (FreeGroup.lift v).ker = Subgroup.normalClosure R) :
    ∃ e : PresentedGroup R ≃* G, ∀ a, e (PresentedGroup.of a) = v a :=
  ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs),
    fun a => show FreeGroup.lift v (FreeGroup.of a) = _ from FreeGroup.lift_apply_of⟩

end Export
