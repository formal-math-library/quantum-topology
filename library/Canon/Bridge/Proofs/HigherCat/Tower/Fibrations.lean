import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Towers of Kan fibrations

A tower of Kan fibrations of Kan complexes is injectively fibrant, extensions being lifted stage
by stage, so coherent transformations into it are computed by strict ones.

## Main results

* `Canon.isInjectivelyFibrant_of_fibrations`
* `HigherCat.Bridge.isWeakEquivalence_postcomp_unit`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

/-- A tower of Kan fibrations on a Kan complex is injectively fibrant. -/
theorem isInjectivelyFibrant_of_fibrations {Y : ℕᵒᵖ ⥤ SSet.{u}}
    (hY : ∀ m, SSet.KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op)) :
    IsInjectivelyFibrant Y := by
  intro A B i _ hi u
  have hbase : ∃ v : B.obj (op 0) ⟶ Y.obj (op 0), i.app _ ≫ v = u.app _ := by
    have := hY (op 0)
    exact exists_extension_of_isWeakEquivalence _ (hi _) _
  have hstep : ∀ (m : ℕ) (v : {v : B.obj (op m) ⟶ Y.obj (op m) // i.app _ ≫ v = u.app _}),
      ∃ v' : {v : B.obj (op (m + 1)) ⟶ Y.obj (op (m + 1)) // i.app _ ≫ v = u.app _},
        v'.1 ≫ Y.map (homOfLE (Nat.le_succ m)).op = B.map (homOfLE (Nat.le_succ m)).op ≫ v.1 := by
    rintro m ⟨v, hv⟩
    have := hY (op m)
    have := hp m
    have := hY (op (m + 1))
    obtain ⟨l, hl, hl'⟩ := exists_lift_of_isWeakEquivalence (Y.map (homOfLE (Nat.le_succ m)).op)
      (i.app (op (m + 1))) (hi _) (u.app _) (B.map (homOfLE (Nat.le_succ m)).op ≫ v)
      (by rw [← u.naturality, ← i.naturality_assoc, hv])
    exact ⟨⟨l, hl⟩, hl'⟩
  choose next hnext using hstep
  let v : ∀ m, {v : B.obj (op m) ⟶ Y.obj (op m) // i.app _ ≫ v = u.app _} := fun m ↦
    Nat.rec ⟨hbase.choose, hbase.choose_spec⟩ next m
  exact ⟨NatTrans.ofOpSequence (fun m ↦ (v m).1) fun m ↦ (hnext m (v m)).symm,
    NatTrans.ext (funext fun m ↦ (v m.unop).2)⟩

end Canon

namespace HigherCat.Bridge

/-- On a tower of Kan fibrations the constant families induce a weak equivalence from maps out of a
diagram to coherent transformations. -/
theorem isWeakEquivalence_postcomp_unit (F : ℕᵒᵖ ⥤ SSet.{u}) {Y : ℕᵒᵖ ⥤ SSet.{u}}
    (hY : ∀ m, SSet.KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op)) :
    IsWeakEquivalence (Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.unit Y) ≫
      (coherentNatIso F Y).inv) :=
  ((isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y)
    (Canon.isInjectivelyFibrant_of_fibrations hY hp)
    (Canon.InjectiveReplacement.isInjectivelyFibrant hY) F)).comp (isWeakEquivalence_of_isIso _)

end HigherCat.Bridge
