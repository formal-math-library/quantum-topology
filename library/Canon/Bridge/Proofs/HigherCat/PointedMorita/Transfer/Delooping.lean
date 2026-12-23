import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# Duals in the underlying n-fold Segal spaces of a `Γ`-object

The natural map from the underlying n-fold Segal space of an n-uple simplicial space `X` with
Kan levels to `X` is a weak homotopy equivalence at every level whose entries after the first
are `0`. In the delooping of a `Γ`-object these are the levels of the cells that decide duals of
objects. So a `Γ`-object has duals for objects up to paths exactly when the `Γ`-object of its
underlying n-fold Segal spaces has them.

## Main results

* `HigherCat.isWeakEquivalence_underlyingSegalCounit_app_of_succ_eq_zero`
* `HigherCat.Bridge.admitsAdjointCells_deloopingSpace_comp_underlyingSegal_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The natural map from the underlying n-fold Segal space is a weak homotopy equivalence at the
levels whose entries after the first are `0`, when the levels are Kan complexes. -/
theorem isWeakEquivalence_underlyingSegalCounit_app_of_succ_eq_zero {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + 1)) (hX : ∀ k, SSet.KanComplex (X.obj k))
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (hk : ∀ j : Fin n, k.unop j.succ = ⦋0⦌) :
    IsWeakEquivalence (((underlyingSegalCounit (n + 1)).app X).app k) := by
  cases n with
  | zero => exact isWeakEquivalence_id _
  | succ n =>
    have hκ : (fun j => k.unop j.succ) = zeroIndex (n + 1) := funext hk
    have hS : ∀ a κ, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj κ) :=
      fun a κ => hX (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))
    have h₁ : IsWeakEquivalence (((underlyingSegalCounit (n + 1)).app
        (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj
          (op (k.unop 0)))).app (op fun j => k.unop j.succ)) := by
      rw [hκ]
      exact isWeakEquivalence_underlyingSegalCounit_app_zeroIndex _ _
        (fun κ => kanComplex_restrictObjects_obj_obj _ hS _ κ)
    have hι : IsWeakEquivalence ((((restrictObjectsι (n + 1)).app
        ((splitFirst (n + 1)).obj X)).app (op (k.unop 0))).app (op fun j => k.unop j.succ)) := by
      rw [hκ]
      refine isWeakEquivalence_restrictObjectsι_app_app_app _ hS _ _ ?_
      have h : toZero (zeroIndex (n + 1)) = 𝟙 _ := hom_zeroIndex_ext _ _
      show IsWeakEquivalence ((((splitFirst (n + 1)).obj X).obj (op ⦋0⦌)).map
        (toZero (zeroIndex (n + 1))).op)
      rw [h, op_id, CategoryTheory.Functor.map_id]
      exact isWeakEquivalence_id _
    exact underlyingSegalCounit_induction n
      (P := fun _ η => IsWeakEquivalence ((η.app X).app k))
      (isWeakEquivalence_stepCounit_app_app _ X k h₁ hι)

namespace Bridge

/-- A `Γ`-object with Kan levels and the `Γ`-object of its underlying n-fold Segal spaces have
duals for objects up to paths simultaneously. -/
theorem admitsAdjointCells_deloopingSpace_comp_underlyingSegal_iff {N : ℕ}
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} N)
    (hY : ∀ m k, SSet.KanComplex ((Y.obj m).obj k)) :
    AdmitsAdjointCells ((deloopingSpace (Y ⋙ underlyingSegal N)).cells 1) ↔
      AdmitsAdjointCells ((deloopingSpace Y).cells 1) := by
  refine admitsAdjointCells_iff_of_isWeakEquivalence (cellsMap 1 ((deloopingSpaceFunctor N).map
    (Functor.whiskerLeft Y (underlyingSegalCounit N) ≫ (Functor.rightUnitor Y).hom)))
    (fun _ _ => kanComplex_underlyingSegal_obj N _ (hY _) _) (fun _ _ => hY _ _) fun a b => ?_
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_id _)
  cases N with
  | zero => exact isWeakEquivalence_id _
  | succ N =>
    refine isWeakEquivalence_underlyingSegalCounit_app_of_succ_eq_zero _ (hY _) _ fun j => ?_
    have e₁ : ¬(((j.succ.succ : Fin (N + 2)) : ℕ) + 1 < 1) := by simp
    have e₂ : ¬(((j.succ.succ : Fin (N + 2)) : ℕ) + 1 = 1) := by simp
    have e₃ : ¬(((j.succ.succ : Fin (N + 2)) : ℕ) = 1) := by simp
    show ((cellIndexFunctor 1 (N + 2)).obj (a.unop, b.unop)) j.succ.succ = ⦋0⦌
    simp only [cellIndexFunctor, Functor.pi'_obj, if_neg e₁, if_neg e₂, if_neg e₃,
      Functor.const_obj_obj]

end Bridge

end HigherCat
