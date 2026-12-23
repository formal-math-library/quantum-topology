import Canon.HigherCat.Duals
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.Suspension

/-!
# Suspension commutes with truncation

The suspension of an n-uple simplicial space adds a direction in front; truncation keeps the levels
whose last entry is `⦋0⦌`.  So the truncation of a suspension is the suspension of the truncation.

## Main definitions

* `ComplementaryLemmas.suspensionRestrict`: restriction along a functor of multi-indices commutes with
  suspension.
* `ComplementaryLemmas.truncationSuspension`: the truncation of a suspension.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

/-- A functor of multi-indices, applied to the entries after the first one. -/
def tailFunctor {n m : ℕ} (Q : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    (Fin (n + 1) → SimplexCategory) ⥤ (Fin (m + 1) → SimplexCategory) :=
  unconsFunctor n ⋙ Functor.prod (𝟭 _) Q ⋙ consFunctor m

/-- Restriction along a functor of multi-indices commutes with suspension. -/
def suspensionRestrict {n m : ℕ} (Q : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    (Functor.whiskeringLeft _ _ SSet.{u}).obj Q.op ⋙ suspension ≅
      suspension ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj (tailFunctor Q).op :=
  Iso.refl _

/-- Appending `⦋0⦌` leaves the first entry alone. -/
theorem appendZeroFunctor_succ (n : ℕ) :
    appendZeroFunctor (n + 1) 1 = tailFunctor (appendZeroFunctor n 1) := by
  have tail (j : Fin (n + 1)) : tailFunctor (appendZeroFunctor n 1) ⋙ Pi.eval _ j.succ =
      (Functor.pi' fun i : Fin n => Pi.eval (fun _ => SimplexCategory) i.succ) ⋙
        appendZeroFunctor n 1 ⋙ Pi.eval _ j := rfl
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.cases with
  | zero => exact appendZeroFunctor_comp_eval_castSucc (n + 1) 0
  | succ j =>
    refine Eq.trans ?_ (tail j).symm
    induction j using Fin.lastCases with
    | last =>
      rw [appendZeroFunctor_comp_eval_last]
      exact appendZeroFunctor_comp_eval_last (n + 1)
    | cast j =>
      rw [appendZeroFunctor_comp_eval_castSucc]
      exact appendZeroFunctor_comp_eval_castSucc (n + 1) j.succ

/-- **The truncation of a suspension** is the suspension of the truncation. -/
def truncationSuspension (n : ℕ) :
    truncation n 1 ⋙ suspension ≅ suspension ⋙ truncation.{u} (n + 1) 1 :=
  suspensionRestrict (appendZeroFunctor n 1) ≪≫ Functor.isoWhiskerLeft suspension
    ((Functor.whiskeringLeft _ _ SSet.{u}).mapIso
      (NatIso.op (eqToIso (appendZeroFunctor_succ n))))

end ComplementaryLemmas
