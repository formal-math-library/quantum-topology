import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# Duals reflect along levelwise weak equivalences

A symmetric monoidal complete `n`-fold Segal space which maps to one with duals by a levelwise
weak equivalence has duals: in a complete direction adjoints are adjoints up to paths, which a
levelwise weak equivalence reflects.

## Main results

* `HigherFusion.hasDuals_of_weakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherFusion

/-- Adjoints reflect along levelwise weak equivalences to a space complete in the direction after
that of the cells. -/
theorem admitsAdjoints_of_weakEquivalence {N j : ℕ} {X Y : NUpleSimplicialSpace.{u} N} (hj : j < N)
    (φ : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (hY : SatisfiesCSS Y ⟨j, hj⟩)
    (h : AdmitsAdjoints j Y) : AdmitsAdjoints j X :=
  AdmitsAdjointCells.admitsAdjoints kX ((admitsAdjointCells_cells_iff j φ kX kY hφ).2
    (CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj hY (op ⦋1⦌)) h))

/-- **Duals reflect along levelwise weak equivalences** of symmetric monoidal complete `n`-fold
Segal spaces. -/
theorem hasDuals_of_weakEquivalence {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hn : 0 < n) (τ : A ⟶ B) (hA : IsSymmetricMonoidalComplete A)
    (hB : IsSymmetricMonoidalComplete B)
    (hτ : ∀ m K, HigherCat.IsWeakEquivalence ((τ.app m).app K)) (h : HasDuals B) :
    HasDuals A := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) :=
    fun m K => (hA.2 m).2.1 K.unop
  have kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K) :=
    fun m K => (hB.2 m).2.1 K.unop
  refine ⟨admitsAdjoints_of_weakEquivalence (Nat.succ_lt_succ hn)
    ((deloopingSpaceFunctor n).map τ) (fun K => kA _ _) (fun K => kB _ _) (fun K => hτ _ _)
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ
      (i := ⟨0, hn⟩) fun m => (hB.2 m).2.2 _) h.1, fun j hj hjn => ?_⟩
  exact admitsAdjoints_of_weakEquivalence hjn (τ.app _) (kA _) (kB _) (hτ _)
    ((hB.2 _).2.2 _) (h.2 j hj hjn)

end HigherFusion
