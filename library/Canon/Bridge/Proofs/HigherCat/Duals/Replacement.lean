import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.Duals.Completion

/-!
# Full dualizability in completions of replacements of framed bordisms

A functor from `Γ` with a levelwise weak equivalence to the one induced by the framed bordisms
of the library `Canon.GammaSpace` has only replacements whose completions, taken value by value,
are symmetric monoidal with duals, so that every object is fully dualizable.

## Main results

* `HigherCat.Bridge.hasDuals_of_comparison`
* `HigherCat.Bridge.isFullyDualizable_of_comparison`
-/

open CategoryTheory

namespace HigherCat.Bridge

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  (c : A ⟶ ofGammaSpace (Canon.PBordFr (n + 1))) (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
  {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (j : A ⟶ P) (i : P ⟶ B)
  (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m))

include hc hj hi

/-- A completion of a replacement of a functor with a comparison to the framed bordisms has duals up
to paths. -/
theorem hasDualCells_of_comparison : HasDualCells B := by
  have hY := Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr (n + 1)
  obtain ⟨B₀, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  exact (iff_of_isCompletion (H := HasDualCells)
    (fun f kX kY hf => hasDualCells_iff_of_isWeakEquivalence f kX kY hf) j i c
    (Functor.whiskerLeft toCanonGamma (Functor.curry.map η)) hj hi hc fun m =>
      ⟨isNFoldSegal_of_canon (hY.isNFold m),
        isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
        isDwyerKanEquivalence_of_universal (hη.level m)⟩).2 (hasDualCells_pBordFr hη)

/-- A completion of a replacement of a functor with a comparison to the framed bordisms has duals
for objects and adjoints for morphisms. -/
theorem hasDuals_of_comparison : HasDuals B :=
  (hasDualCells_of_comparison c hc j i hj hi).hasDuals fun m K => (hi m).2.1.2.1 K.unop

/-- In a completion of a replacement of a functor with a comparison to the framed bordisms, every
object is fully dualizable. -/
theorem isFullyDualizable_of_comparison (x : (B.obj (1 : ℕ)).Obj) : IsFullyDualizable B x :=
  (hasDualCells_of_comparison c hc j i hj hi).isFullyDualizable
    (isSymmetricMonoidalComplete_of_isCompletion c hc
      (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr (n + 1)) j i hj hi).1
    (fun m k => (hi m).2.1.2.1 k.unop) x

end HigherCat.Bridge
