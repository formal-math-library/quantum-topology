import Canon.Bridge.Proofs.HigherCat.DeloopDense.Level
import Canon.Bridge.Proofs.HigherCat.DeloopDense.SingleMark
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Extension
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# Density of the index functors of the deloopings at corepresented sources

For a symmetric monoidal `C` the value at every object of `Γ × Δ^k` is the homotopy limit of the
coherent transformations out of the restrictions of the source it corepresents.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_reindex_singleMark`: a single mark.
* `HigherCat.Bridge.isWeakEquivalence_toDeloopTower_corep`: every corepresented source.
* `HigherCat.Bridge.isWeakEquivalence_toDeloopTower`: every source.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

namespace HigherCat.Bridge

open InfinityCat

variable {k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}
  (hC : IsSymmetricMonoidalComplete C) (x : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ)

include hC

/-- Restriction to the deloopings is a weak equivalence at a single mark. -/
theorem isWeakEquivalence_reindex_singleMark (m : ℕ) :
    IsWeakEquivalence (coherentNat.reindex (pointedIndex m k)
      (Canon.mapSpace.corep (singleMark x)) (Functor.uncurry.obj C)) := by
  let B : Fin (m + k) → SimplexCategory := Fin.addCases (fun _ => ⦋1⦌) fun j => x.2.unop j
  have hB : ∀ i : Fin m, (B (Fin.castAdd k i)).len = 1 := fun i => by
    simp [B]
  have hobj : singleMark x = (pointedIndex m k).obj ((1 : Fin 2), op B) := by
    refine Prod.ext ?_ ?_
    · show (1 : ℕ) = DeltaN.numCells (head B).shape
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      exact hB i
    · refine congrArg op (funext fun j => ?_)
      show x.2.unop j = B (Fin.natAdd m j)
      simp [B]
  let u : singleMark x ⟶ (pointedIndex m k).obj ((1 : Fin 2), op B) := eqToHom hobj
  have h₁ := isWeakEquivalence_evalAt_singleMark hB hC u
  let w : UniversalElement (coyoneda.obj (op (singleMark x)))
      ((pointedIndex m k).obj ((1 : Fin 2), op B)) :=
    { elt := u
      arrow := fun p => inv u ≫ p
      map_arrow := fun p => IsIso.hom_inv_id_assoc u p
      arrow_map := fun f => IsIso.inv_hom_id_assoc u f }
  refine h₁.of_comp_right ?_
  rw [coherentNat.reindex_evalAt]
  exact w.isWeakEquivalence_evalAt _

/-- The value at every corepresented source is the homotopy limit of the tower. -/
theorem isWeakEquivalence_toDeloopTower_corep :
    IsWeakEquivalence (toDeloopTower C (Canon.mapSpace.corep x)) :=
  isWeakEquivalence_toRestrictionTower_corep hC x (isWeakEquivalence_reindex_singleMark hC x)

/-- Coherent transformations into a symmetric monoidal `C` are the homotopy limit of the coherent
transformations of the restrictions to the deloopings. -/
theorem isWeakEquivalence_toDeloopTower
    (F : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    IsWeakEquivalence (toDeloopTower C F) :=
  isWeakEquivalence_toRestrictionTower_of_corep _ _ _ _ (fun y => (hC.2 y.1).2.1 _)
    (fun y => isWeakEquivalence_toDeloopTower_corep hC y) F

end HigherCat.Bridge
