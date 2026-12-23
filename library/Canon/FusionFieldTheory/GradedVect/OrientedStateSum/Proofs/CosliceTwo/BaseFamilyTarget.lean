/-
The levels of the base of the two-level lax coslice are targets.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Base
import Canon.Bridge.Proofs.HigherCat.Completion.Replacement

/-!
# The base family as a family of targets

The first stage of the base maps the columns of a target into their total spaces by weak
equivalences, so its columns are symmetric monoidal and their extensions by a constant first
direction are targets.

## Main results

* `FusionFieldTheory.CosliceTwo.isTarget_baseFamily`: **the base family has targets as levels.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (kanComplex_of_isSymmetricMonoidal)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The levels of the base family of a target are targets.** -/
theorem isTarget_baseFamily (hC : IsTarget C) (n : SimplexCategoryᵒᵖ) :
    IsTarget ((baseFamily C).obj n) := by
  have hcols := isSymmetricMonoidal_columnsAt hC n
  have hα : ∀ (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence ((((columnsStage C).app n).app m).app K) := fun m K ↦
    Codiagonal.isWeakEquivalence_baseUnit (isSymmetricMonoidal_rowsAt hC K) m
      (op (Codiagonal.lineFunctor.obj n.unop))
  exact Codiagonal.isTarget_constantRows ((isSymmetricMonoidal_iff_of_levelwise
    ((columnsStage C).app n) (fun m K ↦ kanComplex_of_isSymmetricMonoidal hcols m K.unop)
      (fun m K ↦ kanComplex_baseColumns hC n m K) hα).1 hcols)

end FusionFieldTheory.CosliceTwo
