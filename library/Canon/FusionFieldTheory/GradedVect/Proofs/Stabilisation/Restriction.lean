/-
The identification of the spaces of objects of a target and of its truncation.
-/
import Canon.CobordismGeneral.Slices.Proofs.Reindex

/-!
# Objects of a truncated target

The objects of a target in `n + 1` directions are those of its truncation to `n` directions.

* `FusionFieldTheory.Stabilisation.isIso_map_toZero`: the identification is an isomorphism.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

open CobordismGeneral.Slices (appendLast)

noncomputable section

namespace FusionFieldTheory.Stabilisation

variable {n : ℕ}

/-- The index of a point with a zero appended is the index of a point. -/
theorem appendLast_obj_objectIndex (n : ℕ) :
    (((1 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) =
      (appendLast n).obj (((1 : ℕ), op (zeroIndex n))) := by
  refine Prod.ext rfl (congrArg op (funext (Fin.lastCases ?_ fun i => ?_)))
  · exact (appendZeroFunctor_obj_last n (zeroIndex n)).symm
  · exact (appendZeroFunctor_obj_castSucc n (zeroIndex n) i).symm

/-- The identification of the two spaces of objects is an isomorphism. -/
theorem isIso_map_toZero (X : NUpleSimplicialSpace.{0} (n + 1)) :
    IsIso (X.map (toZero ((appendZeroFunctor n 1).obj (zeroIndex n))).op) := by
  have h : (fun i => (appendZeroFunctor n 1).obj (zeroIndex n) i) = zeroIndex (n + 1) :=
    (congrArg (fun d => d.2.unop) (appendLast_obj_objectIndex n)).symm
  have : (toZero ((appendZeroFunctor n 1).obj (zeroIndex n))) = eqToHom h :=
    funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
  rw [this]
  infer_instance

end FusionFieldTheory.Stabilisation
