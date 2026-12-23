import Canon.Lemmas.CobordismProgram.SequentialTelescope
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Unions of sequences of simplicial sets

A simplicial set that is the increasing union of a sequence is its colimit.

## Main results

* `CobordismProgram.isColimitOfUnion`: a union is a colimit.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace CobordismProgram

variable {F : ℕ ⥤ SSet.{u}}

/-- A cocone with injective maps that jointly cover its point is a colimit cocone. -/
noncomputable def isColimitOfUnion (c : Cocone F)
    (hinj : ∀ n K, Function.Injective ((c.ι.app n).app K))
    (hcover : ∀ K (x : c.pt.obj K), ∃ n y, (c.ι.app n).app K y = x) : IsColimit c := by
  refine evaluationJointlyReflectsColimits _ fun K => ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) fun n x y h => ?_
  · obtain ⟨n, y, hy⟩ := hcover K x
    exact ⟨n, y, hy.symm⟩
  · exact ⟨n, 𝟙 n, by rw [hinj n K h]⟩

end CobordismProgram
