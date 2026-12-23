import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorPreservation
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.DerivedGeometry.DGModule.TensorFunctorComparison
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# The tensor product of modules preserves small colimits in each variable

A functor of tensoring in one variable is naturally equivalent to tensoring with fixed semifree
modules, which preserves small colimits; so the modules over a semifree algebra are compatible
with small colimits.

## Main results

* `DerivedGeometry.isCompatibleWithColimitsOfShape_modProj`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **The modules over a semifree algebra are compatible with small colimits**: the tensor
product preserves them in each variable. -/
theorem isCompatibleWithColimitsOfShape_modProj (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (K : SSet.{u + 1}) (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)) := by
  have := quasicategory_moduleCategory R
  rw [isCompatibleWithColimitsOfShape_id_iff]
  refine ⟨hasColimitsOfShape_of_isCocomplete
    (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p) hK,
    fun n i V G hG h x hh => ?_⟩
  obtain ⟨M, hM⟩ := exists_areNaturallyEquivalent_tensorSpaces hG
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hM hh.1).2
    (preservesColimitsOfShape_tensorSlot i M K hK h x hh)

end DerivedGeometry
