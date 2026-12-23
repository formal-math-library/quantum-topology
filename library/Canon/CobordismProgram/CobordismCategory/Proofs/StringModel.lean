import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.LongStrings
import Canon.CobordismProgram.CobordismCategory.Proofs.DimensionZero.Lifting
import Canon.CobordismProgram.CobordismCategory.Proofs.Free.Strings

/-!
# The nerve of the cobordism category as a simplicial space of strings

The continuous families of strings of composable morphisms of the cobordism category are the
families of strings of embedded bordisms with free lifts.

## Main definitions

* `ComparisonTheorems.CobordismCategory.stringModel θ`
-/

open CategoryTheory ComparisonTheorems.DimensionZero ComparisonTheorems.StringFamilies
open ComparisonTheorems.TopologicalCategory

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d))

/-- **The nerve of the cobordism category**, as a simplicial space of strings of embedded bordisms:
its continuous families over the topological simplices are the families with free lifts. -/
def stringModel : StringModel (nerve (arrowTopology θ)) fun p ↦ freeClass θ p where
  graph n σ := stringData (show ComposableArrows (Obj θ) n.unop.len from σ)
  injective _ := stringData_injective
  graph_map β σ := stringData_whiskerLeft _ β.unop.toOrderHom
  isMember _ _ z := isMember_stringData z.continuous
  exists_graph n l v hv := by
    rcases d with _ | d
    · obtain ⟨N, hN⟩ := exists_isPointFamily hv
      exact hN.exists_stringData θ
    · exact exists_continuous_strings_of_isMember hv

end ComparisonTheorems.CobordismCategory
