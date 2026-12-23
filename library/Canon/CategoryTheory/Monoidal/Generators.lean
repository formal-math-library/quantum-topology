import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Defs.Basic

section Residual

variable {X : Type*} [TopologicalSpace X]

def IsCountableInterOfDenseOpen (s : Set X) : Prop :=
  ∃ T : Set (Set X), T.Countable ∧ (∀ t ∈ T, IsOpen t ∧ Dense t) ∧ s = ⋂₀ T

end Residual
