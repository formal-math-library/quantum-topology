import Canon.CategoryTheory.MorphismProperty.Retract
import Canon.CategoryTheory.MorphismProperty.Retract.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

open CategoryTheory CategoryTheory.MorphismProperty

namespace HT.Witnesses.CategoryTheory.MorphismProperty.Retract

/-- The monomorphisms of simplicial sets (the Kan–Quillen cofibrations) are closed under
countable composition: for every sequence of monomorphisms `A₀ ⟶ A₁ ⟶ ⋯` and every colimit
`A_∞`, the map `A₀ ⟶ A_∞` is a monomorphism. -/
theorem sSet_monomorphisms_isStableUnderCountableComposition :
    (monomorphisms SSet.{0}).IsStableUnderCountableComposition :=
  (isStableUnderCountableComposition_iff _).2 inferInstance

end HT.Witnesses.CategoryTheory.MorphismProperty.Retract

