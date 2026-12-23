/-
The quantum representation of a field theory as the only homomorphism with its values.
-/
import Canon.Lemmas.FurtherTheory.QuantumRepresentationOperators

/-!
# The quantum representation is read from mapping cylinders

## Main results

* `DefectTQFT.isQuantumRepresentation_iff_eq`: the quantum representation is the only homomorphism
  from the mapping class group whose value at a diffeomorphism is given by its mapping cylinder.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace DefectTQFT

open QuantumRepresentation FurtherTheory.QuantumRepresentationOperators

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **The quantum representation is the only homomorphism read from mapping cylinders.**  Let `ρ` be
a homomorphism from the mapping class group of the surface of `S` to the projective general linear
group of its state space.  It is the quantum representation of the theory if and only if its value
at the class of every diffeomorphism `f` is the class of the operator of a mapping cylinder of
`f`. -/
theorem isQuantumRepresentation_iff_eq (hZ : IsGraphFunctor obj map μ ε) {S : DecoratedSurface C}
    (hS : S.marks = ∅)
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup k (obj S)) :
    IsQuantumRepresentation map S hS ρ ↔ ρ = quantumRepresentation hZ S hS := by
  refine ⟨eq_quantumRepresentation hZ hS, ?_⟩
  rintro rfl f hf
  exact ⟨cylinderAutomorphism hZ hS ⟨_, hf⟩,
    ⟨_, isMappingCylinder_mappingCylinder hS ⟨_, hf⟩, rfl⟩, rfl⟩

end DefectTQFT

end
