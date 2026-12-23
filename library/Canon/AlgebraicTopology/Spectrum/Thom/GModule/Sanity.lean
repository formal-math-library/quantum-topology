import Canon.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits
import Canon.AlgebraicTopology.Spectrum.Thom.RModule
import Canon.AlgebraicTopology.Spectrum.Thom.RModule.Sanity
import Canon.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits.Sanity

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  HomotopicalAlgebra SSet

noncomputable section

namespace CoordinateFree.GModuleSanity

open LSpace SSet.ThomRModuleSanity CoordinateFree.RigidUnitsSanity

/-- The identity of a space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_id (X : Type*) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun p q h => ?_, fun q => ⟨q, ?_⟩⟩, fun n x => ⟨fun p q h => ?_, fun q => ⟨q, ?_⟩⟩⟩
  · obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact h
  · obtain ⟨q⟩ := q; rfl
  · obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact h
  · obtain ⟨q⟩ := q; rfl

/-- Words in two letters. -/
def Word : Type := List Bool

instance : TopologicalSpace Word := ⊥

end CoordinateFree.GModuleSanity
