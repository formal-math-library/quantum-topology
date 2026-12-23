/-
Irreducibility of flat families.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.JacobsonSpace

/-!
# Families with irreducible fibres

A flat, locally finitely presented morphism is open, so its source is irreducible when the target
is, and the fibres over the closed points are.

## Main results

* `AlgebraicGeometry.irreducibleSpace_of_flat`: irreducibility of the total space.
-/

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The source of a flat, locally finitely presented morphism to an irreducible Jacobson scheme is
irreducible, if it is non-empty and the fibres over closed points are preirreducible. -/
theorem irreducibleSpace_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [LocallyOfFinitePresentation f] [IrreducibleSpace Y] [JacobsonSpace Y] [Nonempty X]
    (hfib : ∀ y ∈ closedPoints Y, IsPreirreducible (f ⁻¹' {y})) : IrreducibleSpace X := by
  have hdense : Set.univ ⊆ closure (Set.univ ∩ {y | IsPreirreducible (f ⁻¹' {y})}) := by
    rw [← closure_closedPoints (X := Y)]
    exact closure_mono fun z hz ↦ ⟨closure_closedPoints (X := Y) ▸ Set.mem_univ z, hfib z hz⟩
  have h := (PreirreducibleSpace.isPreirreducible_univ (X := Y))
    |>.preimage_of_dense_isPreirreducible_fiber f f.isOpenMap hdense
  rw [Set.preimage_univ] at h
  exact { toPreirreducibleSpace := ⟨h⟩, toNonempty := inferInstance }

end AlgebraicGeometry
