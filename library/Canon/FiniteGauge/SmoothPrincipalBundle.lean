/-
Principal bundles with finite structure group over smooth manifolds.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Smooth principal bundles with finite structure group

The fields of a gauge theory with finite gauge group `Γ` over a smooth manifold `M` are the
principal `Γ`-bundles over `M`: smooth manifolds `P` on which `Γ` acts freely from the right by
diffeomorphisms, with a local diffeomorphism onto `M` whose fibres are the orbits.

## Main definitions

* `FiniteGauge.IsSmoothPrincipalBundle Γ I I' π`: the map `π : P → M` of smooth manifolds is a
  principal `Γ`-bundle for the given right action of `Γ` on `P`.
-/

open scoped Manifold ContDiff

namespace FiniteGauge

/-- A principal `Γ`-bundle over the smooth manifold `M`, for a finite group `Γ`: a smooth
manifold `P` with a right action of `Γ`, written as an action of the opposite group `Γᵐᵒᵖ`, and
a map `π : P → M`, such that every element of `Γ` acts on `P` by a smooth map, the action is
free, and `π` is a surjective local diffeomorphism whose fibres are exactly the orbits of `Γ`.
The manifolds `M` and `P` are modelled on `I` and `I'`.

See more: freed-quinn-finite-gauge-group p.4
See more: freed-quinn-finite-gauge-group p.4
Convention: the bundle is a property of the projection `π`, the manifold `P` and the action being read off from it; each element of `Γ` is required to act smoothly, and is then a diffeomorphism since its inverse acts smoothly as well. -/
structure IsSmoothPrincipalBundle (Γ : Type*) [Group Γ] [Finite Γ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
    [MulAction Γᵐᵒᵖ P] (π : P → M) : Prop where
  /-- Every element of the group acts on the total space by a smooth map. -/
  contMDiff_smul : ∀ g : Γᵐᵒᵖ, ContMDiff I' I' ∞ fun p : P => g • p
  /-- The action is free: only the neutral element fixes a point. -/
  eq_one_of_smul_eq : ∀ (g : Γᵐᵒᵖ) (p : P), g • p = p → g = 1
  /-- The projection is onto the base. -/
  surjective : Function.Surjective π
  /-- The projection is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph I' I ∞ π
  /-- Two points have the same image exactly when they lie in one orbit. -/
  apply_eq_iff_mem_orbit : ∀ p q : P, π p = π q ↔ p ∈ MulAction.orbit Γᵐᵒᵖ q

end FiniteGauge
