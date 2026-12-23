/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Canon.KTheory.FreedHopkinsTeleman
import Canon.KTheory.MatrixGroup
import Canon.RootSystem.Comark
import Canon.Topology.GSpace.UniversalFree
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The coordinates of a level

The levels of a compact, simply connected group `G` are the classes in `H⁴(BG; ℤ)`, a free group
with one generator for each simple factor.  The coordinates of a level are read on the circle
subgroups of the coroots of the highest roots.

## Main definitions

* `Supplements.IsCircleLevel`: the pull-back of a level to the circle.
* `Supplements.HasLevelCoordinates`: the coordinates of a level.
-/

noncomputable section

open AlgebraicTopology KTheory LieAlgebra.IsKilling QuantumGroup TopGSpace
open scoped Matrix.Norms.L2Operator

namespace Supplements

/-- Along the homomorphism `σ` from the circle to `G` the class `lam` in `H⁴(BG; ℤ)` pulls back to
`m c²`, for a generator `c` of the infinite cyclic group `H²(BU(1); ℤ)`.  The map `BU(1) → BG` is
the one that an equivariant map `EU(1) → EG` induces. -/
def IsCircleLevel {G : Type} [Group G] [TopologicalSpace G] (σ : Circle →* G) (EG : TopGSpace G)
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4) (m : ℤ) : Prop :=
  ∀ EU : TopGSpace Circle, IsUniversalFree Circle EU →
    ∀ (f : C(EU.obj.V, EG.obj.V))
      (g : C(Action.orbitSpace.obj EU.obj, Action.orbitSpace.obj EG.obj)),
      (∀ z x, f ((EU.obj.ρ z).hom x) = (EG.obj.ρ (σ z)).hom (f x)) →
      (∀ x, g (Action.orbitProjection EU.obj x) = Action.orbitProjection EG.obj (f x)) →
      ∀ c : singularCohomologyB ℤ (Action.orbitSpace.obj EU.obj) ℤ 2, (∀ a, ∃ i : ℤ, a = i • c) →
        singularCohomologyB.map ℤ ℤ 4 g lam =
          m • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) c c

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  (φ : L →ₗ[ℂ] Matrix n n ℂ) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} {I : J → Type}
  [∀ j, Fintype (I j)]

open Classical in
/-- The level `lam` in `H⁴(BG; ℤ)` of a compact, simply connected group `G` has the **coordinates**
`k`, one integer for each simple factor.  Let `θ_j` be the highest root of the factor `j`, so that
its coroot is `θ_j^∨ = ∑ i, a_i^∨ α_i^∨` with the comarks `a_i^∨`.  On the circle subgroup
`exp (i t) ↦ exp (i t θ_j^∨)` of `G` the level is `k j` times the square of the generator, as the
basic form gives `θ_j^∨` the square length `2`.  The coordinates are an isomorphism of `H⁴(BG; ℤ)`
with the families of integers: `Supplements.exists_addEquiv_hasLevelCoordinates`.  They are the
values of the invariant form of the level on the coroots `θ_j^∨`:
`Supplements.hasLevelCoordinates_iff_form`.

See more: teleman-five-lectures-tft p.11
Convention: the levels in `H⁴(BG; ℤ)` are identified with integers by their restrictions to these circles; `φ` is the map of the complexified Lie algebra `L` to the matrices, `C` and `e` are the Cartan data and the simple roots of the factors; `H` is that of a maximal torus of `G`, and without these circles in `G` no class has coordinates; `EG` is any model. -/
structure HasLevelCoordinates (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support)
    (EG : TopGSpace G) (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4)
    (k : J → ℤ) : Prop where
  /-- The group `G` is compact and simply connected, with the complexified Lie algebra `L`. -/
  isCompactForm : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ
  /-- The Cartan data are those of its simple factors. -/
  isFactorDecomposition : ConjugationTwisting.IsFactorDecomposition H b C e
  /-- The space `EG` is a universal free `G`-space. -/
  isUniversalFree : IsUniversalFree G EG
  /-- The level on the circle of the coroot of the highest root of each factor. -/
  exists_circle : ∀ j, ∃ σ : Circle →* G,
    (∀ t : ℝ, toMatrix G (σ (Circle.exp t)) = NormedSpace.exp ((t * Complex.I : ℂ) •
      φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H))) ∧
    IsCircleLevel σ EG lam (k j)

end Supplements
