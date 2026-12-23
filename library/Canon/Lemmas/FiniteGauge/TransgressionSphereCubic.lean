/-
A value of the transgression phase on the 2-sphere that is not real, for the group of order
three.
-/
import Canon.Lemmas.FiniteGauge.TransgressionPhase
import Canon.Lemmas.FiniteGauge.TransgressionSphere
import Canon.Lemmas.GroupCohomology.CarryCocycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A value of the transgression phase for the group of order three

The cyclic group of order three, with generator `g`, has the `3`-cocycle
`ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, `ζ = exp (2 π i / 3)`, where the elements are read as
the numbers `0`, `1`, `2`.  On the boundary of the `3`-simplex, the transgression phase of this
cocycle between a continuous section `S` of a principal bundle and the section `S'` that is `S`
moved by `g` over the vertices `1` and `3` is `ζ`.  The value is not real, so it tells the
phase from its inverse: the homotopy runs from `S` to `S'`.

## Main results

* `groupCohomology.isMulCocycle₃_zmodThree`: the function `ω` is a `3`-cocycle, the carry
  cocycle `groupCohomology.carryCocycleB`.
* `FiniteGauge.PrincipalBundleB.transgressionPhase_simplexBoundary_of_vertex_zero`: on the
  boundary of the `3`-simplex, for a function `ω` with `ω (1, b, c) = 1`, the phase between a
  continuous section and the section moved by `h`, not moved over the vertex `0`, is
  `ω (h₁, h₁⁻¹ h₂, h₂⁻¹ h₃)`: only the triangle `1 2 3` contributes.
* `FiniteGauge.PrincipalBundleB.transgressionPhase_simplexBoundary_zmodThree`: the value `ζ`.
-/

universe u

open Real

namespace groupCohomology

/-- **A `3`-cocycle of the group of order three.**  The function
`ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, `ζ = exp (2 π i / 3)`, of three elements of the cyclic
group of order three, read as the numbers `0`, `1`, `2`, is a `3`-cocycle: it is the carry
cocycle `groupCohomology.carryCocycleB`, with its values written as exponentials. -/
theorem isMulCocycle₃_zmodThree :
    IsMulCocycle₃B (fun a b c : Multiplicative (ZMod 3) =>
      Circle.exp (2 * π / 3 *
        ((a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3) : ℕ) : ℝ))) := by
  have h : (fun a b c : Multiplicative (ZMod 3) =>
      Circle.exp (2 * π / 3 *
        ((a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3) : ℕ) : ℝ))) = carryCocycleB := by
    funext a b c
    rw [carryCocycleB, cubeRoot, ← Circle.exp_nsmul, nsmul_eq_mul, mul_comm]
  rw [h]
  exact isMulCocycle₃_carryCocycle

end groupCohomology

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory Simplicial MulOpposite TriangulationB.simplexBoundaryB

/-- **The transgression phase of a move away from one vertex of the `2`-sphere.**  On the
boundary of the `3`-simplex, for a function `ω` with `ω (1, b, c) = 1` for all `b`, `c`, the
transgression phase between a continuous section and the same section moved by `h`, where `h`
is `1` at the vertex `0`, is `ω (h₁, h₁⁻¹ h₂, h₂⁻¹ h₃)`, with the values `hᵢ` of `h` at the
vertex `i`: the three triangles at the vertex `0` have the prism weight `1`, and the triangle
`1 2 3` has the sign `+`. -/
theorem transgressionPhase_simplexBoundary_of_vertex_zero {Γ : Type u} [Group Γ]
    (P : PrincipalBundleB Γ (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
    (ω : Γ → Γ → Γ → Circle) (hω : ∀ b c, ω 1 b c = 1)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    (h : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization → Γ)
    (h0 : h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex (0 : Fin 4))) = 1) :
    P.transgressionPhase ω (orientation 2) S (P.movePoints S h) =
      ω (h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
          ((TriangulationB.simplexBoundaryB 2).complex.vertex (1 : Fin 4))))
        ((h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
          ((TriangulationB.simplexBoundaryB 2).complex.vertex (1 : Fin 4))))⁻¹ *
          h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
            ((TriangulationB.simplexBoundaryB 2).complex.vertex (2 : Fin 4))))
        ((h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
          ((TriangulationB.simplexBoundaryB 2).complex.vertex (2 : Fin 4))))⁻¹ *
          h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
            ((TriangulationB.simplexBoundaryB 2).complex.vertex (3 : Fin 4)))) := by
  rw [P.transgressionPhase_movePoints_right_of_continuous ω (orientation 2) S hS h,
    finprod_simplexBoundary_two]
  simp only [facet_vertex, orientation_sign_facet]
  have e00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have e01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have e02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e0 : (((-1 : ℤˣ) ^ ((0 : Fin (2 + 2)) : ℕ) : ℤˣ) : ℤ) = 1 := by decide
  rw [e00, e01, e02, e10, e20, e30, h0, e0]
  simp only [hω, inv_one, mul_one, one_mul, one_zpow, zpow_one]

/-- **A value of the transgression phase that is not real.**  On the boundary of the
`3`-simplex, for the `3`-cocycle `ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, `ζ = exp (2 π i / 3)`,
of the cyclic group of order three with generator `g`, let `S` be a continuous section of a
principal bundle and let `S'` be a choice of points that differs from `S` by `g` over the
vertices `1` and `3` and agrees with `S` over the vertices `0` and `2`.  Then the transgression
phase between `S` and `S'` is `ζ`: it is the value `ω (g, g⁻¹, g)` of the triangle `1 2 3`. -/
theorem transgressionPhase_simplexBoundary_zmodThree
    (P : PrincipalBundleB (Multiplicative (ZMod 3))
      (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    (hS' : ∀ i : Fin 4, P.gaugeDiff S S' ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex i)) =
        Multiplicative.ofAdd (((i : ℕ) % 2 : ℕ) : ZMod 3)) :
    P.transgressionPhase
      (fun a b c : Multiplicative (ZMod 3) =>
        Circle.exp (2 * π / 3 *
          ((a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3) : ℕ) : ℝ)))
      (orientation 2) S S' = Circle.exp (2 * π / 3) := by
  have hmove : S' = P.movePoints S (P.gaugeDiff S S') := P.eq_smul_gaugeDiff S S'
  rw [hmove, P.transgressionPhase_simplexBoundary_of_vertex_zero _ (fun b c => ?_) S hS _
    (hS' 0), hS' 1, hS' 2, hS' 3]
  · have key : ∀ n : ℕ, n = 1 → Circle.exp (2 * π / 3 * (n : ℝ)) = Circle.exp (2 * π / 3) := by
      rintro _ rfl
      rw [Nat.cast_one, mul_one]
    exact key _ (by decide)
  · have key : ∀ n : ℕ, n = 0 → Circle.exp (2 * π / 3 * (n : ℝ)) = 1 := by
      rintro _ rfl
      rw [Nat.cast_zero, mul_zero, Circle.exp_zero]
    exact key _ (by
      rw [show (Multiplicative.toAdd (1 : Multiplicative (ZMod 3))).val = 0 from rfl, zero_mul])

end PrincipalBundleB

end FiniteGauge
