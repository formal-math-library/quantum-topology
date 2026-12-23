/-
A principal bundle over the torus whose numbers on the cube are a primitive third root of
unity, for every choice of points.
-/
import Canon.Lemmas.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.TorusBundle

/-!
# A cycle with a non-trivial number for every choice of points

The number `⟨P^*ω(S), z⟩` of a singular `3`-chain `z` for a principal bundle `P` and a
`3`-cocycle `ω` depends on the choice `S` of a point in every fibre, and on a chain of one
simplex some choice gives the number `1`.  On a cycle it does not depend on `S`.  Over the torus
`ℝ³ / ℤ³`, for the group `(ℤ / 3)³`, the cocycle `ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` with
`ζ = exp (2 * π * I / 3)` and the bundle whose transports along the coordinate loops are the
three generators, the number of the cube is `ζ`: neither `1` nor its own inverse.

## Main results

* `FiniteGauge.exists_chainWeight_cubeCycle_eq`: the bundle, with the number `ζ` on the cube for
  every choice of points.
-/

namespace FiniteGauge

open AlgebraicTopology Manifold

/-- **A cycle with a non-trivial number.**  Over the torus `ℝ³ / ℤ³` there is a principal
bundle with the group `(ℤ / 3)³` for which the number `⟨P^*ω(S), c⟩` of the cube `c`, a singular
`3`-cycle, for the cocycle `ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` is `ζ = exp (2 * π * I / 3)`, for
every choice `S` of a point in every fibre. -/
theorem exists_chainWeight_cubeCycle_eq :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) (FlatTorus 3),
      ∀ S : ∀ p, P.proj ⁻¹' {p},
        P.chainWeight (fun a b c => ZMod.toCircle (a.toAdd.1 * b.toAdd.2.1 * c.toAdd.2.2)) S
          (FlatTorus.cubeCycle 3) = ZMod.toCircle (1 : ZMod 3) := by
  let g : Fin 3 → Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) := fun j =>
    Multiplicative.ofAdd (if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0)
  obtain ⟨P, S₀, hP⟩ := PrincipalBundleB.exists_transport_coordLoop_eq g
  refine ⟨P, fun S => ?_⟩
  rw [P.chainWeight_eq_of_boundary_eq_zero isMulCocycle₃_toCircle_mul S S₀
    (FlatTorus.singularChainBoundary_cubeCycle 2)]
  refine (P.toMul_linearCombination_charCochain_cubeCycle S₀ _).trans ?_
  simp only [hP]
  exact prod_toCircle_mul_generators

end FiniteGauge
