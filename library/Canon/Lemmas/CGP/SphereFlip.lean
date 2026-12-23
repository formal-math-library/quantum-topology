/-
Maps of the sphere that exchange the two points of the decorated spheres `Ŝ_k` coloured by `V_0`.
-/
import Canon.Lemmas.CGP.SphereReflection
import Canon.Lemmas.CGP.TwoPointSphere
import Canon.Lemmas.QuantumGroup.TypicalSigma

/-!
# The marked points of the spheres `Ŝ_k` under a map of the sphere

The marked points of the decorated sphere `Ŝ_k` are the point `(-1, 0, 0)` coloured by `V_0`,
the point `(1, 0, 0)` coloured by `V_0` and, for `k ≠ 0`, the point `(0, 0, 1)` coloured by
`σ^k`.  A map of the sphere that exchanges the first two exchanges the marked points coloured by
`V_0`, and a map that fixes the third fixes the marked point coloured by `σ^k`.

## Main results

* `CGP.eq_of_mem_marks_sphere`: the marked points of `Ŝ_k`.
* `CGP.exists_mem_marks_sphere_of_swap`, `CGP.apply_pt_of_mem_marks_sphere_of_fix`: the marked
  points under a map of the sphere.
* `CGP.sphere_ne_sphere_zero`: for `k ≠ 0` the sphere `Ŝ_k` is not the sphere `Ŝ_0`.
-/

open BordismB QuantumGroup.UnrolledSl2

namespace CGP

variable {r : ℕ} [NeZero r]

/-- A marked point of the sphere `Ŝ_k` is one of its three points. -/
theorem eq_of_mem_marks_sphere {k : ℤ} {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)}
    (hp : p ∈ (sphere r k).marks) :
    p = sphereLeftMark r ∨ p = sphereRightMark r ∨ (k ≠ 0 ∧ p = sphereTopMark r k) := by
  rcases hp with (rfl | rfl) | ⟨hk, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨hk, rfl⟩)

/-- A map of the sphere that exchanges the points `(-1, 0, 0)` and `(1, 0, 0)` carries each
marked point of `Ŝ_k` coloured by `V_0` to the other one. -/
theorem exists_mem_marks_sphere_of_swap {k : ℤ}
    {f : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier}
    (hL : f leftPole = rightPole) (hR : f rightPole = leftPole)
    {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hp : p ∈ (sphere r k).marks)
    (hc : p.colour = typicalModule r 0) :
    ∃ q ∈ (sphere r k).marks, q ≠ p ∧ q.colour = typicalModule r 0 ∧ f p.pt = q.pt := by
  rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨hk, rfl⟩
  · exact ⟨sphereRightMark r, sphereRightMark_mem_marks_sphere k,
      fun h => rightPole_ne_leftPole (congrArg MarkedPoint.pt h), rfl, hL⟩
  · exact ⟨sphereLeftMark r, sphereLeftMark_mem_marks_sphere k,
      fun h => rightPole_ne_leftPole (congrArg MarkedPoint.pt h).symm, rfl, hR⟩
  · exact absurd hc.symm (typicalModule_zero_ne_sigmaModule hk)

/-- A map of the sphere that fixes the point `(0, 0, 1)` fixes the marked point of `Ŝ_k`
coloured by `σ^k`, for `k ≠ 0`. -/
theorem apply_pt_of_mem_marks_sphere_of_fix {k : ℤ} (hk : k ≠ 0)
    {f : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier}
    (hT : f topPole = topPole)
    {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hp : p ∈ (sphere r k).marks)
    (hc : p.colour = sigmaModule r k) : f p.pt = p.pt := by
  rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨-, rfl⟩
  · exact absurd hc (typicalModule_zero_ne_sigmaModule hk)
  · exact absurd hc (typicalModule_zero_ne_sigmaModule hk)
  · exact hT

/-- For `k ≠ 0` the sphere `Ŝ_k`, with its three marked points, is not the sphere `Ŝ_0`. -/
theorem sphere_ne_sphere_zero {k : ℤ} (hk : k ≠ 0) : sphere r k ≠ sphere r 0 := by
  intro h
  have key : ∀ S : DecoratedSurface r, S = sphere r 0 →
      ∀ p : MarkedPoint r S.surface, p ∈ S.marks → p.colour = typicalModule r 0 := by
    rintro S rfl p hp
    rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨h0, -⟩
    · rfl
    · rfl
    · exact absurd rfl h0
  exact typicalModule_zero_ne_sigmaModule hk
    (key _ h (sphereTopMark r k) (sphereTopMark_mem_marks_sphere hk)).symm

end CGP
