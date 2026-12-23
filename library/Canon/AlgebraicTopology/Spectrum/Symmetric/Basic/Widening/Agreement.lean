import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere

namespace OnePoint

/-- For every `n` and every unit vector `v` of `ℝⁿ⁺¹` (the pole), the sphere `sphere n`, the
one-point compactification of `ℝⁿ`, is homeomorphic to Hatcher's unit sphere in `ℝⁿ⁺¹` by
stereographic projection from `v`: there are a linear homeomorphism `L` of `ℝⁿ` onto the
hyperplane orthogonal to `v` and a homeomorphism `e` sending `∞` to the pole `v` and each point
`x` of `ℝⁿ` to the inverse stereographic image of `L x`. This compares `sphere n` with Hatcher's
standard notation, in which the `n`-sphere is the unit sphere in `ℝⁿ⁺¹`.
See more: Friedl, Algebraic Topology I–VI, Lemma 2.44 and the Convention after it; Erickson,
One-Dimensional Computational Topology, notes 9: Planar Graphs; Gallier, The Classification Theorem
for Compact Surfaces, arXiv:0805.0562. -/
theorem sphere_homeomorph_unitSphere_stereographic (n : ℕ)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1) :
    ∃ (L : (Fin n → ℝ) ≃L[ℝ] (ℝ ∙ v)ᗮ)
      (e : sphere n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (e ∞ : EuclideanSpace ℝ (Fin (n + 1))) = v ∧
        ∀ x : Fin n → ℝ, e x = (stereographic hv).symm (L x) := by
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := n) hv₀]
    simp
  let L : (Fin n → ℝ) ≃L[ℝ] (ℝ ∙ v)ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim).some
  exact ⟨L, L.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv),
    rfl, fun _ => rfl⟩

/-- For every `n`, the sphere `sphere n`, the one-point compactification of `ℝⁿ`, is homeomorphic
to Hatcher's unit sphere in `ℝⁿ⁺¹` by stereographic projection from the pole `(1, 0, …, 0)`, with
`∞` sent to that pole. This compares `sphere n` with Hatcher's standard notation, in which the
`n`-sphere is the unit sphere in `ℝⁿ⁺¹`.
See more: Friedl, Algebraic Topology I–VI, Lemma 2.44 and the Convention after it; Erickson,
One-Dimensional Computational Topology, notes 9: Planar Graphs; Gallier, The Classification Theorem
for Compact Surfaces, arXiv:0805.0562. -/
theorem sphere_homeomorph_unitSphere_stereographic_single (n : ℕ) :
    ∃ (L : (Fin n → ℝ) ≃L[ℝ] (ℝ ∙ EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))ᗮ)
      (e : sphere n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (e ∞ : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1 ∧
        ∀ x : Fin n → ℝ, e x = (stereographic (by simp)).symm (L x) :=
  sphere_homeomorph_unitSphere_stereographic n (by simp)

/-- For every `n`, the sphere `sphere n`, the one-point compactification of `ℝⁿ`, is homeomorphic
to Hatcher's unit sphere in `ℝⁿ⁺¹`, the unit sphere about `0` in the Euclidean space `ℝⁿ⁺¹`; a
homeomorphism is Mathlib's `onePointEquivSphereOfFinrankEq`. This compares `sphere n` with
Hatcher's standard notation, in which the `n`-sphere is the unit sphere in `ℝⁿ⁺¹`.
See more: Friedl, Algebraic Topology I–VI, Lemma 2.44 and the Convention after it; Erickson,
One-Dimensional Computational Topology, notes 9: Planar Graphs; Gallier, The Classification Theorem
for Compact Surfaces, arXiv:0805.0562. -/
theorem sphere_homeomorph_unitSphere (n : ℕ) :
    Nonempty (sphere n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

end OnePoint
