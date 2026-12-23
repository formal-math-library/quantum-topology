/-
Two-sided fibres of circle maps without angle in irreducible manifolds.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.SphereCollar

/-!
# Two-sided fibres of circle maps

A map to the circle has a continuous angle exactly when it is homotopic to a constant.  In an
irreducible 3-manifold, with or without boundary, a two-sided fibre of a map without angle is no
sphere.

## Main results

* `Export.nullhomotopic_iff_exists_angle`
* `Export.isEmpty_homeomorph_sphere_of_isTwoSided_fibre`
-/

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Export

variable {M : Type*} [TopologicalSpace M]

/-- A map to the circle is null-homotopic exactly when it has a continuous angle. -/
theorem nullhomotopic_iff_exists_angle (f : C(M, Circle)) :
    f.Nullhomotopic ↔ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x := by
  constructor
  · rintro ⟨z, ⟨F⟩⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
    let H : C(I × M, Circle) :=
      F.symm.toContinuousMap
    have hH : ∀ a, H (0, a) = Circle.exp ((ContinuousMap.const M θ) a) := fun a => by
      simp [H, hθ]
    let w := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const M θ) hH
    refine ⟨w.comp ((ContinuousMap.const M 1).prodMk (ContinuousMap.id M)), fun a => ?_⟩
    have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ hH) (1, a)
    simpa [w, H] using h
  · rintro ⟨v, hv⟩
    refine ⟨Circle.exp 0, ⟨?_⟩⟩
    exact
      { toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * v p.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun x => by simp [hv]
        map_one_left := fun x => by simp }

/-- In an irreducible 3-manifold a two-sided fibre of a map to the circle without continuous angle
is not a sphere. -/
theorem isEmpty_homeomorph_sphere_of_isTwoSided_fibre (hm : TopManifold.IsTopologicalManifold 3 M)
    (hM : Manifold3.IsIrreducible M) (f : C(M, Circle))
    (hf : ¬ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x)
    (h : Manifold3.IsTwoSided {x | f x = 1}) :
    IsEmpty (↥{x | f x = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hm.2.1
  exact ⟨fun e => (isEmpty_homeomorph_sphere_of_fibre hM f hf
    (h.toOther hm (TopManifold.isTopologicalManifold_sphere.of_homeomorph e.symm))).false e⟩

end Export
