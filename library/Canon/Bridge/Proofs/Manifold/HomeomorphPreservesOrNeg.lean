/-
Homeomorphisms of connected oriented surfaces preserve or reverse the orientation.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Preserving or reversing orientation

## Main results

* `Manifold.Orientation.homeomorphPreserves_or_neg`
-/

open scoped Manifold

noncomputable section

namespace Manifold

section

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [IsManifold (𝓡 2) 1 M']

/-- A homeomorphism of connected oriented surfaces preserves orientation or reverses it. -/
theorem Orientation.homeomorphPreserves_or_neg (o : Orientation (𝓡 2) M)
    (o' : Orientation (𝓡 2) M') (h : M ≃ₜ M') :
    o.HomeomorphPreserves o' h ∨ o.HomeomorphPreserves (-o') h := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let F := ((chartAt (EuclideanSpace ℝ (Fin 2)) x).symm.trans h.toOpenPartialHomeomorph).trans
    (chartAt (EuclideanSpace ℝ (Fin 2)) (h x))
  have hp : chartAt (EuclideanSpace ℝ (Fin 2)) x x ∈ F.source := by simp [F]
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      Canon.IsOrientationPreservingAt
        (fun v => L.symm (extChartAt (𝓡 2) (h x) (h ((extChartAt (𝓡 2) x).symm v))))
        (extChartAt (𝓡 2) x x) := by
    rcases Canon.isOrientationPreservingAt_or_reflection hp with hF | hF
    · exact ⟨.refl ℝ _, by simpa [F, Function.comp_def] using hF⟩
    · exact ⟨(Canon.coordReflection 2).symm, by simpa [F, Function.comp_def] using hF⟩
  have key : ∀ o'' : Orientation (𝓡 2) M',
      Canon.PreservesOrientation L.toLinearEquiv.toLinearMap (o.toOther.orient x)
        (o''.toOther.orient (h x)) → o.HomeomorphPreserves o'' h := fun o'' hL' =>
    (o.homeomorphPreserves_toOther_iff o'' h).1
      (Canon.isTopologicallyOrientationPreserving_of_at h.continuous h.injective (x := x)
        ⟨L, hL', hL⟩)
  exact (Canon.preservesOrientation_or_neg L.toLinearEquiv.bijective _ _).imp (key o') (key (-o'))

end

end Manifold
