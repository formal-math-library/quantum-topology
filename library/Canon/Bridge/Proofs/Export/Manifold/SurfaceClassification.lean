import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Bridge.Proofs.Manifold.SmoothOrientation

/-!
# The classification of closed oriented surfaces by genus

The other part of the library compares a closed oriented surface with its rounded handlebody boundary; two
surfaces of type `(g, 0, 0)` both go to that model, so they go to each other.

## Main results

* `Export.exists_diffeomorph_preserves_of_isOfType`: the oriented classification.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Export

/-- Two compact smooth oriented surfaces of genus `g` without boundary have an
orientation-preserving diffeomorphism between them. -/
theorem exists_diffeomorph_preserves_of_isOfType {S S' : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (o : Manifold.Orientation (𝓡 2) S) (o' : Manifold.Orientation (𝓡 2) S') {g : ℕ}
    (h : Surface.IsOfType S g 0 0) (h' : Surface.IsOfType S' g 0 0) :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S', o.Preserves o' e := by
  obtain ⟨D, P, -, -, -, hP, ⟨k⟩⟩ := h
  obtain ⟨D', P', -, -, -, hP', ⟨k'⟩⟩ := h'
  obtain rfl := Finset.card_eq_zero.1 hP
  obtain rfl := Finset.card_eq_zero.1 hP'
  obtain ⟨a, had, hab, hap⟩ := Canon.exists_bijective_standardSurface o.toOther
    (Surface.isSurfaceOfType_standard g)
    (k.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _)))
  obtain ⟨b, hbd, hbb, hbp⟩ := Canon.exists_bijective_standardSurface o'.toOther
    (Surface.isSurfaceOfType_standard g)
    (k'.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _)))
  let A := had.diffeomorphOfBijective hab
  let B := hbd.diffeomorphOfBijective hbb
  have hA : Canon.IsOrientationPreserving o.toOther (Canon.StandardCollar.orientation g) A := hap
  have hB : Canon.IsOrientationPreserving o'.toOther (Canon.StandardCollar.orientation g) B := hbp
  refine ⟨A.trans B.symm, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_⟩
  exact hB.symm_diffeomorph.comp hA (B.symm.mdifferentiable (by simp))
    (A.mdifferentiable (by simp))

end Export
