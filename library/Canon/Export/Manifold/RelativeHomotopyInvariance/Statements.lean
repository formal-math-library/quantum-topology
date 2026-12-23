import Canon.Export.Manifold.RelativePullback

/-!
# Homotopy invariance of relative first cohomology

Maps of pairs that are homotopic as maps of pairs induce the same homomorphism of first relative
cohomology.
-/

universe u v

namespace Export

/-- If two continuous maps of pairs `φ, ψ : (X, s) → (Y, t)` are joined by a homotopy that sends
`[0, 1] × s` into `t`, then they induce the same homomorphism on first relative cohomology with
coefficients in an abelian group `A`: their values on every class agree.

Catalogue: qt-thm-w-export-map-eq-of-homotopy -/
theorem relativePullback_eq_of_homotopy {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (A : Type v) [AddCommGroup A] (φ ψ : C(X, Y))
    (hφ : Set.MapsTo φ s t) (hψ : Set.MapsTo ψ s t) (H : φ.Homotopy ψ)
    (hH : ∀ (u : unitInterval), ∀ x ∈ s, H (u, x) ∈ t)
    (c : AlgebraicTopology.relativeCohomology ℤ Y A t 1) :
    relativePullback ℤ A 1 φ hφ c = relativePullback ℤ A 1 ψ hψ c :=
  sorry

end Export
