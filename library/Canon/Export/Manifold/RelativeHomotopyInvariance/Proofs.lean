import Canon.Export.Manifold.RelativeHomotopyInvariance.Statements
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# Homotopy invariance of relative first cohomology: proof

The library's homotopy invariance of relative cohomology, in degree one.
-/

universe u v

namespace Export

/-- Homotopic maps of pairs have equal pull-backs on first relative cohomology.

Route: the prism operator, in `AlgebraicTopology.relativeCohomology.map_eq_of_homotopy` of the
library, in degree one; the older proof used the tracks of the ends of a simplex. -/
theorem relativePullback_eq_of_homotopy_proved {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {t : Set Y} (A : Type v) [AddCommGroup A] (φ ψ : C(X, Y))
    (hφ : Set.MapsTo φ s t) (hψ : Set.MapsTo ψ s t) (H : φ.Homotopy ψ)
    (hH : ∀ (u : unitInterval), ∀ x ∈ s, H (u, x) ∈ t)
    (c : AlgebraicTopology.relativeCohomology ℤ Y A t 1) :
    relativePullback ℤ A 1 φ hφ c = relativePullback ℤ A 1 ψ hψ c :=
  DFunLike.congr_fun (AlgebraicTopology.relativeCohomology.map_eq_of_homotopy ℤ A 1 hφ hψ
    H.toContinuousMap H.apply_zero H.apply_one hH) c

end Export
