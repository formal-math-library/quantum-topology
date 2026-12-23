import Canon.Bridge.Proofs.Waldhausen.Sweep.DisjointBands
import Canon.Bridge.Proofs.Waldhausen.Sweep.SphereTransfer

/-!
# Free splittings of the three-sphere of genus at least two are weakly reducible

Read in space from a point off the surface, such a splitting has compressing discs on both sides;
a sweep between heights flat on them gives two disjoint bands, and these go back to the sphere.

## Main results

* `WaldhausenSphere.Sweep.isWeaklyReducible_of_two_le_genus`
-/

open Set Metric Function Canon Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- A free splitting of the three-sphere of genus at least two has two disjoint essential curves
null in opposite sides. -/
theorem isWeaklyReducible_of_two_le_genus {h : SphereThree → ℝ} (hh : IsFreeSplitting h) {g : ℕ}
    (hgen : HasGenus h g) (hg : 2 ≤ g) : IsWeaklyReducible h := by
  obtain ⟨G, hY, hc, ⟨e, he, hind⟩, ⟨D₀, hD₀⟩, ⟨D₁, hD₁⟩, τ, hτ, -, hband⟩ :=
    exists_sphereTransfer hh hgen hg
  obtain ⟨a, b, ha, hb, han, hbn, hab⟩ :=
    exists_disjoint_bands_of_discs G hY.isBounded hc he hind hD₀ hD₁
  obtain ⟨a', hca, hae, -, han'⟩ := hband a
  obtain ⟨b', hcb, hbe, hbn', -⟩ := hband b
  exact ⟨a', b', hae ha, hbe hb, han' han, hbn' hbn,
    hca ▸ hcb ▸ disjoint_image_of_injective hτ hab⟩

end WaldhausenSphere.Sweep
