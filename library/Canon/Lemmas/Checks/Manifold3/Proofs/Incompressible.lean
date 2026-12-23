/-
Strongly incompressible surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.Piece
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.Pi1Injective

/-!
# Incompressible and strongly incompressible surfaces

Thurston (p. 82) calls a surface `S` in a 3-manifold `M` incompressible if every loop on `S` which
bounds a disc in `M - S` bounds a disc in `S`, and compares this with the stronger condition that
`π₁(S)` injects into `π₁(M)`; for a two-sided surface the two are equivalent, by the loop theorem.
Both facts are proved here for `Manifold3.IsIncompressible`, `Manifold3.IsPi1Injective` and
`Manifold3.IsTwoSided`, in the setting of the source: `S` has its boundary in the boundary of `M`
and is not a 2-sphere, a projective plane or a disc that can be pushed into the boundary.

## Main results

* `Checks.StronglyIncompressible.isIncompressible`: strongly incompressible surfaces are
  incompressible.
* `Checks.StronglyIncompressible.isIncompressible_iff`: for two-sided surfaces the two notions
  agree.
-/

open Set Topology Manifold3

namespace Checks.StronglyIncompressible

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  (hM : TopManifold.IsTopologicalManifold 3 M) (hS : TopManifold.IsTopologicalManifold 2 S)
  (hbd : ∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M)
  (hclosed : IsClosed S) (hne : S.Nonempty)
  (hsph : ∀ x ∈ S, ¬ Nonempty
    (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (hproj : ∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x))
  (hdisc : ∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
    IsIsotopicIntoBoundary (connectedComponentIn S x)))

include hM hS hbd hclosed hne hsph hproj hdisc

/-- **A strongly incompressible surface is incompressible.** -/
theorem isIncompressible (h : IsPi1Injective S) : IsIncompressible S :=
  ⟨hM, hS, hbd, hclosed, hne, hsph, hproj, hdisc, h.isLoopContractible.isLoopIncompressible
    fun _ ⟨_, hγ, hC, hn⟩ => hC ▸ boundsDisk_range_of_nullhomotopic hS.toOther hγ.injective hn⟩

/-- **A two-sided surface is incompressible exactly when it is strongly incompressible.** -/
theorem isIncompressible_iff (h2 : IsTwoSided S) : IsIncompressible S ↔ IsPi1Injective S :=
  ⟨fun h => (isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther
    (h2.isProperlyEmbeddedSurface hM hS hclosed) (h2.toOther hM hS)).1 h.2.2.2.2.2.2.2.2,
    isIncompressible hM hS hbd hclosed hne hsph hproj hdisc⟩

end Checks.StronglyIncompressible
