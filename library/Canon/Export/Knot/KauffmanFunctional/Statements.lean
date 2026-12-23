import Canon.LinkPoly.KauffmanRelations
import Canon.Skein.Kauffman
import Canon.Diagram.Resolve
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The functional on the Kauffman skein module of the 3-sphere
-/

open scoped Manifold

namespace Export

/-- If `Φ` satisfies the relations of Kauffman's invariant `Λ` of regular isotopy and a disjoint
circle multiplies it by `x⁻¹ (a + a⁻¹) - 1` on every non-empty diagram, then some linear form on
the Kauffman skein module of the 3-sphere takes the value `1` on the class of the empty link.

Catalogue: qt-thm-w-export-exists-functional
Convention: a diagram of a framed link is a planar code with its blackboard framing, of a link with a component exactly when it has a crossing or a free loop; the sphere may carry either orientation. -/
theorem exists_linearMap_kauffmanSkeinModule {R : Type*} [CommRing R] (a x : Rˣ)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Φ : Diagram.PD → R) (hΦ : LinkPoly.SatisfiesKauffmanRelations a (x : R) Φ)
    (hloop : ∀ D : Diagram.PD, D.numCrossings + D.loops ≠ 0 →
      Φ D.addLoop = (((x⁻¹ : Rˣ) : R) * ((a : R) + ((a⁻¹ : Rˣ) : R)) - 1) * Φ D) :
    ∃ φ : Skein.KauffmanSkeinModule o R a x →ₗ[R] R,
      φ (kauffmanSkeinModule.toReduced o R a x ∅) = 1 := sorry

end Export
