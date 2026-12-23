import Canon.GukovManolescu.PlumbedKnot

/-!
# Plumbed knot complements

A plumbing tree with a distinguished vertex presents a knot in the plumbed manifold of its other
vertices.  The exterior of this knot is a 3-manifold with torus boundary, and the tree also gives
two curves on the boundary torus: the meridian of the knot and the longitude that the weight of the
distinguished vertex prescribes.  A tube around the knot holds all of this at once: its exterior is
the 3-manifold, and it parametrises the boundary torus.

## Main definitions

* `FurtherTheory.IsPlumbedKnotComplement Γ v₀ o U`: the exterior of the tube `U` in `(M, o)`, with
  the boundary parametrised by `U`, is the knot complement `Y(Γ, v₀)`.
-/

open scoped Manifold ContDiff

namespace FurtherTheory

/-- The tube `U` around a knot in the oriented 3-manifold `(M, o)` cuts out the **plumbed knot
complement** `Y(Γ, v₀)` of the tree `Γ` with distinguished vertex `v₀`, together with the
parametrisation of its boundary.  Here `M` is the plumbed manifold of the other vertices: it comes
from the 3-sphere by a surgery `φ` along the components of these vertices in the framed plumbing
link of `Γ`.  The surgery leaves the component of `v₀` alone and carries its solid torus onto that
of `U`, point by point.  So the exterior of `U` is the complement of the knot that this component
becomes; the meridian of `U` is the meridian of the knot, and the parallel of `U` is the longitude
of the graph framing, the image of a parallel with the weight of `v₀` as linking number.  Such a
tube exists for every tree and vertex (`FurtherTheory.exists_isPlumbedKnotComplement_of_isTree`),
and it is unique up to an orientation-preserving diffeomorphism
(`FurtherTheory.IsPlumbedKnotComplement.iff_exists_diffeomorph_eq`), which does not depend on the
orientation of the curves: some diffeomorphism reverses the meridian and the longitude together
(`FurtherTheory.IsPlumbedKnotComplement.exists_inversion`).

Convention: plumbed manifolds are defined up to diffeomorphism, so `M` is any oriented manifold that the surgery gives; the parametrised torus boundary is that of the tube, and only the closed solid torus of the tube counts; meridian and longitude may both be reversed; `v₀` may have any degree. 

See more: gukov-manolescu-two-variable-series p.27 -/
def IsPlumbedKnotComplement {s : ℕ} (Γ : Plumbing.Graph (s + 1)) (v₀ : Fin (s + 1)) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K) : Prop :=
  ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1))
    (T : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
    Plumbing.IsPlumbingLink Γ T ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
        (T.sublink (Fin.succAboveEmb v₀)) 0 1 o φ ∧
      ∀ t w, ‖w‖ ≤ 1 → U 0 (t, w) = φ (T v₀ (t, w))

end FurtherTheory
