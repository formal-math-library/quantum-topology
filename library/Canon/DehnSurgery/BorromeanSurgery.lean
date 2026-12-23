/-
The integral homology spheres obtained from the 3-sphere by surgery along the Borromean rings.
-/
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold.Orientation.Sphere
import Canon.Knot.Framing
import Canon.Lemmas.Knot.BorromeanRings

/-!
# Surgery along the Borromean rings

Let `A₁`, `A₂`, `A₃` be the components of the Borromean rings in the 3-sphere.  For integers
`i`, `j`, `k`, the 3-manifold `M_{i,j,k}` is the result of the Dehn surgery on the 3-sphere along
`A₁`, `A₂`, `A₃` at once, with the surgery coefficients `-1/i`, `-1/j`, `-1/k`.  It is an
integral homology sphere.

## Main definitions

* `DehnSurgery.IsBorromeanSurgery i j k oM`: the oriented 3-manifold `(M, oM)` is the result
  `M_{i,j,k}` of this surgery.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

/-- `IsBorromeanSurgery i j k oM` says that the oriented 3-manifold `(M, oM)` is the manifold
`M_{i,j,k}` **obtained from the 3-sphere by surgery along the Borromean rings** with the surgery
coefficients `-1/i`, `-1/j`, `-1/k` on the three components `A₁`, `A₂`, `A₃`.

In full: the Borromean rings are the link `Knot.borromeanRings` of the unit sphere of `ℝ⁴`, whose
components have the labels `0`, `1`, `2`.  There is a tubular neighbourhood `T` of this link
which is zero-framed, that is, the parallel of each component is null-homologous in the
complement of that component, such that `(M, oM)` is obtained from the 3-sphere, with its
standard orientation, by oriented Dehn surgery along `T` with the coefficients `-1 / i`,
`-1 / j`, `-1 / k`: the meridian disc of the new solid torus at the first component is bounded
by a curve which winds `-1` times around that component and `i` times along it, and likewise at
the other two components with `j` and `k`.  For `i = 0` the coefficient is `-1 / 0`, the slope
of the meridian, and the surgery does nothing at that component.

See more: habiro-unified-wrt p.56
See more: habiro-unified-wrt p.56
Convention: a relation on oriented smooth 3-manifolds, not a construction; a coefficient `p/q` refers to the meridian and the null-homologous parallel of each component, in a tube that preserves the orientation `Manifold.sphereOrientation 3` of the 3-sphere; `-1/0` is the slope of the meridian. -/
def IsBorromeanSurgery (i j k : ℤ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ T : Knot.Tube Knot.borromeanRings, T.IsZeroFramed ∧
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -1) ![i, j, k] oM

end DehnSurgery
