/-
Surgery presentations of a knot in an oriented 3-manifold: framed links of the 3-sphere which
are algebraically split, with framings `±1` away from one component.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Manifold.Orientation.Sphere
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Knot.Framing
import Canon.WRT.LinkTrace

/-!
# Surgery presentations of a pair `(M, K)`

Let `K` be a knot in an integral homology sphere `M`, with its `0`-framing.  A surgery
presentation of the pair `(M, K)` is a framed link `K' ∪ L₁ ∪ ⋯ ∪ L_l` of the 3-sphere, which is
algebraically split and whose components `L₁, …, L_l` have the framings `±1`, such that the
surgery on the 3-sphere along `L₁ ∪ ⋯ ∪ L_l` gives `M` and carries the framed knot `K'` to `K`
with its `0`-framing.

## Main definitions

* `DehnSurgery.IsPairPresentation L oM K`: the framed link `L` of the 3-sphere, with its first
  component distinguished, is a surgery presentation of the knot `K` in the oriented 3-manifold
  `(M, oM)`.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

/-- `IsPairPresentation L oM K` says that the framed link `L = K' ∪ L₁ ∪ ⋯ ∪ L_l` of the
3-sphere is a **surgery presentation of the pair** `(M, K)`, where `K` is a knot in the oriented
3-manifold `(M, oM)` and carries the `0`-framing.  The component of `L` with the label `0` is the
distinguished component `K'`, and the component with the label `i`, for `1 ≤ i ≤ l`, is `L_i`;
the number `l` may be zero.

* The link `L` is algebraically split: any two different components of `L` have linking
  number zero.
* Each of the components `L₁, …, L_l` has the framing `1` or `-1`.
* The surgery on the 3-sphere along the framed link `L₁ ∪ ⋯ ∪ L_l` gives `(M, oM)`, with its
  orientation, and carries `K'` onto `K` and the framing of `K'` to the `0`-framing of `K`.

The third condition reads as follows.  There is a tubular neighbourhood `T` of `L` whose
parallels are the framings: the parallel of each component has the framing of that component
as its linking number with the component.  There is a map `φ` of the 3-sphere to `M` which
exhibits `(M, oM)` as the result of the surgery on the 3-sphere, with its standard orientation,
along the solid tori of `T` around `L₁, …, L_l`, with the coefficients `0 / 1`, that is, the
surgery along the parallels of these solid tori; on the complement of `L₁ ∪ ⋯ ∪ L_l` it is the
identification of that complement with its image in the surgered manifold.  The map `φ`
carries the solid torus of `T` around `K'` onto a solid torus in `M`, a tubular neighbourhood
of a knot in `M`, which is zero-framed: its parallel, the image of the parallel of `K'`, is
null-homologous in the complement of its core.  That core, the image of `K'`, is the knot `K`,
as a subset of `M`.

See more: habiro-unified-wrt p.58
See more: habiro-unified-wrt p.58
Convention: a relation, for any oriented smooth 3-manifold and any knot in it: that `M` is an integral homology sphere is not assumed, and `K` enters through its image only, its `0`-framing being a zero-framed tube; the homeomorphism of pairs is the surgery map `φ` of `Manifold3.IsSurgeryMap`. -/
def IsPairPresentation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {l : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1))
    (oM : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) : Prop :=
  (∀ i j, i ≠ j → L.toLink.sphereLinkingNumber i j = 0) ∧
  (∀ i : Fin l, L.framing i.succ = 1 ∨ L.framing i.succ = -1) ∧
  ∃ (T : Knot.Tube L.toLink) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (K₁ : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K₁),
    (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succEmb l)) 0 1 oM φ ∧
    (∀ x, TK 0 x = φ (T 0 x)) ∧ TK.IsZeroFramed ∧ K₁.carrier = K.carrier

end DehnSurgery
