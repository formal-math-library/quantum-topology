/-
The outer involution, the Weyl group at the punctures and the rotation of special points.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Canon.TopManifold.Boundary

/-!
# Birational symmetries of the moduli space of framed local systems

For a compact surface `M` with marked points `P`, those inside are punctures and those on the
boundary special points.  Goncharov and Shen use three kinds of birational automorphisms of the
moduli space of framed `PGL_m` local systems; each is given here as the relation between a framed
local system and its images.

## Main definitions

* `FockGoncharov.IsDualSystem L L'`: `L'` is the image of `L` under the involution `*`.
* `FockGoncharov.IsWeylImage w L L'`: `L'` is the image of `L` under `w`, an element of the Weyl
  group at every puncture.
* `FockGoncharov.IsRotationImage T L L'`: `L'` is the image of `L` under the clockwise rotation
  of the special points by one.
* `FockGoncharov.IsComponentRotationImage T x L L'`: the same for the special points on the
  boundary component of `x` alone.
-/

open Filter Topology Surface
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- `L'` is the **dual** of the framed local system `L`, its image under the involution `*`: the
parallel transports are the inverse transposes of those of `L`, and near every marked point the
flag is the dual flag.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
Convention: a representative of the image; every other image is isomorphic to it. -/
def IsDualSystem (L L' : FramedLocalSystem K m P) : Prop :=
  (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
    transport L'.localSystem γ = contragredient (transport L.localSystem γ)) ∧
  ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), IsDualFlag (L.flag p z) (L'.flag p z)

/-- `L'` is an image of `L` under the element `w` of the product of the Weyl groups `S_m` over the
punctures: the local system is unchanged, so are the flags at the special points, and at every
puncture `p` the new flag, invariant as is every framing, is in relative position `w p` to the
old one.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
Convention: punctures are the marked points off the boundary of the surface M and the values of w elsewhere play no role; where the monodromy about each puncture is regular semisimple there is exactly one image up to germs. -/
def IsWeylImage (w : P → Equiv.Perm (Fin m)) (L L' : FramedLocalSystem K m P) : Prop :=
  L'.localSystem = L.localSystem ∧
    ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)),
      ((p : M) ∈ TopManifold.boundary 2 M → L'.flag p z = L.flag p z) ∧
      ((p : M) ∉ TopManifold.boundary 2 M → HasRelativePosition (L.flag p z) (L'.flag p z) (w p))

/-- `L'` is the image of `L` under the **rotation** `r`: the local system and the flags at the
punctures are unchanged, and the flag of each special point is carried along the boundary, with
that point, to the next special point clockwise.  On a boundary side of a face of `T` from the
corner `k` to the corner `k + 1` the clockwise neighbour of the second end is the first, so the
new flag at the first end is the old one at the second end, transported along the side.  The
triangulation serves only to name the boundary intervals and the orientation: triangulations
oriented alike give the same images.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
See more: goncharov-shen-donaldson-thomas-trasnsformations p.3
Convention: faces of T fix the orientation, counterclockwise from corner 0 to 1 to 2; each boundary component is rotated clockwise, framings pushed forward by it; p.5 says the sense prescribed by the orientation, p.3 clockwise, followed here: on a disc against the boundary orientation that the faces induce. -/
def IsRotationImage {F E : Type*} (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L L' : FramedLocalSystem K m P) : Prop :=
  L'.localSystem = L.localSystem ∧
  (∀ p : P, (p : M) ∉ TopManifold.boundary 2 M →
    ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L'.flag p z = L.flag p z) ∧
  ∀ f k, T.IsBoundaryEdge (T.side f k) → ∃ G : Flag K m,
    IsCornerFlag T L f (k + 1) (triangleMid k) G ∧ IsCornerFlag T L' f k (triangleMid k) G

/-- `L'` is the image of `L` under the rotation by one of the special points on a single boundary
component, that of `x`: the flags at the marked points off this component are unchanged, and on
each boundary interval in it the new flag at the first end is the old one at the second, as for
`FockGoncharov.IsRotationImage`, which is the product of these rotations over the components.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
Convention: the component is given by any of its points x, and for x off the boundary no flag moves; the sense is clockwise, as for the product, against the boundary orientation that the faces of T induce. -/
def IsComponentRotationImage {F E : Type*}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (x : M)
    (L L' : FramedLocalSystem K m P) : Prop :=
  L'.localSystem = L.localSystem ∧
  (∀ p : P, (p : M) ∉ connectedComponentIn (TopManifold.boundary 2 M) x →
    ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L'.flag p z = L.flag p z) ∧
  ∀ f k, T.IsBoundaryEdge (T.side f k) →
    (T.faceMap f (triangleMid k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x →
    ∃ G : Flag K m,
      IsCornerFlag T L f (k + 1) (triangleMid k) G ∧ IsCornerFlag T L' f k (triangleMid k) G

end FockGoncharov
