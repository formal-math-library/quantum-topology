/-
Based three-manifolds and their diffeomorphisms.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Based three-manifolds

Heegaard Floer homology is natural for closed connected oriented three-manifolds with a chosen
point and the orientation-preserving diffeomorphisms that carry chosen point to chosen point.

## Main definitions

* `FloerAnalysis.BasedThreeManifold`: the objects; `X.SpinClass`: their `Spin^c` structures.
* `FloerAnalysis.BasedDiffeomorphism X X'`: the morphisms.
* `FloerAnalysis.BasedDiffeomorphism.AreIsotopic`: isotopy through morphisms.
* `FloerAnalysis.BasedDiffeomorphism.PushesForward d s s'`: the `Spin^c` structure `s'` is the
  image `d_* s` of `s`.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A *based three-manifold* `(Y, w)`: a closed, connected, oriented smooth three-manifold `Y`
with a point `w` of it.

See more: jtz-naturality-mapping-class p.6
Convention: the underlying type lies in the lowest universe; closed means compact without boundary, and Hausdorff. -/
structure BasedThreeManifold where
  /-- The underlying set of the manifold. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [connectedSpace : ConnectedSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 3) carrier
  /-- The chosen point. -/
  basepoint : carrier

namespace BasedThreeManifold

variable (X : BasedThreeManifold)

instance : TopologicalSpace X.carrier := X.topology

instance : T2Space X.carrier := X.t2Space

instance : CompactSpace X.carrier := X.compactSpace

instance : ConnectedSpace X.carrier := X.connectedSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier := X.chartedSpace

instance : IsManifold (𝓡 3) ∞ X.carrier := X.isManifold

/-- The set of the *`Spin^c` structures* of the manifold: the homology classes of its non-vanishing
vector fields.

See more: ozsvath-szabo-holomorphic-disks p.15
Convention: this is `Manifold.VectorFieldClass` of the underlying manifold, the basepoint playing no part. -/
abbrev SpinClass : Type :=
  Manifold.VectorFieldClass (𝓡 3) X.carrier

end BasedThreeManifold

/-- A *diffeomorphism of based three-manifolds* from `(Y, w)` to `(Y', w')`: an orientation
preserving diffeomorphism from `Y` onto `Y'` that sends `w` to `w'`.

See more: jtz-naturality-mapping-class p.6
Convention: diffeomorphisms are smooth and preserve orientation, as isomorphisms of oriented manifolds do. -/
structure BasedDiffeomorphism (X X' : BasedThreeManifold) where
  /-- The diffeomorphism of the manifolds. -/
  toDiffeomorph : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier
  /-- It preserves orientation. -/
  preserves : X.orientation.Preserves X'.orientation toDiffeomorph
  /-- It carries the chosen point to the chosen point. -/
  map_basepoint : toDiffeomorph X.basepoint = X'.basepoint

namespace BasedDiffeomorphism

variable {X X' : BasedThreeManifold}

noncomputable instance : CoeFun (BasedDiffeomorphism X X') fun _ => X.carrier → X'.carrier :=
  ⟨fun d => d.toDiffeomorph⟩

/-- Two diffeomorphisms of based three-manifolds are *isotopic*: a family of such diffeomorphisms,
smooth in time and point together, joins one to the other.  So the chosen point of the first
manifold goes to that of the second at every time.

See more: jtz-naturality-mapping-class p.6 ; jtz-naturality-mapping-class p.7
Convention: the family is indexed by all real times and its values at the times 0 and 1 are the two maps. -/
def AreIsotopic (d d' : BasedDiffeomorphism X X') : Prop :=
  ∃ Ψ : ℝ → BasedDiffeomorphism X X',
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × X.carrier => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = d x) ∧ ∀ x, Ψ 1 x = d' x

/-- A diffeomorphism of a based three-manifold with itself is *isotopic to the identity*, through
diffeomorphisms fixing the chosen point.

See more: jtz-naturality-mapping-class p.7 -/
def IsIsotopicToId (φ : BasedDiffeomorphism X X) : Prop :=
  ∃ i : BasedDiffeomorphism X X, (∀ x, i x = x) ∧ AreIsotopic i φ

/-- The `Spin^c` structure `s'` of the second manifold is the image `d_* s` of the structure `s`
of the first: some non-vanishing vector field of class `s` is carried by the differential of `d`
to one of class `s'`.

See more: jtz-naturality-mapping-class p.114 ; ozsvath-szabo-holomorphic-disks p.15
Convention: `Spin^c` structures are homology classes of non-vanishing vector fields, and the image is formed on representatives. -/
def PushesForward (d : BasedDiffeomorphism X X')
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier) : Prop :=
  ∃ (u : ∀ q : X.carrier, TangentSpace (𝓡 3) q)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (u' : ∀ q : X'.carrier, TangentSpace (𝓡 3) q)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
    Manifold.VectorFieldClass.mk u hu = s ∧ Manifold.VectorFieldClass.mk u' hu' = s' ∧
      ∀ q, u' (d q) = mfderiv (𝓡 3) (𝓡 3) d q (u q)

end BasedDiffeomorphism

end FloerAnalysis
