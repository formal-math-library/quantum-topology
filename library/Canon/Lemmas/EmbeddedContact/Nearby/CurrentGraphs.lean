/-
The curve of a rigid current as a graph over a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSurface
import Canon.Lemmas.EmbeddedContact.Nearby.NormalGraph
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# The surfaces of a current

A current of index one consists of a curve and of cylinders over closed orbits. Where its structure
is near another one, the curve is a graph over an old curve.

## Main definitions

* `EmbeddedContact.RigidCurrent.toNormalGraph`: the curve of a rigid current.
-/

open Complex EmbeddedContact.Flat FarFloer.Taubes Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

universe u

namespace EmbeddedContact.RigidCurrent

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*} {T : ι → LinearTube e}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set M →₀ ℕ}
  (C : RigidCurrent d α' X E T B η l p m)

/-- The new curve is a graph over the old one. -/
def toNormalGraph (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hX : IsInvariantStructure X) : NormalGraph α J X E where
  __ := C.toRegularCurve
  radius := C.radius
  function := C.function
  contMDiffOn := C.isRigidGraph.contMDiffOn
  exists_lt := C.isRigidGraph.exists_lt
  exists_isNormalBox := C.exists_isNormalBox
  hasComplexPlanes := C.hasComplexPlanes_graph hα hJ hX
  injOn := C.injOn_graph

end EmbeddedContact.RigidCurrent
