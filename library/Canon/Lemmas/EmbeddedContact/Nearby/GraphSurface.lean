/-
The graph over a holomorphic curve that is a rigid curve of a nearby structure.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCriterion
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents

/-!
# The graph of a rigid curve

A rigid current consists of a curve that is the graph of a function over a holomorphic curve of
another structure, and of cylinders over closed orbits. The graph and the curve are the same
surface.

## Main results

* `EmbeddedContact.RigidCurrent.image_graph`: the image of the graph.
* `EmbeddedContact.RigidCurrent.injOn_graph`: the graph is embedded.
* `EmbeddedContact.RigidCurrent.hasComplexPlanes_graph`: its tangent planes are complex lines.
-/

open FarFloer.Taubes Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.RigidCurrent

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*} {T : ι → LinearTube e}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set M →₀ ℕ}
  (C : RigidCurrent d α' X E T B η l p m)

/-- **The image of the graph** is the new curve. -/
theorem image_graph : (C.graph E C.function).map '' C.curve.interior = C.graphCurve.image := by
  rw [Parametrisation.image, ← C.bijOn.image_eq, image_image]
  exact image_congr fun z hz => (C.isCarried.map_apply z hz).symm

/-- **The graph is embedded.** -/
theorem injOn_graph : InjOn (C.graph E C.function).map C.curve.interior := fun z hz z' hz' h =>
  C.bijOn.injOn hz hz' (C.injOn (C.bijOn.mapsTo hz) (C.bijOn.mapsTo hz') (by
    rwa [C.isCarried.map_apply z hz, C.isCarried.map_apply z' hz']))

/-- **The tangent planes of the graph** are complex lines. -/
theorem hasComplexPlanes_graph (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hX : IsInvariantStructure X) : HasComplexPlanes X (C.graph E C.function) := by
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨ψ, k, -, hframe⟩ := C.isFramedCurve.exists_isLineFrame
  obtain ⟨r, hr, hfr⟩ := C.isRigidGraph.exists_lt
  intro z hz
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  have h1 : ‖C.function (κ j ζ)‖ < C.radius := ((norm_fst_le _).trans (hfr _ hz)).trans_lt hr
  exact (forall_exists_eq_curveDeriv_iff hX.apply_apply ((contMDiffAt_constantMove hα hJ
    C.isFramedCurve.isCurve.2.2.2.2.1 hframe.isSmoothAlong hz
    ((hbox j).contMDiffAt hζ h1)).mdifferentiableAt (by simp))
    ((C.isRigidGraph.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt
      (by simp)) hz (C.isFramedCurve.isSurfaceField.ne_zero _ hz)
    ((hbox j).isInvertible_normalDeriv hζ h1)).2 (C.isRigidGraph.operator_eq _ hz)

end EmbeddedContact.RigidCurrent
