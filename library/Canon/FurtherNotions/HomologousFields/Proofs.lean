/-
Relative vector fields that are homotopic off one point of each component: proof.
-/
import Canon.Lemmas.ComparisonTheorems.HomologousFields.AvoidedPoint
import Canon.FurtherNotions.HomologousFields.Statements

/-!
# Homologous vector fields: one avoided point is enough, proof

The avoided point of a homotopy is moved by `AreHomotopicOn.of_mem_connectedComponent`; the two
relations then agree.
-/

open SmoothEulerStructure
open scoped Manifold

namespace ComparisonTheorems.HomologousFields

/-- Two relative vector fields on a manifold `M`, boundary and corners allowed, are homotopic off
one point of each component, through fields without zeros that are directed outside `M` on the
boundary, exactly when they are so off every point; and if they are so on a component without its
point `a`, then also on this component without any other of its points `b`; relative vector fields
are the continuous fields without zeros that are directed outside `M` on the boundary; proved.

Route: the source states no proof.  The relation off every point gives the relation off one point
at once.  For the converse the avoided point is moved inside a small convex body `N` of a chart (a
ball or a half-ball for a manifold with boundary): the homotopy is kept outside `N` and extended
over `N` without `b` along a retraction of this set to the frontier of `N`
(`ComparisonTheorems.EulerStructure.exists_homotopy_of_mem_connectedComponent`), outward vectors at a
boundary point forming a convex set; a component being connected, every point of it is reached.
Departures: the manifold need not be compact, is only asked to be `C¹`, and may have corners. -/
theorem areHomologous_iff_homologous_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
    {u v : ∀ x : M, TangentSpace I x} (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hv : SmoothEulerStructure.IsRelativeVectorField I v) :
    (∀ w : ∀ x : M, TangentSpace I x, SmoothEulerStructure.IsRelativeVectorField I w ↔
      Continuous (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧ (∀ x, w x ≠ 0) ∧
        ∀ x ∈ I.boundary M, IsDirectedOutside I x (w x)) ∧
    (AreHomologous I u v ↔ SmoothEulerStructure.Homologous I u v) ∧
      ∀ a b : M, b ∈ connectedComponent a →
        AreHomotopicOn I (connectedComponent a \ {a}) u v →
          AreHomotopicOn I (connectedComponent a \ {b}) u v := by
  refine ⟨fun w => ⟨fun h => ⟨h.1, h.2.1, fun x hx => ⟨hx, h.2.2 x hx⟩⟩,
      fun h => ⟨h.1, h.2.1, fun x hx => (h.2.2 x hx).2⟩⟩,
    ⟨fun h => h.homologous hu hv, fun h z => ?_⟩,
    fun a b hb h => h.of_mem_connectedComponent hu hv hb⟩
  exact ⟨z, mem_connectedComponent, homologous_iff_areHomotopicOn.1 h z⟩

end ComparisonTheorems.HomologousFields
