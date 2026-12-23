import Canon.FurtherNotions.HomologousFields

/-!
# Homologous vector fields: one avoided point is enough, statement

Two relative vector fields are homologous in Turaev's sense if every component of the manifold has
a point off which they are homotopic, through fields without zeros that are directed outside the
manifold on the boundary.  The relation `SmoothEulerStructure.Homologous` asks for such a homotopy
off every point.  The two relations agree.
-/

open scoped Manifold

namespace ComparisonTheorems.HomologousFields

/-- **One avoided point is enough.**  Let `M` be a manifold, possibly with boundary, and let `u`
and `v` be relative vector fields on `M`.

1. A vector field on `M` is a relative vector field exactly when it is continuous, has no zeros,
   and is transverse to the boundary and directed outside `M` at every point of the boundary.
2. Each component of `M` has a point off which `u` and `v` are homotopic through such fields
   exactly when they are homotopic through such fields off every point of every component.
3. Let `a` and `b` be points of one component `M₀`, each in the interior or on the boundary.  If
   `u` and `v` are homotopic through such fields on `M₀ ∖ {a}`, then also on `M₀ ∖ {b}`.

It is enough that `M` is Hausdorff and of class `C¹`; it need not be compact, and it may have
corners.

Catalogue: qt-thm-w-std-bridge-3-2-homologous
First proved or stated (we believe): Standard. -/
theorem areHomologous_iff_homologous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
          AreHomotopicOn I (connectedComponent a \ {b}) u v :=
  sorry

end ComparisonTheorems.HomologousFields
