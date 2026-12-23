/-
Every connection over a compact oriented three-manifold is a field.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.ChernSimons.ConnectionPullback
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The boundary field of a connection

A field on a compact oriented three-manifold is a connection together with the field that it induces
on the boundary.  The latter exists for every connection: the restriction of the bundle to the
boundary, with the restricted connection.  By
`ChernSimons.ThreeManifoldField.existsUnique_iso_of_map` every isomorphism of two connections is an
isomorphism of the fields in exactly one way.  So fields are the same as connections.

## Main result

* `ChernSimons.ThreeManifoldField.exists_of_connection`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Every connection is a field.**  A connection on a smooth principal bundle over a compact
oriented three-manifold is the connection of a field: its restriction to the boundary exists. -/
theorem ThreeManifoldField.exists_of_connection {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 3) X) {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
    [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] (hP : P.IsSmooth (𝓡∂ 3) I IP)
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I IP hP Θ) :
    ∃ (W : ThreeManifoldField I G) (f : X ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier)
      (F : P.E ≃ₘ⟮IP, W.IP⟯ W.bundle.E), o.Preserves W.orientation f ∧
        ⇑F ∈ PrincipalBundle.connectionMaps W.connection Θ ∧
          ∀ p, W.bundle.proj (F p) = f (P.proj p) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary X) :=
    BoundaryChart.boundaryChartedSpace 3 X
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary X) := BoundaryChart.isManifold_boundary 3 X
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 3 X
  obtain ⟨oS, hoS⟩ := Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  have : CompactSpace ((𝓡∂ 3).boundary X) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
  have hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary X → X) :=
    BoundaryChart.contMDiff_subtypeVal (n := 3) _ hcs
  obtain ⟨Q, _, _, hQ, A, φ, hA, hφ, hp⟩ := hΘ.exists_pullback hi
  let S : SurfaceField I G :=
    { surface := ⟨(𝓡∂ 3).boundary X, oS⟩
      EQ := EuclideanSpace ℝ (Fin 2) × E
      HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) H
      IQ := (𝓡 2).prod I
      bundle := Q
      isSmooth := hQ
      connection := A
      isConnection := hA }
  let W : ThreeManifoldField I G :=
    { carrier := X
      orientation := o
      EP := EP
      HP := HP
      IP := IP
      bundle := P
      isSmooth := hP
      connection := Θ
      isConnection := hΘ
      boundary := S
      incl := Subtype.val
      contMDiff_incl := hi
      isBoundary := hoS
      restriction := φ
      mem_connectionMaps := hφ
      proj_restriction := hp }
  exact ⟨W, Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _, Orientation.Preserves.id o,
    ⟨contMDiff_id, fun _ _ => rfl, fun q =>
      (congrArg (Θ q ∘L ·) (mfderiv_id (I := IP))).trans (ContinuousLinearMap.comp_id _)⟩,
    fun _ => rfl⟩

end ChernSimons
