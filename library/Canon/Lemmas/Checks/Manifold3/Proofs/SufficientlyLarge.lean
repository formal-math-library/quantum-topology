/-
Sufficiently large 3-manifolds: strongly incompressible surfaces and fundamental groups.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.Incompressible
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Manifold3.Haken

/-!
# Sufficiently large manifolds and Haken manifolds

Thurston (p. 82) says what it means for an irreducible 3-manifold to be sufficiently large: there is
a surface in it that can be compressed neither in the interior nor along the boundary.  Other
authors ask for surfaces that inject on fundamental groups, which gives the same manifolds.  He also
mentions how few irreducible manifolds were known to fail the condition, all of them Seifert fibre
spaces over the sphere with three exceptional fibres.  Here the first remark is proved for
`Manifold3.IsSufficientlyLarge`; for the second there are examples that fail `Manifold3.IsHaken`.

## Main results

* `Checks.SufficientlyLarge.iff_exists_isPi1Injective`: with the stronger kind of surface the same
  manifolds are sufficiently large.
* `Checks.SufficientlyLarge.exists_infinite_fundamentalGroup`: a sufficiently large manifold
  without boundary has an infinite fundamental group.
* `Checks.SufficientlyLarge.not_isHaken_sphereQuotient`: the quotients of the 3-sphere by finite
  groups of unit quaternions, among them the Poincaré sphere, are compact, orientable and
  irreducible, and they are not sufficiently large.
-/

open Set Topology Manifold3
open scoped Manifold Quaternion

noncomputable section

namespace Checks.SufficientlyLarge

/-- **A closed surface with finite fundamental group is a sphere or a projective plane.** -/
theorem sphere_or_isProjectivePlane_of_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (x : X)
    [Finite (FundamentalGroup X x)] :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      Surface.IsProjectivePlane X := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hH : Subsingleton (Bruschlinsky.H1 X) := subsingleton_of_forall_eq 0 fun h =>
    Bruschlinsky.eq_zero_of_loopPairing_eq_zero x h fun a => by
      have ha := congrArg (Bruschlinsky.loopPairing x h) (card_nsmul_eq_zero' (x := a))
      rw [map_nsmul, map_zero, smul_eq_zero] at ha
      exact ha.resolve_left Nat.card_pos.ne'
  obtain ⟨⟨b, g⟩, h, -⟩ := ClosedSurfaces.existsUnique_type X
  cases b with
  | true =>
    replace h : Surface.IsOfType X g 0 0 := by simpa using h
    have h0 := h.finrank_H1.2.2 rfl
    rw [Module.finrank_zero_of_subsingleton] at h0
    obtain rfl : g = 0 := by omega
    exact .inl h.nonempty_homeomorph_sphere
  | false =>
    replace h : Surface.IsNonorientableOfGenus X g := by simpa using h
    have h0 := h.finrank_H1
    rw [Module.finrank_zero_of_subsingleton] at h0
    obtain rfl : g = 1 := by omega
    exact .inr (ClosedSurfaces.isProjectivePlane_iff_isNonorientableOfGenus_one.2 h)

variable {M : Type*} [TopologicalSpace M]

/-- A surface that makes a 3-manifold sufficiently large injects on fundamental groups. -/
theorem isPi1Injective_of_isWitness {S : Set M} (h : IsSufficientlyLarge.IsWitness S) :
    IsPi1Injective S := by
  obtain ⟨-, -, -, h2, hS, -⟩ := h
  obtain ⟨hM, hS2, hbd, hcl, hne, hsph, hproj, hdisc, -⟩ := id hS
  exact (StronglyIncompressible.isIncompressible_iff hM hS2 hbd hcl hne hsph hproj hdisc h2).1 hS

/-- **With strongly incompressible surfaces the same 3-manifolds are sufficiently large**: a
3-manifold is sufficiently large exactly when it contains a compact, connected, two-sided, properly
embedded surface which is no sphere, no projective plane and no disc that moves into the boundary,
which is boundary-incompressible, and whose fundamental group injects. -/
theorem iff_exists_isPi1Injective (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsSufficientlyLarge M ↔ ∃ S : Set M, IsCompact S ∧ IsConnected S ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
      (¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Surface.IsProjectivePlane S ∧
        ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsIsotopicIntoBoundary S)) ∧
      IsPi1Injective S ∧ IsBoundaryIncompressible S := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨hc, hcon, hp, h2, hS, hb⟩ := id h
    obtain ⟨-, hs, hq, hd, -⟩ := (isIncompressible_iff_of_isConnected hcon).1 hS
    exact ⟨S, hc, hcon, hp, h2, ⟨hs, hq, hd⟩, isPi1Injective_of_isWitness h, hb⟩
  · rintro ⟨S, hc, hcon, hp, h2, ⟨hs, hq, hd⟩, hi, hb⟩
    have hcomp : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
      hcon.isPreconnected.connectedComponentIn hx
    obtain ⟨hM', hS2, hbd, hcl⟩ := IsSurfaceIn.of_isProperSubmanifold hM hp
    refine ⟨S, hc, hcon, hp, h2, StronglyIncompressible.isIncompressible hM' hS2 hbd hcl
      hcon.nonempty (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) hi, hb⟩ <;>
      rwa [hcomp x hx]

/-- **A sufficiently large 3-manifold without boundary has an infinite fundamental group**, at
every point of one of its components. -/
theorem exists_infinite_fundamentalGroup (hM : TopManifold.boundary 3 M = ∅)
    (h : IsSufficientlyLarge M) : ∃ x : M, Infinite (FundamentalGroup M x) := by
  obtain ⟨S, h⟩ := h
  have hi := isPi1Injective_of_isWitness h
  obtain ⟨hc, hcon, -, -, hS, -⟩ := h
  obtain ⟨hR, hs, hq, -, -⟩ := (isIncompressible_iff_of_isConnected hcon).1 hS
  obtain ⟨x, hx⟩ := hcon.nonempty
  refine ⟨x, not_finite_iff_infinite.1 fun hfin => ?_⟩
  have hchart := hR.2.1.boundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun y hy => by
    simpa [hM] using hR.2.2.1 y hy)
  choose e he using hchart
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e, chartAt := e, mem_chart_source := he,
      chart_mem_atlas := fun y => mem_range_self y }
  have := hR.2.1.2.1
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 hcon
  have : Finite (FundamentalGroup S ⟨x, hx⟩) := Finite.of_injective _ (hi ⟨x, hx⟩)
  exact (sphere_or_isProjectivePlane_of_finite (⟨x, hx⟩ : S)).elim hs hq

/-- The 3-sphere, as the group of unit quaternions, is irreducible. -/
theorem isIrreducible_unitQuaternions :
    Manifold3.IsIrreducible (Metric.sphere (0 : ℍ[ℝ]) 1) :=
  forall_bicollar_exists_ball_of_homeomorph Quaternion.unitSphereHomeomorph.symm
    fun _ hc => exists_ball_of_bicollar_sphere hc

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere

/-- **Irreducible manifolds that are not sufficiently large**: for every finite group of unit
quaternions the quotient of the 3-sphere is compact, orientable and irreducible, but it is not
sufficiently large, and so it is no Haken manifold. -/
theorem not_isHaken_sphereQuotient (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    CompactSpace (Manifold.OverHalfSpace 3 (SphereQuotient G)) ∧
      Manifold.IsOrientableB (𝓡∂ 3) (Manifold.OverHalfSpace 3 (SphereQuotient G)) ∧
      Manifold3.IsIrreducible (Manifold.OverHalfSpace 3 (SphereQuotient G)) ∧
      ¬ IsSufficientlyLarge (Manifold.OverHalfSpace 3 (SphereQuotient G)) ∧
      ¬ IsHaken (Manifold.OverHalfSpace 3 (SphereQuotient G)) := by
  have := SphereQuotient.isManifold G
  let e := (Manifold.OverHalfSpace.diffeomorph 3 (SphereQuotient G) 1).toHomeomorph
  have hirr : Manifold3.IsIrreducible (SphereQuotient G) :=
    isIrreducible_of_regular_covering (SphereQuotient.isCoveringMap_mk G)
      (SphereQuotient.mk_surjective G) (fun a b hab => by
        obtain ⟨g, hg, rfl⟩ := (SphereQuotient.mk_eq_mk_iff G).1 hab
        exact ⟨Homeomorph.mulLeft g, funext fun x =>
          ((SphereQuotient.mk_eq_mk_iff G).2 ⟨g, hg, rfl⟩).symm, rfl⟩)
      isIrreducible_unitQuaternions
  have hnot : ¬ IsSufficientlyLarge (Manifold.OverHalfSpace 3 (SphereQuotient G)) := fun h => by
    obtain ⟨x, hx⟩ := exists_infinite_fundamentalGroup
      (TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
        ⟨e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm x)), by simp⟩) h
    have := SphereQuotient.finite_fundamentalGroup G (e.symm x)
    exact hx.not_finite (Finite.of_injective _
      (FundamentalGroup.map_homeomorph_bijective e.symm x).injective)
  exact ⟨e.compactSpace, (Manifold.OverHalfSpace.isOrientable_iff 3 _).2
    (SphereQuotient.isOrientable G), forall_bicollar_exists_ball_of_homeomorph e hirr, hnot,
    fun h => hnot h.2.2.2⟩

end Checks.SufficientlyLarge
