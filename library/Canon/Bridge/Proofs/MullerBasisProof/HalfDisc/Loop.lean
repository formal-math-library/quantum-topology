/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedDiscMap
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A contractible curve of a surface with boundary bounds a disc

This is Epstein's theorem for a surface with boundary, compact or not: a simple closed curve that
is null-homotopic in the surface is the rim of an embedded closed disc.  The existence of the disc
is `Canon.boundsDiscIn_univ_of_injOn_sphere`; here it is stated for the notions
`Surface.IsContractibleCurve` and `Surface.BoundsDisk`.

## Main results

* `Surface.exists_isDiscMap_of_injOn_sphere_halfSpace`: in a space charted over the half-plane, a
  simple closed curve that spans a singular disc is the rim of an embedded disc.
* `Surface.IsContractibleCurve.boundsDisk_halfSpace`: in such a space a contractible curve bounds
  a disc.
-/

open Set Metric Topology

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [SecondCountableTopology S]

/-- A Hausdorff, second countable space charted over the half-plane is a surface with boundary. -/
theorem isTopologicalManifoldWithBoundary_halfSpace :
    Canon.IsTopologicalManifoldWithBoundary 2 S :=
  ⟨inferInstance, inferInstance,
    fun x => ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩⟩

/-- In a surface with boundary, a simple closed curve that spans a singular disc is the rim of an
embedded disc. -/
theorem exists_isDiscMap_of_injOn_sphere_halfSpace {F : ℂ → S}
    (hF : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (sphere 0 1)) :
    ∃ q : ℂ → S, Canon.IsDiscMap q ∧ q '' sphere 0 1 = F '' sphere 0 1 := by
  obtain ⟨q, hq, -, hqr⟩ := (Canon.boundsDiscIn_univ_of_injOn_sphere
    isTopologicalManifoldWithBoundary_halfSpace hF hi).exists_discMap
  exact ⟨q, hq, hqr⟩

/-- **A contractible curve of a surface with boundary bounds a disc.** -/
theorem IsContractibleCurve.boundsDisk_halfSpace {C : Set S} (hC : IsContractibleCurve C) :
    BoundsDisk C := by
  classical
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hn
  let F : ℂ → S := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then g ⟨z, hz⟩ else γ 1
  have hF : ∀ z : closedBall (0 : ℂ) 1, F z = g z := fun z => dif_pos z.2
  have hFc : ContinuousOn F (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun z => (hF z).symm)
  have hFγ : ∀ u : Circle, F u = γ u := fun u => (hF (Circle.toClosedBall u)).trans (hg u)
  have hFim : F '' sphere 0 1 = range γ := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hFγ ⟨z, hz⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, hFγ u⟩
  obtain ⟨q, hq, hqr⟩ := exists_isDiscMap_of_injOn_sphere_halfSpace hFc fun z hz w hw h =>
    congrArg Subtype.val (hγ.injective (((hFγ ⟨z, hz⟩).symm.trans h).trans (hFγ ⟨w, hw⟩)))
  refine ⟨(closedBall (0 : ℂ) 1).domRestrict q, ?_, ?_⟩
  · exact ((continuousOn_iff_continuous_domRestrict.1 hq.continuousOn).isClosedEmbedding
      fun z w h => Subtype.ext (hq.injOn z.2 w.2 h)).isEmbedding
  · rw [← hFim, ← hqr]
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩

end Surface
