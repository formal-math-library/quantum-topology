/-
Homeomorphisms of open subsets of the 3-sphere made smooth along a knot.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkRegular
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeLinking

/-!
# Smooth replacement in open subsets of the 3-sphere

A homeomorphism between open subsets of the 3-sphere that carries one smooth knot onto another may
be replaced by a diffeomorphism that does so.

## Main results

* `FurtherTheorems.GraphKnot.exists_diffeomorph_opens`
-/

noncomputable section

open Set Topology Metric Function TopologicalSpace
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphKnot

/-- A knot in an open subset of the 3-sphere has a tube there. -/
theorem exists_tube_restrict (U : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : ∀ i t, K i t ∈ U) :
    Nonempty (Knot.Tube (K.restrict U hK)) := by
  obtain ⟨B, -, -, hB⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K U.isOpen
    (iUnion_subset fun i => range_subset_iff.2 fun t => hK i t)
  obtain ⟨T, hT⟩ := B.exists_forall_mem_of_closedTube_subset hB
  exact ⟨T.restrict U hK hT⟩

/-- **Smooth replacement.**  A homeomorphism between open subsets of the 3-sphere that carries one
smooth knot onto another may be replaced by a diffeomorphism. -/
theorem exists_diffeomorph_opens {U U' : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ i t, K i t ∈ U) (hC : ∀ i t, C i t ∈ U') (h : U ≃ₜ U')
    (hKC : h '' (K.restrict U hK).carrier = (C.restrict U' hC).carrier) :
    ∃ D : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ U', D '' (K.restrict U hK).carrier = (C.restrict U' hC).carrier := by
  obtain ⟨B⟩ := exists_tube_restrict U hK
  obtain ⟨A⟩ := exists_tube_restrict U' hC
  obtain ⟨G, hG, hGr, -⟩ := Knot.Link.exists_regular_of_image_carrier B A h hKC
  obtain ⟨D, hD⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn G
    (K.restrict U hK).isCompact_carrier.isClosed hGr
  exact ⟨D, hD.image_eq.trans hG⟩

end FurtherTheorems.GraphKnot
