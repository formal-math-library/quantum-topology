/-
The open parts of log pairs are metrizable and locally contractible.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Projective
import Canon.Lemmas.DeligneWeight.Total.Singular
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# The open parts of log pairs

The open part of a log pair, the complement of the divisor, is an open subset of a real algebraic
set with holomorphic charts.  So it is metrizable and locally contractible.

## Main results

* `FurtherNotions.DeligneWeight.stronglyLocallyContractibleSpace_of_charts`
* `FurtherNotions.DeligneWeight.LogPair.locallyContractibleSpace_openPart`
-/

open Metric Module Set TopologicalSpace Topology
open FurtherNotions.WeightFiltration

noncomputable section

namespace FurtherNotions.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

/-- A space with charts in vector spaces at all points is strongly locally contractible. -/
theorem stronglyLocallyContractibleSpace_of_charts {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ (d : ℕ) (e : OpenPartialHomeomorph X (Fin d → ℂ)), x ∈ e.source) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    obtain ⟨d, e, hx⟩ := h x
    refine Filter.hasBasis_self.2 fun t ht => ?_
    have h1 : e.target ∩ e.symm ⁻¹' t ∈ 𝓝 (e x) :=
      Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx))
        ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
    obtain ⟨r, hr, hrt⟩ := nhds_basis_ball.mem_iff.1 h1
    have : ContractibleSpace (ball (e x) r) :=
      (convex_ball _ _).contractibleSpace (nonempty_ball.2 hr)
    refine ⟨e.symm '' ball (e x) r, ?_, ?_, image_subset_iff.2 (hrt.trans inter_subset_right)⟩
    · have h2 := e.symm.image_mem_nhds (e.map_source hx) (ball_mem_nhds (e x) hr)
      rwa [e.left_inv hx] at h2
    · exact (e.symm.homeomorphOfImageSubsetSource (hrt.trans inter_subset_left)
        rfl).contractibleSpace_iff.1 this

namespace LogPair

variable (P : LogPair)

/-- The open part of a log pair is open. -/
theorem isOpen_openPart : IsOpen P.openPart := isOpen_iff_mem_nhds.2 fun x hx => by
  obtain ⟨d, e, hxe, he⟩ := exists_isHolomorphicChart P.variety.isNonsingular x
  obtain ⟨e', T, -, hxe', h0, hT⟩ := exists_isHolomorphicChart_crossing P.isNormalCrossing he hxe
  filter_upwards [e'.open_source.mem_nhds hxe'] with y hy hyD
  obtain ⟨j, hj, -⟩ := (hT y hy).1 hyD
  exact hx ((hT x hxe').2 ⟨j, hj, congrFun h0 j⟩)

/-- The open part of a log pair is metrizable. -/
instance : MetrizableSpace P.inclusion.left := by
  obtain ⟨n, p, -, ⟨e⟩⟩ := P.variety.isZariskiClosed.exists_homeomorph_zeroSet (finBasis ℂ _)
  exact (e.isEmbedding.comp IsEmbedding.subtypeVal).metrizableSpace

/-- The open part of a log pair is locally contractible. -/
theorem locallyContractibleSpace_openPart : LocallyContractibleSpace P.inclusion.left := by
  have : StronglyLocallyContractibleSpace P.variety.points :=
    stronglyLocallyContractibleSpace_of_charts fun x =>
      let ⟨d, e, hx, _⟩ := exists_isHolomorphicChart P.variety.isNonsingular x
      ⟨d, e, hx⟩
  have := P.isOpen_openPart.stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible (X := P.openPart)

end LogPair

end FurtherNotions.DeligneWeight
