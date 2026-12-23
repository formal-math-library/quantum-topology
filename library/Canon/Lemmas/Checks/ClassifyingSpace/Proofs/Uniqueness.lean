import Canon.Lemmas.Checks.ClassifyingSpace
import Canon.Lemmas.Checks.ClassifyingSpace.BasedEquivalence
import Canon.Lemmas.Checks.ClassifyingSpace.CofibredPoint
import Canon.Lemmas.Checks.ClassifyingSpace.UniversalBundle
import Canon.Lemmas.Checks.FrameBundle.ClassifyingPair
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizationCWComplex
import Canon.Models.FurtherNotions.NerveClassifyingSpace

/-!
# The classifying space of a group is unique

Two Hausdorff CW complexes that are Eilenberg–MacLane spaces of type `K(G, 1)` are homotopy
equivalent, for any choice of base points: their universal coverings are universal bundles for the
discrete group `G`, and points of CW complexes are cofibred. The realisation of the nerve of `G` is
such a complex, so every classifying space of `G` is pointed homotopy equivalent to it.

## Main results

* `Checks.ClassifyingSpace.nonempty_basedHomotopyEquiv`: uniqueness of `K(G, 1)`.
* `Checks.ClassifyingSpace.nonempty_basedHomotopyEquiv_nerveClassifyingSpace`: the model by the
  nerve.
-/

open AlgebraicTopology ContinuousMap Set Topology unitInterval
open scoped Topology

namespace Checks.ClassifyingSpace

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  {G : Type} [Group G]

/-- **Eilenberg–MacLane spaces of type `K(G, 1)` are unique**: two Hausdorff CW complexes of this
type are homotopy equivalent as pointed spaces, for any base points. -/
theorem nonempty_basedHomotopyEquiv (hX : IsEilenbergMacLaneOneB G X)
    (hY : IsEilenbergMacLaneOneB G Y) (x₀ : X) (y₀ : Y) :
    Nonempty (BasedHomotopyEquiv x₀ y₀) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨P, _, _, π, hπ, _, hP⟩ := exists_universalBundle hX
  obtain ⟨Q, _, _, ρ, hρ, _, hQ⟩ := exists_universalBundle hY
  have := hρ.isPrincipalBundle.continuousSMul
  obtain ⟨f, hf⟩ := FrameBundle.exists_equivariantMap hπ.isPrincipalBundle hQ
  obtain ⟨e, -⟩ := FrameBundle.exists_homotopyEquiv hπ.isPrincipalBundle hρ.isPrincipalBundle
    hP hQ f hf
  have := hY.1
  exact nonempty_basedHomotopyEquiv_of_homotopyEquiv (cofibred_singleton x₀)
    (cofibred_singleton y₀) e

/-- **Every classifying space is pointed homotopy equivalent to the nerve model**: a Hausdorff CW
complex that is a `K(G, 1)`, with any base point, is homotopy equivalent to the realisation of the
nerve of `G` as a pointed space. -/
theorem nonempty_basedHomotopyEquiv_nerveClassifyingSpace (hX : IsEilenbergMacLaneOneB G X)
    (x₀ : X) : Nonempty (BasedHomotopyEquiv x₀ (nerveClassifyingSpace G).pt) := by
  have : T2Space (nerveClassifyingSpace G).right := SSet.t2Space_toTop
  let _ : CWComplex (univ : Set (nerveClassifyingSpace G).right) :=
    FoundationalLemmas.OmegaExamples.realizationCWComplex _
  exact nonempty_basedHomotopyEquiv hX (FurtherNotions.NerveClassifyingSpace.isEilenbergMacLaneOneB G)
    x₀ _

end Checks.ClassifyingSpace
