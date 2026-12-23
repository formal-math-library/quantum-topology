import Canon.Topology.Category.TopCat.SmallObject
import Mathlib.Analysis.InnerProductSpace.PiL2

open Topology

namespace HT.Witnesses.Topology.Category.TopCat.SmallObject

/-- Every embedding into a T1 space is a relative T1 inclusion: for `b` outside the image, the
open set `B ∖ {b}` contains the image of every open subset of `A`. -/
theorem isRelativeT1Inclusion_of_isEmbedding {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [T1Space B] {f : A → B} (hf : IsEmbedding f) :
    IsRelativeT1Inclusion f where
  isEmbedding := hf
  exists_isOpen_image_subset_notMem U _ b hb := by
    refine ⟨{b}ᶜ, isOpen_compl_singleton, ?_, fun h => h rfl⟩
    rintro _ ⟨a, _, rfl⟩ (h : f a = b)
    exact hb ⟨a, h⟩

/-- The inclusion of the unit circle into the closed unit disc of the Euclidean plane,
`S¹ → D²`, is a relative T1 inclusion: it is an embedding, and the disc is T1 (a metric
space). This is the boundary inclusion `|∂Δ²| → |Δ²|` up to homeomorphism.
Original citation: Riehl, Categorical Homotopy Theory, §14.5.
See more: Dugger, Isaksen, Hypercovers in topology, arXiv:math/0111287, Appendix A, definition before
Lemma A.2; Lemma A.2.
Catalogue: ht-def-relative-t1-inclusion. -/
theorem isRelativeT1Inclusion_circle_disc :
    IsRelativeT1Inclusion
      (Set.inclusion (Metric.sphere_subset_closedBall :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Metric.closedBall 0 1)) :=
  isRelativeT1Inclusion_of_isEmbedding (IsEmbedding.inclusion _)

end HT.Witnesses.Topology.Category.TopCat.SmallObject
