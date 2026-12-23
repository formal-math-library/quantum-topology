/-
Lemmas only: compact surfaces have slices of complex structures.
-/
import Canon.Lemmas.BareCurves.ChangedSurface
import Canon.Lemmas.BareCurves.Slice.Near
import Canon.Lemmas.BareCurves.Slice.NearSurfaces
import Canon.Lemmas.BareCurves.Slice.Structures

/-!
# Slices exist

The complex structures of a compact surface with boundary, up to isomorphisms near the identity with
given values at sufficiently many points, are a family with finitely many parameters.

## Main result

* `BareCurves.exists_isSlice`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Double

/-- **A compact surface has a slice**, with inner points `Q` in a given dense set. -/
theorem exists_isSlice {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] [CompactSpace S] {U : Set S} (hU : Dense U) :
    ∃ (Q : Set S) (k : ℕ) (r : ℝ)
      (j : (Fin k → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Q.Finite ∧ Q ⊆ (𝓡∂ 2).interior S ∧ Q ⊆ U ∧ IsSlice Q r j := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨Q, k, j, hQ, hQi, hQU, h0, hj, hj', hb, -, hE⟩ := exists_structures hU
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) subset_rfl fun p =>
      ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty _ isOpen_connectedComponent
        ⟨p, mem_connectedComponent⟩
  obtain ⟨r, hr, hE, D, hD, h⟩ := exists_forall_isExactAt hj hj' hb hQ hQi h0 hE
  refine ⟨Q, k, r, j, hQ, hQi, hQU, hr, h0, hj.contMDiffOn, fun m _ => ?_, ?_, ?_, D, hD, h⟩
  · exact exists_changedSurface (hj.comp (contMDiff_const.prodMk contMDiff_id)) (hj' m)
      (hb.mono fun p hp => hp m)
  · exact fun m hm T _ _ _ θ hθ β hβ hβ' => existsUnique_field hj hj' hb hθ (hE m hm) β hβ hβ'
  · intro m hm T _ _ _ θ hθ O hO A hA D hD
    simpa using exists_near_isomorphism hj hj' hb hθ (hE m hm) hQ hQi hO hD hA.toFinset

end BareCurves
