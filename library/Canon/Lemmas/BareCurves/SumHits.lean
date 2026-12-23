/-
Lemmas only: the number of hits of a disjoint union of curves.
-/
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.BareCurves.HitNumber
import Canon.Lemmas.BareCurves.HitParts
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum

/-!
# Hits of disjoint unions

Curves that do not meet a four-chain do not matter for the number of hits.

## Main results

* `BareCurves.HasHits.sumElim`: the hits of a disjoint union are those of the parts.
* `BareCurves.hitNumber_sumElim`: the number of hits of a disjoint union.
-/

open Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] {W : Type}
  [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {K K' : Set S} {f : S → Room}
  {g : W → Room} {n : ℤ}

/-- The number of hits can be read on a part of the surface that contains all of them. -/
theorem HasHits.restrict (hK : IsOpen K) (hf : ContinuousOn f K) (hg : Continuous g)
    (h : HasHits o K f g n) (hK' : IsOpen K') (hKK' : K' ⊆ K)
    (h0 : hitSet K f g ⊆ K' ×ˢ univ) : HasHits o K' f g n := by
  obtain ⟨κ, κ', hκ, hκ', h⟩ := h
  have hc : ContinuousOn (fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => f r.1 - g r.2)
      {r | (r.1 : S) ∈ K} :=
    (hf.comp (f := fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (r.1 : S)) (by fun_prop)
      fun _ hr => hr).sub (by fun_prop)
  exact ⟨κ, κ', hκ, hκ', (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_of_subset
    (hK.preimage (by fun_prop)) (hK'.preimage (by fun_prop)) hc (hc.mono fun r hr => hKK' hr) h
    (fun r hr hr0 => (h0 (a := (r.1, r.2)) ⟨⟨hr, r.1.2⟩, r.2.2, sub_eq_zero.1 hr0⟩).1)
    (fun r hr _ => hKK' hr) fun _ _ => rfl⟩

/-- **The hits of a disjoint union** are those of the parts. -/
theorem HasHits.sumElim {f' : S' → Room} {n' : ℤ} (h : HasHits o univ f g n)
    (h' : HasHits o univ f' g n') : HasHits o univ (Sum.elim f f') g (n + n') := by
  have h1 : HasHits o (Sum.inl '' univ) (Sum.elim f f') g n :=
    (hasHits_image_iff isOpen_univ ContMDiff.inl.contMDiffOn Sum.inl_injective.injOn
      (fun p _ => orientation_sum (S := S) (T := S') ▸ Manifold.Orientation.preserves_inl _ _ p)
      fun p _ => Manifold.Orientation.isBoundaryPoint_inl_iff p).2 h
  have h2 : HasHits o (Sum.inr '' univ) (Sum.elim f f') g n' :=
    (hasHits_image_iff isOpen_univ ContMDiff.inr.contMDiffOn Sum.inr_injective.injOn
      (fun p _ => orientation_sum (S := S) (T := S') ▸ Manifold.Orientation.preserves_inr _ _ p)
      fun p _ => Manifold.Orientation.isBoundaryPoint_inr_iff p).2 h'
  rw [image_univ] at h1 h2
  exact range_inl_union_range_inr ▸ h1.add isCompl_range_inl_range_inr.disjoint h2

/-- **The number of hits of a disjoint union**, if one part has no hits. -/
theorem hitNumber_sumElim (hf : Continuous f) {f' : S' → Room} (hf' : Continuous f')
    (hg : Continuous g) (h0 : hitSet univ f g = ∅) :
    hitNumber o univ (Sum.elim f f') g = hitNumber o univ f' g := by
  have h1 (n : ℤ) : HasHits o (Sum.inr '' univ) (Sum.elim f f') g n ↔ HasHits o univ f' g n :=
    hasHits_image_iff isOpen_univ ContMDiff.inr.contMDiffOn Sum.inr_injective.injOn
      (fun p _ => orientation_sum (S := S) (T := S') ▸ Manifold.Orientation.preserves_inr _ _ p)
      fun p _ => Manifold.Orientation.isBoundaryPoint_inr_iff p
  have h2 : hitSet univ (Sum.elim f f') g ⊆ (Sum.inr '' univ) ×ˢ univ := by
    rintro ⟨p | p, w⟩ ⟨hp, hw, h⟩
    · rw [ModelWithCorners.interior_disjointUnion] at hp
      obtain ⟨-, ⟨q, hq, hqp⟩ | ⟨q, -, hqp⟩⟩ := hp
      · exact absurd (h0 ▸ ⟨⟨trivial, Sum.inl_injective hqp ▸ hq⟩, hw, h⟩ : (p, w) ∈ (∅ : Set _)) id
      · exact absurd hqp Sum.inr_ne_inl
    · exact ⟨⟨p, trivial, rfl⟩, trivial⟩
  have h3 (n : ℤ) : HasHits o univ (Sum.elim f f') g n ↔ HasHits o univ f' g n := by
    rw [← h1]
    exact ⟨fun h => h.restrict isOpen_univ (hf.sumElim hf').continuousOn hg
      (isOpenMap_inr _ isOpen_univ) (subset_univ _) h2, fun h => h.mono (subset_univ _) h2⟩
  classical
  exact congrArg (fun P : ℤ → Prop => if h : ∃ n, P n then h.choose else 0)
    (funext fun n => propext (h3 n))

end BareCurves
