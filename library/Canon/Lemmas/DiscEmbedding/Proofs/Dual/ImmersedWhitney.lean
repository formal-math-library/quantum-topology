/-
The Whitney move of a map along an immersed disc.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DomainImplant
import Canon.Lemmas.DiscEmbedding.Proofs.WhitneyMove

/-!
# The Whitney move along an immersed disc

Let `q` be a local diffeomorphism of an open neighbourhood `O` of the Whitney disc, which may cross
itself in the manifold. If a piece of a map `g` is seen by `q` in the second sheet and the only
points of `O` over a closed set `F` are those of the first sheet, the Whitney move of the model,
implanted in that piece of the domain of `g`, makes the piece miss `F`. It takes place inside
`q '' O`, so whatever misses `q '' O` is missed by the whole motion.

## Main results

* `DiscEmbedding.exists_immersedWhitneyMove`: the move.
-/

open Set Function Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- **The Whitney move along an immersed disc.** The piece `U` of the domain lifts into the
second sheet and meets the disc in a compact set; after the move the smaller piece `U'`, which
still holds these points, misses `F`. -/
theorem exists_immersedWhitneyMove {q : ℂ × ℂ → M} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hD : whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ O) {F : Set M} (hF : ∀ p ∈ O, q p ∈ F → p ∈ sheet)
    {g : Y → M} {U : Set Y} {ι : Y → ℂ × ℂ} (hι : IsLiftOn q O g U ι)
    (hsheet : ∀ y ∈ U, ι y ∈ sheet')
    (hA : IsCompact {y | y ∈ U ∧ ι y ∈ whitneyDisc ×ˢ ({0} : Set ℂ)}) :
    ∃ (C : Set (ℂ × ℂ)) (Θ : ℝ → ℂ × ℂ → ℂ × ℂ) (U' K : Set Y),
      IsCompact C ∧ C ⊆ O ∧ ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      IsLiftOn q O g U' ι ∧ IsCompact K ∧ K ⊆ U' ∧ U' ⊆ U ∧
      {y | y ∈ U ∧ ι y ∈ whitneyDisc ×ˢ ({0} : Set ℂ)} ⊆ U' ∧
      (∀ y ∈ U', y ∉ K → ∀ᶠ p in 𝓝 (ι y), ∀ t, Θ t p = p) ∧
      (∀ t, ∀ y ∈ U', Θ t (ι y) ∈ O) ∧
      ∀ y ∈ U', q (Θ 1 (ι y)) ∉ F := by
  set D : Set (ℂ × ℂ) := whitneyDisc ×ˢ ({0} : Set ℂ) with hDdef
  obtain ⟨K', hK', hAK', hK'U⟩ := exists_compact_between hA hι.isOpen fun y hy => hy.1
  have hιK' : ContinuousOn ι K' := hι.continuousOn.mono hK'U
  have hedge : IsClosed (ι '' (K' \ interior K')) :=
    ((hK'.diff isOpen_interior).image_of_continuousOn (hιK'.mono sdiff_subset)).isClosed
  have hDedge : D ⊆ O \ ι '' (K' \ interior K') := fun p hp => ⟨hD hp, by
    rintro ⟨y, hy, rfl⟩
    exact hy.2 (hAK' ⟨hK'U hy.1, hp⟩)⟩
  obtain ⟨C, Θ, hC, hCN, hΘ, h0, hadd, hfix, hdisj⟩ :=
    exists_whitneyMove (hO.sdiff hedge) hDedge
  have hback : ∀ t x, Θ (-t) (Θ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  have hmaps : ∀ t, ∀ z ∈ O, Θ t z ∈ O := by
    intro t z hz
    by_contra hc
    have h1 := hback t z
    rw [hfix (-t) _ fun h => hc (hCN h).1] at h1
    exact hc (h1.symm ▸ hz)
  set K := K' ∩ ι ⁻¹' C with hKdef
  have hKU : K ⊆ interior K' := fun y hy => by
    by_contra hy'
    exact (hCN hy.2).2 ⟨y, ⟨hy.1, hy'⟩, rfl⟩
  have hU'U : interior K' ⊆ U := interior_subset.trans hK'U
  refine ⟨C, Θ, interior K', K, hC, fun x hx => (hCN hx).1, hΘ, h0, hadd, hfix,
    hι.mono isOpen_interior hU'U,
    hK'.of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed hιK' hK'.isClosed hC.isClosed) inter_subset_left,
    hKU, hU'U, hAK', fun y hy hyK => ?_,
    fun t y hy => hmaps t _ (hι.mapsTo (hU'U hy)), fun y hy hyF => ?_⟩
  · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hyK ⟨interior_subset hy, h⟩]
      with p hp t
    exact hfix t p hp
  exact disjoint_left.1 hdisj (mem_image_of_mem _ (hsheet y (hU'U hy)))
    (hF _ (hmaps 1 _ (hι.mapsTo (hU'U hy))) hyF)

end DiscEmbedding
