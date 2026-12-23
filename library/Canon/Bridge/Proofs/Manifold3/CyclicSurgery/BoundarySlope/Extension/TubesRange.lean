/-
The loops of the tubed spine of a split come from the surface and the strands.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.BandHom
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Tubes

/-!
# The group of the tubed spine

The spine is the surface with the annuli `2 * j + 1`, `j < num`, so the classes of its loops lie
in any subgroup of the first piece that holds the surface and the strands of that piece.

## Main results

* `CyclicSurgery.Split.tubesOne_eq`
* `CyclicSurgery.Split.loopsIn_tubesOne_le`
-/

open Set Topology Real

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- The spine is the surface with the odd annuli. -/
theorem tubesOne_eq : S.tubesOne =
    S.surface ∪ ⋃ l ∈ (Finset.range S.num).image (2 * · + 1), S.annulus l := by
  refine subset_antisymm ?_ (union_subset_union_right _ (iUnion₂_subset fun l hl => ?_))
  · rintro y (hy | ⟨hy, ⟨u, z⟩, rfl⟩)
    · exact Or.inl hy
    obtain ⟨t₀, ht₀⟩ := S.exists_rimAngle_eq z
    have hn : (0 : ℝ) < 2 * S.num := by exact_mod_cast Nat.mul_pos two_pos S.num_pos
    set t : ℝ := t₀ - ⌊t₀ / (2 * S.num)⌋ * (2 * S.num)
    have h0 : 0 ≤ t := sub_nonneg.2 ((le_div_iff₀ hn).1 (Int.floor_le _))
    have h1 : t < 2 * S.num := by
      have := (div_lt_iff₀ hn).1 (Int.lt_floor_add_one (t₀ / (2 * S.num)))
      linarith
    have hz : S.tubeMap (u, t) = S.torus (u, z) := by
      rw [← ht₀, show S.torus (u, S.rimAngle t₀) = S.tubeMap (u, t₀) from rfl,
        ← S.tubeMap_add u t ⌊t₀ / (2 * S.num)⌋, sub_add_cancel]
    have hmem : S.torus (u, z) ∈ S.annulus ⌊t⌋₊ :=
      ⟨(u, t), ⟨trivial, Nat.floor_le h0, (Nat.lt_floor_add_one t).le⟩, hz⟩
    rcases Nat.even_or_odd ⌊t⌋₊ with he | ⟨j, hj⟩
    · exact Or.inl ⟨hy, S.annulus_subset_pieceTwo he hmem⟩
    · refine Or.inr (mem_iUnion₂.2 ⟨2 * j + 1, Finset.mem_image.2 ⟨j, ?_, rfl⟩, hj ▸ hmem⟩)
      have : ⌊t⌋₊ < 2 * S.num := (Nat.floor_lt h0).2 (by exact_mod_cast h1)
      exact Finset.mem_range.2 (by omega)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    exact subset_inter (S.annulus_subset_pieceOne (odd_two_mul_add_one j))
      (by rintro _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩)

/-- **The spine lies over the surface and the strands.** -/
theorem loopsIn_tubesOne_le [T2Space M] [PathConnectedSpace S.surface] (x₀ : S.surface)
    (H : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)))
    (hd : ∀ d, S.surfaceHomOne x₀ d ∈ H) (hs : ∀ j, S.strandOne x₀ j ∈ H) :
    Compress.loopsIn (show (x₀ : M) ∈ S.tubesOne from Or.inl x₀.2) ≤
      H.map (S.pieceHomOne x₀) := by
  suffices key : ∀ (A : Set M) (hx : (x₀ : M) ∈ A),
      A = S.surface ∪ (⋃ l ∈ (Finset.range S.num).image (2 * · + 1), S.annulus l) →
      Compress.loopsIn hx ≤ H.map (S.pieceHomOne x₀) from key _ _ S.tubesOne_eq
  rintro _ hx rfl _ ⟨g, rfl⟩
  refine Subgroup.mem_map.2
    ⟨_, S.range_surfaceAnnuli_le x₀ H hd hs _ (fun l hl => ?_) ⟨g, rfl⟩, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    exact odd_two_mul_add_one j
  · obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    rfl

end CyclicSurgery.Split

end
