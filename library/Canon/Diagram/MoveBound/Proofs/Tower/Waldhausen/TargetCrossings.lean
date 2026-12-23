/-
The edges that cross the surface of a cut of a target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Matched
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopSplitting
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels

/-!
# Crossed edges of a target

The surface of a cut of a target meets a tetrahedron in at most one disc.  So an edge crosses it
if the disc separates its ends, a face has none or two crossed edges, the surface in a tetrahedron
is where the weights on the two sides are one half, and the side of a crossed edge is kept along
slides.

## Main results

* `LowDimensionalTopology.Tower.exists_tetrahedron_of_mem`: the members are the placed tetrahedra.
* `LowDimensionalTopology.Tower.IsTargetCut.isCrossed_iff`: crossed edges of a tetrahedron.
* `LowDimensionalTopology.Tower.IsTargetCut.isMarking`: the crossed edges mark the surface.
* `LowDimensionalTopology.Tower.IsTargetCut.exists_side`: the sides.
* `LowDimensionalTopology.Tower.IsTargetCut.mem_placedBand_zero`: the surface in weights.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open TetrahedralGluing (arcSum edgeCount)

noncomputable section

namespace LowDimensionalTopology.Tower

section Labels

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  (hd : IsTetrahedronList d)
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
include hd hV

/-- The labels of a listed tetrahedron. -/
theorem mem_range_label_iff (t : Fin (tetraList d).length) (v : Fin (d.1 + 1)) :
    v ∈ range (V t) ↔ (v : ℕ) ∈ (tetraList d)[(t : ℕ)] := by
  obtain ⟨k, hk, e⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
  obtain ⟨h4, hnd, hle⟩ := hd k hk
  have hlen : ((tetraList d)[(t : ℕ)]).length = 4 := by
    rw [← e, ← h4]
    refine ((List.perm_ext_iff_of_nodup (nodup_sortLabels _ _) hnd).2 fun u => ?_).length_eq
    rw [mem_sortLabels]
    exact ⟨And.right, fun h => ⟨(hle u h).2, h⟩⟩
  have hget : ∀ b : Fin 4,
      (V t b : ℕ) = ((tetraList d)[(t : ℕ)])[(b : ℕ)]'(by rw [hlen]; exact b.isLt) := fun b => by
    rw [← hV t b, cornerLabel, List.getD_eq_getElem _ _ t.isLt]
    exact List.getD_eq_getElem _ _ _
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, by omega, by rw [← hget b, hb]⟩,
    fun ⟨b, hb, he⟩ => ⟨⟨b, hlen ▸ hb⟩, Fin.ext ((hget _).trans he)⟩⟩

/-- Every member is a placed tetrahedron. -/
theorem exists_tetrahedron_of_mem {l : List ℕ} (hl : l ∈ d.2) :
    ∃ t, ∀ v : Fin (d.1 + 1), v ∈ range (V t) ↔ (v : ℕ) ∈ l := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (mem_tetraList.2 ⟨l, hl, rfl⟩)
  refine ⟨⟨i, hi⟩, fun v => ?_⟩
  rw [mem_range_label_iff hd hV, e, mem_sortLabels]
  exact and_iff_right (Nat.lt_succ_iff.1 v.isLt)

/-- Three labels are in a member exactly when they are in a placed tetrahedron. -/
theorem listFace_iff_exists {a b c : Fin (d.1 + 1)} :
    listFace d a b c ↔ ∃ t, a ∈ range (V t) ∧ b ∈ range (V t) ∧ c ∈ range (V t) := by
  constructor
  · rintro ⟨l, hl, ha, hb, hc⟩
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hV hl
    exact ⟨t, (ht a).2 ha, (ht b).2 hb, (ht c).2 hc⟩
  · rintro ⟨t, ha, hb, hc⟩
    obtain ⟨k, hk, e⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
    have h : ∀ v, v ∈ range (V t) → (v : ℕ) ∈ k := fun v hv => by
      rw [mem_range_label_iff hd hV, ← e, mem_sortLabels] at hv
      exact hv.2
    exact ⟨k, hk, h a ha, h b hb, h c hc⟩

end Labels

section Once

variable {τ : Type} {y : τ × Fin 10 → ℕ} {t : τ}

/-- The gaps of an edge count the discs that separate its ends. -/
theorem edgeGaps_eq_sum_separating (hy : IsDiscNumbers y) {a b : Fin 4} (hab : a ≠ b) :
    edgeGaps y t a b = (∑ k : Fin 7,
      if (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) then y (t, k.castLE (by norm_num))
      else 0) + 1 := by
  obtain ⟨hca, hcb⟩ := thirdCorner_ne a b
  rw [edgeGaps, dif_neg hab]
  simp only [edgeCount, arcSum, ← Finset.sum_add_distrib, ← add_mul]
  rw [Fin.sum_univ_add (a := 7) (b := 3), Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 3)))
    fun i _ => by rw [hy.octagon t _ (by simp), mul_zero], add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show Fin.castAdd 3 k = k.castLE (by norm_num) from rfl,
    arcNumber_add_arcNumber_disc k _ a b hca hcb hab, ite_mul, one_mul, zero_mul]

end Once

namespace IsTargetCut

variable {s j : ℕ} {d : ℕ × List (List ℕ)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsTargetCut s j d V y)
  {t : Fin (tetraList d).length} {k k' : Fin 7}
include hy

/-- A tetrahedron holds one disc at most. -/
theorem eq_of_ne_zero (hk : y (t, k.castLE (by norm_num)) ≠ 0)
    (hk' : y (t, k'.castLE (by norm_num)) ≠ 0) : k = k' := by
  by_contra hne
  obtain ⟨a, b, hab, h, h'⟩ := (by decide : ∀ k k' : Fin 7, k ≠ k' → ∃ a b : Fin 4, a ≠ b ∧
    (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) ∧
    (a ∈ separatedCorners k' ↔ b ∉ separatedCorners k')) k k' hne
  have h2 := hy.once t a b
  rw [edgeGaps_eq_sum_separating hy.numbers.numbers hab] at h2
  have := Finset.add_le_sum (f := fun i : Fin 7 => if (a ∈ separatedCorners i ↔
    b ∉ separatedCorners i) then y (t, i.castLE (by norm_num)) else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ k) (Finset.mem_univ k') hne
  simp only [if_pos h, if_pos h'] at this
  omega

/-- A disc occurs once. -/
theorem eq_one (hk : y (t, k.castLE (by norm_num)) ≠ 0) : y (t, k.castLE (by norm_num)) = 1 := by
  obtain ⟨a, b, hab, h⟩ := (by decide : ∀ k : Fin 7, ∃ a b : Fin 4, a ≠ b ∧
    (a ∈ separatedCorners k ↔ b ∉ separatedCorners k)) k
  have h2 := hy.once t a b
  rw [edgeGaps_eq_sum_separating hy.numbers.numbers hab] at h2
  have := Finset.single_le_sum (f := fun i : Fin 7 => if (a ∈ separatedCorners i ↔
    b ∉ separatedCorners i) then y (t, i.castLE (by norm_num)) else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
  simp only [if_pos h] at this
  omega

/-- The disc of a tetrahedron is the only one. -/
theorem eq_zero_of_ne (hk : y (t, k.castLE (by norm_num)) ≠ 0) (hne : k' ≠ k) :
    y (t, k'.castLE (by norm_num)) = 0 :=
  by_contra fun h => hne (hy.eq_of_ne_zero h hk)

/-- The gaps of the edges at a disc. -/
theorem edgeGaps_of_disc (hk : y (t, k.castLE (by norm_num)) ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    edgeGaps y t a b = if (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) then 2 else 1 := by
  rw [edgeGaps_eq_sum_separating hy.numbers.numbers hab,
    Finset.sum_eq_single k (fun i _ hi => by simp [hy.eq_zero_of_ne hk hi]) (by simp),
    hy.eq_one hk]
  split_ifs <;> rfl

/-- **The crossed edges of a tetrahedron.** -/
theorem isCrossed_iff {a b : Fin 4} : IsCrossed V y (V t a) (V t b) ↔
    ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 ∧
      (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) := by
  constructor
  · rintro ⟨u, i, i', hi, hi', h2⟩
    rw [hy.numbers.edgeGaps_eq u t i i' a b hi hi'] at h2
    have hab : a ≠ b := fun e => by simp [e, edgeGaps_self] at h2
    by_contra hno
    push Not at hno
    rw [edgeGaps_eq_sum_separating hy.numbers.numbers hab, Finset.sum_eq_zero fun k _ => ?_] at h2
    · omega
    · split_ifs with h
      · by_contra hk
        have := hno k hk
        tauto
      · rfl
  · rintro ⟨k, hk, h⟩
    refine ⟨t, a, b, rfl, rfl, ?_⟩
    rw [hy.edgeGaps_of_disc hk (fun e => by simp [e] at h), if_pos h]

/-- The crossed edges of a tetrahedron with a given disc. -/
theorem isCrossed_disc_iff (hk : y (t, k.castLE (by norm_num)) ≠ 0) {a b : Fin 4} :
    IsCrossed V y (V t a) (V t b) ↔ (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) :=
  hy.isCrossed_iff.trans
    ⟨fun ⟨_, hi, h⟩ => hy.eq_of_ne_zero hi hk ▸ h, fun h => ⟨k, hk, h⟩⟩

/-- **The crossed edges mark the surface.** -/
theorem isMarking (hd : IsTetrahedronList d) : IsMarking (listFace d) (IsCrossed V y) where
  swap := fun ⟨l, hl, ha, hb, hc⟩ => ⟨l, hl, hb, ha, hc⟩
  rot := fun ⟨l, hl, ha, hb, hc⟩ => ⟨l, hl, ha, hc, hb⟩
  dup := fun ⟨l, hl, ha, hb, _⟩ => ⟨l, hl, ha, ha, hb⟩
  symm := fun ⟨t, a, b, ha, hb, h⟩ => ⟨t, b, a, hb, ha, edgeGaps_comm t b a ▸ h⟩
  irrefl := fun v ⟨t, a, b, ha, hb, h⟩ => by
    rw [hy.numbers.label_injective t (ha.trans hb.symm), edgeGaps_self] at h
    omega
  even := fun {a b c} hF => by
    obtain ⟨t, ⟨i, rfl⟩, ⟨i', rfl⟩, ⟨i'', rfl⟩⟩ := (listFace_iff_exists hd hy.label).1 hF
    by_cases hex : ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0
    · obtain ⟨k, hk⟩ := hex
      rw [hy.isCrossed_disc_iff hk, hy.isCrossed_disc_iff hk, hy.isCrossed_disc_iff hk]
      tauto
    · push Not at hex
      simp [hy.isCrossed_iff, hex]

/-- **The sides of the crossed edges**, the same along slides. -/
theorem exists_side (hd : IsTetrahedronList d) :
    ∃ pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop,
      (∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b)) ∧
      ∀ p q, IsSlide (listFace d) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2) := by
  obtain ⟨pos, hpos⟩ := hy.two_sided
  have hanti : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b) := by
    rintro a b ⟨t, i, i', rfl, rfl, h2⟩
    obtain ⟨k, hk, h⟩ := hy.isCrossed_iff.1 ⟨t, i, i', rfl, rfl, h2⟩
    by_cases hi : i ∈ separatedCorners k
    · have := (hpos t k i i' hk hi (h.1 hi)).1
      tauto
    · exact (hpos t k i' i hk (by tauto) hi).1
  refine ⟨pos, hanti, ?_⟩
  rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h, h', hcase⟩
  rcases hcase with ⟨rfl, hF⟩ | ⟨rfl, hF⟩
  · obtain ⟨t, ⟨i, rfl⟩, ⟨l, rfl⟩, ⟨l', rfl⟩⟩ := (listFace_iff_exists hd hy.label).1 hF
    obtain ⟨k, hk, hs⟩ := hy.isCrossed_iff.1 h
    have hs' := (hy.isCrossed_disc_iff hk).1 h'
    by_cases hi : i ∈ separatedCorners k
    · exact (hpos t k i l hk hi (hs.1 hi)).2 i l' hi (hs'.1 hi)
    · have := (hpos t k l i hk (by tauto) hi).2 l' i (by tauto) hi
      have := hanti _ _ h
      have := hanti _ _ h'
      tauto
  · obtain ⟨t, ⟨i, rfl⟩, ⟨i', rfl⟩, ⟨l, rfl⟩⟩ := (listFace_iff_exists hd hy.label).1 hF
    obtain ⟨k, hk, hs⟩ := hy.isCrossed_iff.1 h
    have hs' := (hy.isCrossed_disc_iff hk).1 h'
    by_cases hi : i ∈ separatedCorners k
    · exact (hpos t k i l hk hi (hs.1 hi)).2 i' l (by tauto) (hs.1 hi)
    · have := (hpos t k l i hk (by tauto) hi).2 l i' (by tauto) (by tauto)
      have := hanti _ _ h
      have := hanti _ _ h'
      tauto

/-- The level of a disc. -/
theorem discLevel_eq (hk : y (t, k.castLE (by norm_num)) ≠ 0) (w : Fin 4 → ℝ) :
    discLevel y t k w = 2 * ∑ b ∈ (separatedCorners k)ᶜ, w b := by
  have hsum : 2 * ∑ b ∈ (separatedCorners k)ᶜ, w b =
      ∑ b, w b * (if b ∈ separatedCorners k then (0 : ℝ) else 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_sum_compl (separatedCorners k),
      Finset.sum_eq_zero (s := separatedCorners k) fun b hb => by simp [hb], zero_add]
    exact Finset.sum_congr rfl fun b hb => by
      rw [if_neg (Finset.mem_compl.1 hb), mul_comm]
  rw [hsum]
  unfold discLevel
  split_ifs with h4
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hsep : separatedCorners k = {⟨k.val, h4⟩} :=
      (by decide : ∀ (i : Fin 7) (h : i.val < 4), separatedCorners i = {⟨i.val, h⟩}) k h4
    congr 1
    by_cases hb : (⟨k.val, h4⟩ : Fin 4) = b
    · subst hb
      simp [edgeGaps_self, hsep]
    · rw [hy.edgeGaps_of_disc hk hb, if_pos (by simp [hsep, Ne.symm hb]),
        if_neg (by simp [hsep, Ne.symm hb])]
      norm_num
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hmem : b ∈ separatedCorners k ↔ IsNearSide ⟨k.val - 4, by omega⟩ b := by
      have := (by decide : ∀ (i : Fin 7) (c : Fin 4), ¬ i.val < 4 →
        (c ∈ separatedCorners i ↔ (c = 0 ∨ c.val = i.val - 4 + 1))) k b h4
      simpa [IsNearSide] using this
    have hb : y (t, b.castLE (by norm_num)) = 0 := by
      have := hy.eq_zero_of_ne (k' := b.castLE (by norm_num)) hk fun e => h4 (by
        rw [← e]; exact b.isLt)
      exact this
    have hk1 : y (t, ⟨k.val - 4 + 4, by omega⟩) = 1 := by
      rw [← hy.eq_one hk]
      exact congrArg (fun i => y (t, i)) (Fin.ext (by simp; omega))
    by_cases hn : IsNearSide ⟨k.val - 4, by omega⟩ b
    · rw [if_pos hn, if_pos (hmem.2 hn), hb]
      simp
    · rw [if_neg hn, if_neg fun h => hn (hmem.1 h), hb, hk1]
      norm_num

/-- **The surface in weights**: one half on either side of a disc. -/
theorem mem_placedBand_zero {z : Fin (d.1 + 1) → ℝ} : z ∈ placedBand V y {0} ↔
    ∃ (t : Fin (tetraList d).length) (k : Fin 7), y (t, k.castLE (by norm_num)) ≠ 0 ∧
      ∃ w ∈ stdSimplex ℝ (Fin 4), ∑ b ∈ separatedCorners k, w b = 1 / 2 ∧
        placeMap V t w = z := by
  have hhalf : ∀ (k : Fin 7) (w : Fin 4 → ℝ), w ∈ stdSimplex ℝ (Fin 4) →
      (2 * ∑ b ∈ (separatedCorners k)ᶜ, w b = 1 ↔ ∑ b ∈ separatedCorners k, w b = 1 / 2) :=
    fun k w hw => by
      have h := (Finset.sum_add_sum_compl (separatedCorners k) w).trans hw.2
      constructor <;> intro _ <;> linarith
  constructor
  · intro hz
    obtain ⟨t, ⟨w, hw⟩, ⟨k, i, hi, hlev⟩, rfl⟩ := mem_iUnion.1 hz
    have hk : y (t, k.castLE (by norm_num)) ≠ 0 := Nat.ne_zero_of_lt hi
    obtain rfl : i = 0 := by have := hy.eq_one hk; omega
    rw [Set.mem_singleton_iff, hy.discLevel_eq hk, sub_eq_zero, Nat.cast_zero, zero_add] at hlev
    exact ⟨t, k, hk, w, hw, (hhalf k w hw).1 hlev, rfl⟩
  · rintro ⟨t, k, hk, w, hw, h, rfl⟩
    refine mem_iUnion.2 ⟨t, ⟨w, hw⟩, ⟨k, 0, Nat.pos_of_ne_zero hk, ?_⟩, rfl⟩
    rw [Set.mem_singleton_iff, hy.discLevel_eq hk, sub_eq_zero, Nat.cast_zero, zero_add]
    exact (hhalf k w hw).2 h

end IsTargetCut

end LowDimensionalTopology.Tower
