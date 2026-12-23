import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.BoxTraversal
import Canon.Lemmas.Braid.StrandTraversal

/-!
# Straight strands added on the right, and the short-circuit position

A braid word on `n` strands is also a word on more strands. Its geometric braid on `m ≥ n`
strands consists of the geometric braid on `n` strands and of `m - n` vertical segments. Hence a
knot in short-circuit position for a word on `2 * k + 1` strands read on `2 * k + 3` strands is in
short-circuit position for the word itself: the two vertical segments, the arc between their
tops and the arcs at their bottoms make up the arc from the bottom of the strand `2 * k` to the top
of the strand `0`.

## Main results

* `Braid.strand_map_castLE_of_lt`, `Braid.strand_map_castLE_of_le`: the strands of a word read on
  more strands.
* `Braid.geometricBraid_map_castLE_inter`: its geometric braid meets the smaller box in the
  geometric braid of the word.
* `Braid.IsShortCircuitClosure.InPosition.of_map_castLE`: the statement on the short-circuit
  position.
* `Braid.IsShortCircuitClosure.InPosition.of_natWord_eq`: the same for any number of pairs of
  added strands, for two words with the same letters.
-/

open scoped Manifold
open Set

namespace Braid

open Traversal BoxTraversal

variable {n m : ℕ}

/-- Where a word on `n` strands is read on `m ≥ n` strands, the first `n` strands are those of
the word. -/
theorem strand_map_castLE_of_lt (h : n - 1 ≤ m - 1) (w : List (Fin (n - 1) × Bool)) (j : Fin m)
    (hj : j.val < n) (τ : ℝ) :
    strand (w.map (Prod.map (Fin.castLE h) id)) j τ = strand w ⟨j.val, hj⟩ τ := by
  induction w generalizing j τ with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, strand_cons, strand_cons]
    have ha : a.1.val + 1 < n := by
      have := a.1.isLt
      omega
    split_ifs with hτ
    · simp [halfTurn]
    · have hval : (BraidGroup.adjSwap m (Prod.map (Fin.castLE h) id a).1 j).val =
          (BraidGroup.adjSwap n a.1 ⟨j.val, hj⟩).val := by
        by_cases h1 : j.val = a.1.val
        · rw [adjSwap_val_left _ (k := j) (by simpa using h1),
            adjSwap_val_left _ (k := ⟨j.val, hj⟩) h1]
          rfl
        · by_cases h2 : j.val = a.1.val + 1
          · rw [adjSwap_val_right _ (k := j) (by simpa using h2),
              adjSwap_val_right _ (k := ⟨j.val, hj⟩) h2]
            rfl
          · rw [adjSwap_val_other _ (k := j) (by simpa using h1) (by simpa using h2),
              adjSwap_val_other _ (k := ⟨j.val, hj⟩) h1 h2]
      have hlt : (BraidGroup.adjSwap m (Prod.map (Fin.castLE h) id a).1 j).val < n := by
        rw [hval]
        exact (BraidGroup.adjSwap n a.1 ⟨j.val, hj⟩).isLt
      rw [ih _ hlt]
      congr 1
      exact Fin.ext hval

/-- Where a word on `n` strands is read on `m ≥ n` strands, the strands from the `n`-th on are
straight. -/
theorem strand_map_castLE_of_le (h : n - 1 ≤ m - 1) (w : List (Fin (n - 1) × Bool)) (j : Fin m)
    (hj : n ≤ j.val) (τ : ℝ) :
    strand (w.map (Prod.map (Fin.castLE h) id)) j τ = (j.val : ℂ) := by
  induction w generalizing j τ with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, strand_cons]
    have ha : a.1.val + 1 < n := by
      have := a.1.isLt
      omega
    have h1 : j.val ≠ (Prod.map (Fin.castLE h) id a).1.val := by
      show j.val ≠ a.1.val
      omega
    have h2 : j.val ≠ (Prod.map (Fin.castLE h) id a).1.val + 1 := by
      show j.val ≠ a.1.val + 1
      omega
    split_ifs with hτ
    · exact halfTurn_other _ h1 h2 τ
    · have hval := adjSwap_val_other _ (k := j) h1 h2
      rw [ih _ (by rw [hval]; exact hj), hval]

/-- The geometric braid of a word on `n` strands read on `m ≥ n` strands meets the box of the
braids on `n` strands exactly in the geometric braid of the word. -/
theorem geometricBraid_map_castLE_inter (h : n - 1 ≤ m - 1) (hnm : n ≤ m)
    (w : List (Fin (n - 1) × Bool)) :
    geometricBraid (w.map (Prod.map (Fin.castLE h) id)) ∩ braidBox n = geometricBraid w := by
  refine Set.ext fun p => ⟨?_, fun hp => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨j, s, hs0, hs1, rfl⟩, hb⟩
    rcases Nat.lt_or_ge j.val n with hj | hj
    · refine ⟨⟨j.val, hj⟩, s, hs0, hs1, ?_⟩
      rw [List.length_map, strand_map_castLE_of_lt h w j hj]
    · exfalso
      rw [List.length_map, strand_map_castLE_of_le h w j hj] at hb
      have h2 : ((j.val : ℂ)).re ≤ (n : ℝ) - 1 / 2 := hb.2.1
      have h3 : (n : ℝ) ≤ j.val := by exact_mod_cast hj
      simp at h2
      linarith
  · obtain ⟨j, s, hs0, hs1, rfl⟩ := hp
    refine ⟨⟨j.val, by have := j.isLt; omega⟩, s, hs0, hs1, ?_⟩
    rw [List.length_map, strand_map_castLE_of_lt h w ⟨j.val, by have := j.isLt; omega⟩ j.isLt]
  · obtain ⟨j, hj, h0, h1⟩ := eq_point_of_mem_geometricBraid hp
    rw [hj]
    exact point_mem_braidBox w j h0 h1

theorem braidBox_subset (hnm : n ≤ m) : braidBox n ⊆ braidBox m := by
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩
  have : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact ⟨h1, by linarith, h3, h4, h5, h6⟩

/-- The letters of a braid word determine the word. -/
theorem Traversal.natWord_injective :
    Function.Injective (natWord : List (Fin (n - 1) × Bool) → List (ℕ × Bool)) :=
  List.map_injective_iff.2 fun _ _ h =>
    Prod.ext (Fin.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

/-- A word read on more strands has the same letters. -/
theorem Traversal.natWord_map_castLE (h : n - 1 ≤ m - 1) (w : List (Fin (n - 1) × Bool)) :
    natWord (w.map (Prod.map (Fin.castLE h) id)) = natWord w := by
  unfold natWord
  rw [List.map_map]
  rfl

namespace IsShortCircuitClosure

/-- **The closure is compatible with the stabilisation.** A knot in short-circuit position for
a word on `2 * k + 1` strands read on `2 * k + 3` strands, with two straight strands added on the
right, is in short-circuit position for the word itself: the two new strands, the arc between
their tops and the two arcs at their bottoms make up the arc from the bottom of the strand
`2 * k` to the top of the strand `0`. -/
theorem InPosition.of_map_castLE {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hle : 2 * k + 1 - 1 ≤ 2 * (k + 1) + 1 - 1)
    (h : InPosition (k := k + 1) (w.map (Prod.map (Fin.castLE hle) id)) K) : InPosition w K := by
  have hπ := Real.pi_pos
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := h
  have hnm : 2 * k + 1 ≤ 2 * (k + 1) + 1 := by omega
  have hsub := braidBox_subset hnm
  have hbox₁ : K.carrier ∩ braidBox (2 * k + 1) = geometricBraid w := by
    rw [← geometricBraid_map_castLE_inter hle hnm w, ← hbox, Set.inter_assoc,
      Set.inter_eq_self_of_subset_right hsub]
  -- the points of the two new strands
  have hpt : ∀ (j : Fin (2 * (k + 1) + 1)), 2 * k + 1 ≤ j.val → ∀ s : ℝ,
      point (w.map (Prod.map (Fin.castLE hle) id)) j s = !₂[(j.val : ℝ), 0, 1 - s] := by
    intro j hj s
    rw [point, strand_map_castLE_of_le hle w j hj]
    simp
  have hnot : ∀ (j : Fin (2 * (k + 1) + 1)), 2 * k + 1 ≤ j.val → ∀ s : ℝ,
      point (w.map (Prod.map (Fin.castLE hle) id)) j s ∉ braidBox (2 * k + 1) := by
    intro j hj s hmem
    rw [hpt j hj s] at hmem
    have h2 : (j.val : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) - 1 / 2 := hmem.2.1
    have h3 : ((2 * k + 1 : ℕ) : ℝ) ≤ j.val := by exact_mod_cast hj
    linarith
  have hper : ∀ (z : ℤ) (u : ℝ), K 0 (u + z * (2 * Real.pi)) = K 0 u := fun z u =>
    (K.periodic 0).int_mul z u
  refine ⟨hbox₁, ?_, ?_, ?_, ?_⟩
  · intro p hp hpb
    by_cases hp3 : p ∈ braidBox (2 * (k + 1) + 1)
    · have hmem : p ∈ geometricBraid (w.map (Prod.map (Fin.castLE hle) id)) := by
        rw [← hbox]
        exact ⟨hp, hp3⟩
      obtain ⟨j, hj, h0, h1⟩ := eq_point_of_mem_geometricBraid hmem
      rcases Nat.lt_or_ge j.val (2 * k + 1) with hlt | hge
      · exfalso
        apply hpb
        rw [← geometricBraid_map_castLE_inter hle hnm w] at hbox₁
        have : p ∈ geometricBraid w := by
          rw [hj, point, List.length_map, strand_map_castLE_of_lt hle w j hlt]
          exact ⟨⟨j.val, hlt⟩, _, h0, h1, rfl⟩
        obtain ⟨j', hj', h0', h1'⟩ := eq_point_of_mem_geometricBraid this
        rw [hj']
        exact point_mem_braidBox w j' h0' h1'
      · rw [hj, hpt j hge]
        rfl
    · exact hplane p hp hp3
  · intro j hj
    obtain ⟨s, t, hst, hs, ht, hout⟩ := hT j (by omega)
    exact ⟨s, t, hst, hs, ht, fun u hu hmem => hout u hu (hsub hmem)⟩
  · intro j hj
    obtain ⟨s, t, hst, hs, ht, hout⟩ := hB j (by omega)
    exact ⟨s, t, hst, hs, ht, fun u hu hmem => hout u hu (hsub hmem)⟩
  · obtain ⟨s₁, t₁, h₁, hs₁, ht₁, hout₁⟩ := hB k (by omega)
    obtain ⟨s₂, t₂, h₂, hs₂, ht₂, hout₂⟩ := hT k (by omega)
    obtain ⟨s₃, t₃, h₃, hs₃, ht₃, hout₃⟩ := hback
    -- up the first new strand
    have ha₁ : K 0 t₁ = point (w.map (Prod.map (Fin.castLE hle) id))
        (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) 1 := by
      rw [ht₁, hpt _ le_rfl]
      norm_num
    obtain ⟨b₁, hb₁, -, hon₁, hend₁⟩ := exists_traverse hbox _ (Or.inr rfl) (sub_pos.2 h₁) ha₁
      (fun u hu => hout₁ u ⟨by linarith [hu.1], hu.2⟩)
    have he₁ : K 0 s₂ = K 0 b₁ := by
      rw [hend₁, hs₂, hpt _ le_rfl]
      norm_num
    obtain ⟨-, z, hz⟩ := K.injective he₁
    -- down the second new strand
    have ha₂ : K 0 (t₂ - z * (2 * Real.pi)) = point (w.map (Prod.map (Fin.castLE hle) id))
        (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) 0 := by
      rw [← hper z, sub_add_cancel, ht₂, hpt _ (by simp)]
      norm_num
    have hlt₂ : b₁ < t₂ - z * (2 * Real.pi) := by linarith
    obtain ⟨b₂, hb₂, -, hon₂, hend₂⟩ := exists_traverse hbox _ (Or.inl rfl) (sub_pos.2 hlt₂) ha₂
      (fun u hu => by
        rw [← hper z]
        exact hout₂ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have he₂ : K 0 s₃ = K 0 b₂ := by
      rw [hend₂, hs₃, hpt _ (by simp)]
      norm_num
      ring
    obtain ⟨-, z', hz'⟩ := K.injective he₂
    refine ⟨s₁, t₃ - z' * (2 * Real.pi), by linarith, hs₁, ?_, fun u hu => ?_⟩
    · rw [← hper z', sub_add_cancel, ht₃]
    · rcases lt_or_ge u t₁ with c1 | c1
      · exact fun hmem => hout₁ u ⟨hu.1, c1⟩ (hsub hmem)
      · rcases le_or_gt u b₁ with c2 | c2
        · rw [hon₁ u ⟨c1, c2⟩]
          exact hnot _ le_rfl _
        · rcases lt_or_ge u (t₂ - z * (2 * Real.pi)) with c3 | c3
          · intro hmem
            apply hout₂ (u + z * (2 * Real.pi)) ⟨by linarith, by linarith⟩
            rw [hper z]
            exact hsub hmem
          · rcases le_or_gt u b₂ with c4 | c4
            · rw [hon₂ u ⟨c3, c4⟩]
              exact hnot _ (by simp) _
            · intro hmem
              apply hout₃ (u + z' * (2 * Real.pi)) ⟨by linarith, by linarith [hu.2]⟩
              rw [hper z']
              exact hsub hmem

/-- A knot in short-circuit position for a word read on more strands is in short-circuit
position for the word: the straight strands added on the right, taken two by two, belong to the
arc that closes the braid. -/
theorem InPosition.of_natWord_eq {a b : ℕ} (hab : a ≤ b)
    {w : List (Fin (2 * a + 1 - 1) × Bool)} {u : List (Fin (2 * b + 1 - 1) × Bool)}
    (h : natWord u = natWord w)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : InPosition u K) : InPosition w K := by
  induction b, hab using Nat.le_induction with
  | base => exact natWord_injective h ▸ hK
  | succ m hm ih =>
    have hle : 2 * m + 1 - 1 ≤ 2 * (m + 1) + 1 - 1 := by omega
    have hle' : 2 * a + 1 - 1 ≤ 2 * m + 1 - 1 := by omega
    have hu : u = (w.map (Prod.map (Fin.castLE hle') id)).map (Prod.map (Fin.castLE hle) id) :=
      natWord_injective (by rw [h, natWord_map_castLE, natWord_map_castLE])
    rw [hu] at hK
    exact ih (natWord_map_castLE hle' w) (InPosition.of_map_castLE hle hK)

end IsShortCircuitClosure

end Braid
