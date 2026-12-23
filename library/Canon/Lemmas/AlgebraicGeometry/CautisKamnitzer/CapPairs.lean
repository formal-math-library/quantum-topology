/-
Two cap correspondences: far apart they commute, adjacent ones meet in a section.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence

/-!
# Pairs of cap correspondences

For `j ≤ k` the two orders of dropping the pairs at `k + 2` and at `j` agree, which is the geometry
of sliding two caps past each other.  The loci for `j` and `j + 1` meet in a copy of the chains of
length `n`, sent identically to them by either map, which is the geometry of straightening a
cup against a cap.

## Main results

* `CautisKamnitzer.Chain.cap_cap_mem_iff`, `CautisKamnitzer.Chain.dropPair_dropPair`
* `CautisKamnitzer.Chain.mem_succ_iff`, `CautisKamnitzer.Chain.adjacentCapEquiv`
-/

noncomputable section

namespace CautisKamnitzer.Chain

open Submodule

variable {A : Type} [CommRing A] {N n j k : ℕ}

section Far

variable (L : Chain A N (n + 4)) (hjk : j ≤ k) (hk : k ≤ n) (hN : n + 4 ≤ N)

include hjk hk hN

/-- Sliding two caps past each other keeps the locus. -/
theorem cap_cap_mem_iff :
    (∃ h : L.member (k + 4) = (L.member (k + 2)).comap (shift A N),
        (dropPair L (j := k + 2) (n := n + 2) (by omega) hN h).member (j + 2) =
          ((dropPair L (j := k + 2) (n := n + 2) (by omega) hN h).member j).comap (shift A N)) ↔
      ∃ h : L.member (j + 2) = (L.member j).comap (shift A N),
        (dropPair L (n := n + 2) (by omega) hN h).member (k + 2) =
          ((dropPair L (n := n + 2) (by omega) hN h).member k).comap (shift A N) := by
  constructor
  · rintro ⟨h, h'⟩
    rw [member_dropPair_of_le L (by omega) hN h (by omega),
      member_dropPair_of_le L (by omega) hN h (by omega)] at h'
    refine ⟨h', ?_⟩
    rw [member_dropPair_of_ge L (by omega) hN h' (by omega) (by omega),
      member_dropPair_of_ge L (by omega) hN h' hjk (by omega),
      comap_map_shift_member L h' hjk, show k + 2 + 2 = k + 4 from rfl, h,
      map_comap_eq_self (L.member_le_range_shift (by omega) (by omega))]
  · rintro ⟨h, h'⟩
    rw [member_dropPair_of_ge L (by omega) hN h (by omega) (by omega),
      member_dropPair_of_ge L (by omega) hN h hjk (by omega),
      comap_map_shift_member L h hjk] at h'
    have h'' : L.member (k + 4) = (L.member (k + 2)).comap (shift A N) := by
      rw [← h', comap_map_shift_member L h (show j ≤ k + 2 by omega)]
    refine ⟨h'', ?_⟩
    rw [member_dropPair_of_le L (by omega) hN h'' (by omega),
      member_dropPair_of_le L (by omega) hN h'' (by omega)]
    exact h

/-- Sliding two caps past each other keeps the map. -/
theorem dropPair_dropPair (h₁ : L.member (k + 4) = (L.member (k + 2)).comap (shift A N))
    (h₁' : (dropPair L (j := k + 2) (n := n + 2) (by omega) hN h₁).member (j + 2) =
      ((dropPair L (j := k + 2) (n := n + 2) (by omega) hN h₁).member j).comap (shift A N))
    (h₂ : L.member (j + 2) = (L.member j).comap (shift A N))
    (h₂' : (dropPair L (n := n + 2) (by omega) hN h₂).member (k + 2) =
      ((dropPair L (n := n + 2) (by omega) hN h₂).member k).comap (shift A N)) :
    dropPair (dropPair L (j := k + 2) (n := n + 2) (by omega) hN h₁) (hjk.trans hk) (by omega) h₁' =
      dropPair (dropPair L (n := n + 2) (by omega) hN h₂) hk (by omega) h₂' :=
  ext_member fun m hm => by
    rcases Nat.lt_or_ge m j with hmj | hmj
    · rw [member_dropPair_of_le _ _ _ h₁' hmj.le, member_dropPair_of_le _ _ _ h₁ (by omega),
        member_dropPair_of_le _ _ _ h₂' (by omega), member_dropPair_of_le _ _ _ h₂ hmj.le]
    rcases le_total m k with hmk | hmk
    · rw [member_dropPair_of_ge _ _ _ h₁' hmj hm, member_dropPair_of_le _ _ _ h₁ (by omega),
        member_dropPair_of_le _ _ _ h₂' hmk, member_dropPair_of_ge _ _ _ h₂ hmj (by omega)]
    · rw [member_dropPair_of_ge _ _ _ h₁' hmj hm,
        member_dropPair_of_ge _ _ _ h₁ (by omega) (by omega),
        member_dropPair_of_ge _ _ _ h₂' hmk hm,
        member_dropPair_of_ge _ _ _ h₂ (by omega) (by omega)]

end Far

section Adjacent

variable (L : Chain A N (n + 2)) (hj : j + 1 ≤ n) (hN : n + 2 ≤ N)
  (hL : L.member (j + 2) = (L.member j).comap (shift A N))

include hj hN hL

/-- In the locus of `j`, the locus of `j + 1` is where the member `j + 1` is the one of the chain
with the pair dropped. -/
theorem mem_succ_iff :
    L.member (j + 3) = (L.member (j + 1)).comap (shift A N) ↔
      L.member (j + 1) = (dropPair L (Nat.le_of_succ_le hj) hN hL).member (j + 1) := by
  rw [member_dropPair_of_ge L _ hN hL j.le_succ hj]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show j + 1 + 2 = j + 3 from rfl, h,
      map_comap_eq_self (L.member_le_range_shift (by omega) (by omega))]
  · rw [h, show j + 1 + 2 = j + 3 from rfl,
      comap_map_shift_member L hL (show j ≤ j + 1 by omega)]

/-- On the meet of two adjacent loci the two maps agree. -/
theorem dropPair_succ_eq (hL' : L.member (j + 3) = (L.member (j + 1)).comap (shift A N)) :
    dropPair L hj hN hL' = dropPair L (Nat.le_of_succ_le hj) hN hL :=
  ext_member fun m hm => by
    rcases Nat.lt_trichotomy m (j + 1) with h | rfl | h
    · rw [member_dropPair_of_le _ hj hN hL' h.le,
        member_dropPair_of_le _ _ hN hL (Nat.le_of_lt_succ h)]
    · rw [member_dropPair_of_le _ hj hN hL' le_rfl]
      exact (mem_succ_iff L hj hN hL).1 hL'
    · rw [member_dropPair_of_ge _ hj hN hL' h.le hm,
        member_dropPair_of_ge _ _ hN hL (by omega) hm]

end Adjacent

/-- **The meet of two adjacent loci is the chains of length `n`.** -/
def adjacentCapEquiv (A : Type) [CommRing A] (hj : j + 1 ≤ n) (hN : n + 2 ≤ N) :
    {L : Chain A N (n + 2) // L.member (j + 2) = (L.member j).comap (shift A N) ∧
      L.member (j + 3) = (L.member (j + 1)).comap (shift A N)} ≃ Chain A N n where
  toFun L := dropPair L.1 (Nat.le_of_succ_le hj) hN L.2.1
  invFun M := ⟨insertPair M (M.take hj) (Nat.le_of_succ_le hj) hN rfl,
    insertPair_mem M (M.take hj) (Nat.le_of_succ_le hj) hN rfl, by
      rw [member_insertPair_add_two M (M.take hj) _ hN rfl j.le_succ hj,
        member_insertPair_succ M (M.take hj) _ hN rfl, member_take _ _ le_rfl]⟩
  left_inv := fun ⟨L, hL, hL'⟩ => Subtype.ext (by
    have h : ((capEquiv A (Nat.le_of_succ_le hj) hN).symm
        (capEquiv A (Nat.le_of_succ_le hj) hN ⟨L, hL⟩)).1 = L :=
      congrArg Subtype.val ((capEquiv A (Nat.le_of_succ_le hj) hN).symm_apply_apply ⟨L, hL⟩)
    refine Eq.trans (ext_member fun m hm => ?_) h
    dsimp only [capEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rcases Nat.lt_or_ge m (j + 1) with hm' | hm'
    · rw [member_insertPair_of_le _ _ _ hN rfl (Nat.le_of_lt_succ hm'),
        member_insertPair_of_le _ _ _ hN _ (Nat.le_of_lt_succ hm')]
    rcases hm'.eq_or_lt with rfl | hm'
    · rw [member_insertPair_succ _ _ _ hN rfl, member_insertPair_succ _ _ _ hN _,
        member_take _ _ le_rfl]
      exact ((mem_succ_iff L hj hN hL).1 hL').symm.trans (member_take L _ le_rfl).symm
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
      rw [member_insertPair_add_two _ _ _ hN rfl (by omega) (by omega),
        member_insertPair_add_two _ _ _ hN _ (by omega) (by omega)])
  right_inv M := congrArg (fun x => x.1.1)
    ((capEquiv A (Nat.le_of_succ_le hj) hN).apply_symm_apply ⟨(M, M.take hj), rfl⟩)

end CautisKamnitzer.Chain
