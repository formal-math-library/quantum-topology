/-
The correspondences of a cap and of a crossing as relations between chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Members

/-!
# The relations of a cap and of a crossing

The chain `M` of length `n` and the chain `L` of length `n + 2` are related by the cap at `j` when
`L k = M k` for `k ≤ j` and `L (k+2) = z⁻¹ (M k)` for `j ≤ k ≤ n`; this is the correspondence `X`
inside the product.  Two chains of the same length are related by the crossing at `a` when all
their members but that of index `a + 1` agree; this is the correspondence `Z`.

## Main results

* `CautisKamnitzer.Chain.CapRel.iff_eq_dropPair`: the first relation is the graph of dropping a
  pair.
* `CautisKamnitzer.Chain.CapRel.left_unique`, `CautisKamnitzer.Chain.CapRel.right_unique`
* `CautisKamnitzer.Chain.CapRel.map`: it is kept by base change.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A B : Type} [CommRing A] [CommRing B] {N n j a : ℕ}

namespace Chain

/-- `M` and `L` are related by the cap at `j`. -/
def CapRel (j : ℕ) (M : Chain A N n) (L : Chain A N (n + 2)) : Prop :=
  (∀ k ≤ j, L.member k = M.member k) ∧
    ∀ k, j ≤ k → k ≤ n → L.member (k + 2) = (M.member k).comap (shift A N)

/-- `L` and `L'` are related by the crossing at `a`. -/
def CrossRel (a : ℕ) (L L' : Chain A N n) : Prop :=
  ∀ k ≤ n, k ≠ a + 1 → L.member k = L'.member k

namespace CapRel

variable {M M' : Chain A N n} {L L' : Chain A N (n + 2)}

/-- The larger chain lies in the correspondence. -/
theorem mem (h : CapRel j M L) (hj : j ≤ n) :
    L.member (j + 2) = (L.member j).comap (shift A N) := by
  rw [h.1 j le_rfl, h.2 j le_rfl hj]

/-- `z` maps the later members of the larger chain onto those of the smaller. -/
theorem map_shift (h : CapRel j M L) (hN : n + 2 ≤ N) {k : ℕ} (hk : j ≤ k) (hkn : k ≤ n) :
    (L.member (k + 2)).map (shift A N) = M.member k := by
  rw [h.2 k hk hkn, M.map_comap_member hkn (by omega)]

/-- The larger chain determines the smaller. -/
theorem left_unique (h : CapRel j M L) (h' : CapRel j M' L) (hN : n + 2 ≤ N) : M = M' :=
  ext_member fun k hk => by
    rcases le_total k j with hkj | hkj
    · rw [← h.1 k hkj, h'.1 k hkj]
    · rw [← h.map_shift hN hkj hk, h'.map_shift hN hkj hk]

/-- The smaller chain and the member of index `j + 1` determine the larger. -/
theorem right_unique (h : CapRel j M L) (h' : CapRel j M L')
    (e : L.member (j + 1) = L'.member (j + 1)) : L = L' :=
  ext_member fun k hk => by
    rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
    · rw [h.1 k (by omega), h'.1 k (by omega)]
    rcases hkj.eq_or_lt with rfl | hkj
    · exact e
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    rw [h.2 l (by omega) (by omega), h'.2 l (by omega) (by omega)]

/-- The relation is the graph of dropping a pair. -/
theorem iff_eq_dropPair (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hL : L.member (j + 2) = (L.member j).comap (shift A N)) :
    CapRel j M L ↔ M = dropPair L hj hN hL := by
  rw [eq_dropPair_iff]
  refine ⟨fun h => ⟨fun k hk => (h.1 k hk).symm, fun k hk hkn => (h.map_shift hN hk hkn).symm⟩,
    fun h => ⟨fun k hk => (h.1 k hk).symm, fun k hk hkn => ?_⟩⟩
  rw [h.2 k hk hkn, comap_map_shift_member L hL hk]

/-- A chain in the correspondence is related to a shorter one. -/
theorem exists_left (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hL : L.member (j + 2) = (L.member j).comap (shift A N)) : ∃ M : Chain A N n, CapRel j M L :=
  ⟨_, (iff_eq_dropPair hj hN hL).2 rfl⟩

/-- A chain is related to a longer one with any admissible member of index `j + 1`. -/
theorem exists_right (M : Chain A N n) (hj : j ≤ n) (hN : n + 2 ≤ N)
    {P : Submodule A (Fin 2 × Fin N → A)} (hP : IsMemberOfIndex (j + 1) P)
    (h₁ : M.member j ≤ P) (h₂ : P.map (shift A N) ≤ M.member j) :
    ∃ L : Chain A N (n + 2), CapRel j M L ∧ L.member (j + 1) = P := by
  have hz {k : ℕ} (hk : k < n) : (M.member k).comap (shift A N) ≤
      (M.member (k + 1)).comap (shift A N) := comap_mono (M.member_mono k.le_succ)
  obtain ⟨L, hL⟩ := exists_member_eq (n := n + 2)
    (fun k => if k ≤ j then M.member k else if k = j + 1 then P
      else (M.member (k - 2)).comap (shift A N))
    (by rw [if_pos (Nat.zero_le j), member_zero])
    (fun k hk => by
      split_ifs with e1 e2 e3 e4
      all_goals first | omega | skip
      · exact M.member_mono k.le_succ
      · rw [show k = j by omega]; exact h₁
      · rw [show k + 1 - 2 = j by omega]; exact map_le_iff_le_comap.1 h₂
      · rw [show k + 1 - 2 = k - 2 + 1 by omega]; exact hz (by omega))
    (fun k hk => by
      split_ifs with e1 e2 e3 e4
      all_goals first | omega | skip
      · exact M.map_shift_member (by omega)
      · rw [show k = j by omega]; exact h₂
      · rw [show k + 1 - 2 = j by omega, M.map_comap_member hj (by omega)]
        exact h₁
      · rw [show k + 1 - 2 = k - 2 + 1 by omega, M.map_comap_member (by omega) (by omega)]
        exact map_le_iff_le_comap.1 (M.map_shift_member (by omega)))
    (fun k hk => by
      split_ifs with e1 e2
      · exact M.isMemberOfIndex_member (by omega)
      · exact e2 ▸ hP
      · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
        exact M.isMemberOfIndex_comap (by omega) (by omega))
  refine ⟨L, ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, ?_⟩
  · rw [hL k (by omega), if_pos hk]
  · rw [hL (k + 2) (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  · rw [hL (j + 1) (by omega), if_neg (by omega), if_pos rfl]

/-- Base change keeps the relation of a cap. -/
theorem map (h : CapRel j M L) (hN : n + 2 ≤ N) (f : A →+* B) :
    CapRel j (M.map f) (L.map f) := by
  refine ⟨fun k hk => ?_, fun k hk hkn => ?_⟩
  · rw [member_map, member_map, h.1 k hk]
  · rw [member_map, member_map, h.2 k hk hkn,
      coordMap_comap_shift f (M.member_le_range_shift hkn (by omega))]

end CapRel

namespace CrossRel

variable {L L' L'' : Chain A N n}

/-- A chain crosses to itself. -/
theorem refl (a : ℕ) (L : Chain A N n) : CrossRel a L L := fun _ _ _ => rfl

/-- The relation of a crossing is symmetric. -/
theorem symm (h : CrossRel a L L') : CrossRel a L' L := fun k hk e => (h k hk e).symm

/-- Chains related by a crossing with the same member of index `a + 1` are equal. -/
theorem eq_of_member_eq (h : CrossRel a L L') (e : L.member (a + 1) = L'.member (a + 1)) :
    L = L' :=
  ext_member fun k hk => (eq_or_ne k (a + 1)).elim (fun hka => hka ▸ e) (h k hk)

/-- Base change keeps the relation of a crossing. -/
theorem map (h : CrossRel a L L') (f : A →+* B) : CrossRel a (L.map f) (L'.map f) :=
  fun k hk e => by rw [member_map, member_map, h k hk e]

end CrossRel

end Chain

end CautisKamnitzer
