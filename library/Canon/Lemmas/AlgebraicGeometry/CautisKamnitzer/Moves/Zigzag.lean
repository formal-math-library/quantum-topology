/-
The zigzag of a cap and a cup, the circle and the pitchfork, on chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# The zigzag, the circle and the pitchfork on chains

The composed correspondence of a cap and an adjacent cup is the diagonal, that of a cap and the cup
below it is the projective line bundle over the diagonal, and the two composed correspondences of
the pitchfork move have the same image, on which the middle chain is unique.

## Main results

* `CautisKamnitzer.Chain.exists_capRel_capRel_succ_iff`: the move of Reidemeister type zero.
* `CautisKamnitzer.Chain.capRel_and_capRel_iff`: the circle.
* `CautisKamnitzer.Chain.existsUnique_pitchfork_iff`,
  `CautisKamnitzer.Chain.existsUnique_pitchfork_succ_iff`: the pitchfork.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N n j : ℕ}

namespace Chain

/-- A cap followed by the cup one step to its right, or the other way round, gives the diagonal
with a unique middle chain. -/
theorem existsUnique_capRel_capRel_succ_iff {M M' : Chain A N n} (hj : j + 1 ≤ n)
    (hN : n + 2 ≤ N) :
    (∃! L : Chain A N (n + 2), CapRel j M L ∧ CapRel (j + 1) M' L) ↔ M = M' := by
  refine ⟨fun ⟨L, ⟨h₁, h₂⟩, _⟩ => ext_member fun k hk => ?_, ?_⟩
  · rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
    · rw [← h₁.1 k (by omega), h₂.1 k (by omega)]
    · rw [← h₁.map_shift hN (by omega) hk, h₂.map_shift hN hkj hk]
  · rintro rfl
    obtain ⟨L, hL, hP⟩ := CapRel.exists_right (j := j) M (by omega) hN
      (M.isMemberOfIndex_member hj) (M.member_mono j.le_succ) (M.map_shift_member (by omega))
    refine ⟨L, ⟨hL, fun k hk => ?_, fun k hk hkn => hL.2 k (by omega) hkn⟩, fun K ⟨h₁, h₂⟩ =>
      h₁.right_unique hL ((h₂.1 (j + 1) le_rfl).trans hP.symm)⟩
    rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
    · exact hL.1 k (by omega)
    · rw [show k = j + 1 by omega]; exact hP

/-- The same without uniqueness. -/
theorem exists_capRel_capRel_succ_iff {M M' : Chain A N n} (hj : j + 1 ≤ n) (hN : n + 2 ≤ N) :
    (∃ L : Chain A N (n + 2), CapRel j M L ∧ CapRel (j + 1) M' L) ↔ M = M' := by
  refine ⟨fun ⟨L, h₁, h₂⟩ => (existsUnique_capRel_capRel_succ_iff hj hN).1
    ⟨L, ⟨h₁, h₂⟩, fun K ⟨k₁, k₂⟩ => k₁.right_unique h₁ ?_⟩,
    fun h => ((existsUnique_capRel_capRel_succ_iff hj hN).2 h).exists⟩
  rw [k₂.1 (j + 1) le_rfl, h₂.1 (j + 1) le_rfl]

/-- A cap followed by the cup in the same place: both ends agree, the middle chains being those in
the correspondence over them. -/
theorem capRel_and_capRel_iff {M M' : Chain A N n} {L : Chain A N (n + 2)} (hN : n + 2 ≤ N) :
    CapRel j M L ∧ CapRel j M' L ↔ CapRel j M L ∧ M = M' :=
  ⟨fun h => ⟨h.1, h.1.left_unique h.2 hN⟩, fun h => ⟨h.1, h.2 ▸ h.1⟩⟩

/-- The image of the composed correspondences of the pitchfork. -/
def PitchforkRel (j : ℕ) (M : Chain A N n) (K : Chain A N (n + 2)) : Prop :=
  (∀ k ≤ j, K.member k = M.member k) ∧
    ∀ k, j + 1 ≤ k → k ≤ n → K.member (k + 2) = (M.member k).comap (shift A N)

/-- A cap followed by the crossing one step to its right is the pitchfork relation, with a unique
middle chain. -/
theorem existsUnique_pitchfork_iff {M : Chain A N n} {K : Chain A N (n + 2)} (hj : j + 1 ≤ n)
    (hN : n + 2 ≤ N) :
    (∃! L : Chain A N (n + 2), CapRel j M L ∧ CrossRel (j + 1) L K) ↔ PitchforkRel j M K := by
  refine ⟨fun ⟨L, ⟨h₁, h₂⟩, _⟩ => ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun h => ?_⟩
  · rw [← h₂ k (by omega) (by omega), h₁.1 k hk]
  · rw [← h₂ (k + 2) (by omega) (by omega), h₁.2 k (by omega) hkn]
  obtain ⟨L, hP, hL⟩ := K.exists_update (a := j + 1) (by omega)
    (M.isMemberOfIndex_comap (k := j) (by omega) (by omega))
    (map_le_iff_le_comap.1 ((K.map_shift_member (by omega)).trans (h.1 j le_rfl).le))
    (by rw [h.2 (j + 1) le_rfl hj]; exact comap_mono (M.member_mono j.le_succ))
    ((map_comap_le _ _).trans ((h.1 j le_rfl).ge.trans (K.member_mono j.le_succ)))
    (by
      rw [h.2 (j + 1) le_rfl hj, M.map_comap_member hj (by omega)]
      exact map_le_iff_le_comap.1 (M.map_shift_member (by omega)))
  refine ⟨L, ⟨⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun k hk e => hL k hk e⟩,
    fun L' ⟨h₁, h₂⟩ => CrossRel.eq_of_member_eq (a := j + 1)
      (fun k hk e => (h₂ k hk e).trans (hL k hk e).symm) ?_⟩
  · rw [hL k (by omega) (by omega), h.1 k hk]
  · rcases hk.eq_or_lt with rfl | hk
    · exact hP
    · rw [hL (k + 2) (by omega) (by omega), h.2 k hk hkn]
  · rw [h₁.2 j le_rfl (by omega), hP]

/-- A cap followed by the crossing one step to its left is the same relation, with a unique middle
chain. -/
theorem existsUnique_pitchfork_succ_iff {M : Chain A N n} {K : Chain A N (n + 2)}
    (hj : j + 1 ≤ n) (hN : n + 2 ≤ N) :
    (∃! L : Chain A N (n + 2), CapRel (j + 1) M L ∧ CrossRel j L K) ↔ PitchforkRel j M K := by
  refine ⟨fun ⟨L, ⟨h₁, h₂⟩, _⟩ => ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun h => ?_⟩
  · rw [← h₂ k (by omega) (by omega), h₁.1 k (by omega)]
  · rw [← h₂ (k + 2) (by omega) (by omega), h₁.2 k hk hkn]
  have hK : (K.member (j + 3)).map (shift A N) = M.member (j + 1) := by
    rw [h.2 (j + 1) le_rfl hj, M.map_comap_member hj (by omega)]
  obtain ⟨L, hP, hL⟩ := K.exists_update (a := j) (by omega)
    (M.isMemberOfIndex_member (k := j + 1) hj)
    ((h.1 j le_rfl).le.trans (M.member_mono j.le_succ))
    (hK ▸ K.map_shift_member (by omega))
    ((M.map_shift_member (by omega)).trans (h.1 j le_rfl).ge)
    (hK ▸ map_mono (K.member_mono (Nat.le_succ (j + 2))))
  refine ⟨L, ⟨⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun k hk e => hL k hk e⟩,
    fun L' ⟨h₁, h₂⟩ => CrossRel.eq_of_member_eq (a := j)
      (fun k hk e => (h₂ k hk e).trans (hL k hk e).symm) ?_⟩
  · rcases hk.eq_or_lt with rfl | hk
    · exact hP
    · rw [hL k (by omega) (by omega), h.1 k (by omega)]
  · rw [hL (k + 2) (by omega) (by omega), h.2 k hk hkn]
  · rw [h₁.1 (j + 1) le_rfl, hP]

end Chain

end CautisKamnitzer
