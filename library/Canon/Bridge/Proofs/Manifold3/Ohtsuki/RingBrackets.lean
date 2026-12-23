import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingState
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.SchurBrackets
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetMoves
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.MarkedForm

/-!
# Cut sums of a ring state

When the linking numbers of the meridians form the unit matrix, each ring is orthogonal to the
other strands after adding its meridian, with square `-1`. So every cut sum of rings and circles
is a bracket, and a set of them that meets every killed set has at least half as many strands as
there are packets.

## Main results

* `Canon.BraidGroup.RingState.cutSum_word_mem`
* `Canon.BraidGroup.RingState.le_two_mul_card`
-/

noncomputable section

open Finset Matrix

namespace Canon.BraidGroup

namespace RingState

variable {K : ℕ} (s : RingState K)

/-- The rings and the circles. -/
def marks : Finset (Fin s.size) :=
  univ.map s.ring ∪ s.circles

/-- The braid with the chosen values of the packets. -/
def word (U : Fin K → Bool) : pureBraidGroup s.size :=
  s.base * (List.ofFn fun k => s.packet k (U k)).prod

/-- The linking numbers of a ring state are symmetric. -/
theorem lk_symm (p q : Fin s.size) : s.lk p q = s.lk q p := by
  rcases eq_or_ne p q with rfl | h
  · rfl
  · have := s.crossingCount_eq (fun _ => true) q p h.symm
    rw [Sym2.eq_swap, s.crossingCount_eq (fun _ => true) p q h] at this
    omega

/-- Each mark is orthogonal to all other strands after adding strands that are no marks. -/
theorem exists_orthogonal (hG : s.meridianLinking = 1) {p : Fin s.size} (hp : p ∈ s.marks) :
    ∃ x : Fin s.size → ℤ, (∀ q ∈ s.marks, x q = 0) ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      s.lk *ᵥ (Pi.single p 1 - x) = Pi.single p ε := by
  simp only [marks, mem_union, mem_map, mem_univ, true_and] at hp ⊢
  rcases hp with ⟨k, rfl⟩ | hp
  · refine ⟨s.comb k - Pi.single (s.meridian k) 1, fun q hq => ?_, -1, .inr rfl, ?_⟩
    · have hm : q ≠ s.meridian k := by
        rintro rfl
        rcases hq with ⟨l, hl⟩ | hq
        exacts [s.meridian_ne_ring k l hl.symm, s.meridian_notMem k hq]
      rw [Pi.sub_apply, Pi.single_eq_of_ne hm, sub_zero]
      exact s.comb_eq_zero k q (hq.elim (fun ⟨l, hl⟩ => .inr (.inl ⟨l, hl⟩)) .inl)
    · funext q
      rw [sub_sub_eq_add_sub, add_sub_assoc, mulVec_add, Pi.add_apply, mulVec_single_one,
        Matrix.col_apply, s.lk_symm q, s.lk_ring k q]
      by_cases hqc : q ∈ s.circles
      · have hqm : q ≠ s.meridian k := fun e => s.meridian_notMem k (e ▸ hqc)
        have hqr : q ≠ s.ring k := fun e => s.ring_notMem k (e ▸ hqc)
        rw [if_neg hqm, Pi.single_eq_of_ne hqr, zero_add, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun r _ => ?_
        rcases eq_or_ne r q with rfl | hr
        · rw [Pi.sub_apply, Pi.single_eq_of_ne hqm, s.comb_eq_zero k r (.inl hqc), sub_zero,
            mul_zero]
        · rw [s.lk_circle q hqc r hr, zero_mul]
      by_cases hqr : q ∈ Set.range s.ring
      · obtain ⟨l, rfl⟩ := hqr
        rw [if_neg (s.meridian_ne_ring k l).symm, zero_add, mulVec, dotProduct,
          Finset.sum_eq_single (s.meridian l)]
        · rw [s.lk_ring, if_pos rfl, Pi.sub_apply,
            s.comb_eq_zero k _ (.inr (.inr ⟨l, rfl⟩)), sub_zero]
          simp [Pi.single_apply, s.ring.injective.eq_iff, s.meridian.injective.eq_iff]
        · intro r _ hr
          rw [s.lk_ring, if_neg hr, zero_mul]
        · simp
      by_cases hqm : q ∈ Set.range s.meridian
      · obtain ⟨l, rfl⟩ := hqm
        have h := congrFun₂ hG l k
        rw [meridianLinking, of_apply, one_apply] at h
        rw [h, Pi.single_eq_of_ne (s.meridian_ne_ring l k)]
        simp only [s.meridian.injective.eq_iff]
        split_ifs <;> rfl
      · rw [if_neg fun e => hqm ⟨k, e.symm⟩, Pi.single_eq_of_ne fun e => hqr ⟨k, e.symm⟩,
          zero_add]
        exact s.lk_comb k q hqc hqr hqm
  · refine ⟨0, fun _ _ => rfl, s.φ p, s.φ_circle p hp, funext fun q => ?_⟩
    rw [sub_zero, mulVec_single_one, Matrix.col_apply]
    rcases eq_or_ne q p with rfl | hq
    · rw [Pi.single_eq_same, s.lk_diag]
    · rw [Pi.single_eq_of_ne hq, s.lk_symm, s.lk_circle p hp q hq]

/-- **The cut sums are brackets**, when the meridians have the unit matrix. -/
theorem cutSum_word_mem (hG : s.meridianLinking = 1) (hdet : IsUnit s.lk.det) (U : Fin K → Bool)
    {W : Finset (Fin s.size)} (hW : W ⊆ s.marks) :
    cutSum (cutFraming s.φ (s.marks \ W)) W (forgetStrands (s.marks \ W) (s.word U)) ∈
      algebraicallySplitFiltration ℚ W.card := by
  classical
  choose! x hx ε hε hvec using fun p (hp : p ∈ s.marks) => s.exists_orthogonal hG hp
  set V := s.marks \ W
  set B : Matrix (Fin s.size) (Fin s.size) ℤ := Matrix.of fun p q =>
    if p ∈ V ∨ q ∈ V then (if p = q then 1 else 0) else s.lk p q with hB
  have hV : ∀ {p}, p ∈ V → p ∈ s.marks := fun h => (mem_sdiff.1 h).1
  refine cutSum_mem _ W (A₀ := B) (fun p => ?_) (fun p q hpq => ?_) ?_ fun p hp => ?_
  · by_cases hp : p ∈ V <;> simp [B, cutFraming, hp, s.lk_diag]
  · rw [crossingCount_forgetStrands V _ p q, word, s.crossingCount_eq U p q hpq]
    simp only [B, of_apply, if_neg hpq]
    split_ifs <;> simp
  · rw [Matrix.twoBlockTriangular_det B (fun p => p ∉ V) fun p hp q hq => by
      simp [B, not_not.1 hp, show p ≠ q from fun e => hq (e ▸ not_not.1 hp)]]
    refine IsUnit.mul ?_ ?_
    · have h : B.toSquareBlockProp (fun p => p ∉ V) =
          s.lk.toSquareBlockProp (fun p => p ∉ V) :=
        Matrix.ext fun p q => by simp [B, toSquareBlockProp_def, p.2, q.2]
      rw [h]
      exact isUnit_det_block_of_schur hdet (fun p => hV) x ε hx hvec
    · have h : B.toSquareBlockProp (fun p => ¬p ∉ V) = 1 :=
        Matrix.ext fun p q => by
          simp [B, toSquareBlockProp_def, not_not.1 p.2, one_apply, Subtype.ext_iff]
      rw [h, det_one]
      exact isUnit_one
  · refine ⟨x p, fun q hq => hx p (hW hp) q (hW hq), ε p, hε p (hW hp), funext fun q => ?_⟩
    have hvanish : ∀ r ∈ V, ((Pi.single p 1 : Fin s.size → ℤ) - x p) r = 0 := fun r hr => by
      rw [Pi.sub_apply, Pi.single_eq_of_ne fun e => (mem_sdiff.1 hr).2 (by rw [e]; exact hp),
        hx p (hW hp) r (hV hr), sub_zero]
    rw [mulVec, dotProduct]
    by_cases hq : q ∈ V
    · rw [Pi.single_eq_of_ne fun e => (mem_sdiff.1 hq).2 (by rw [e]; exact hp)]
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases eq_or_ne q r with rfl | hr
      · rw [hvanish q hq, mul_zero]
      · simp [B, hq, hr]
    · rw [← congrFun (hvec p (hW hp)) q, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ V
      · rw [hvanish r hr, mul_zero, mul_zero]
      · simp [B, hq, hr]

/-- A set that meets every killed set has at least half as many strands as there are packets. -/
theorem le_two_mul_card {W : Finset (Fin s.size)} (hW : ∀ k, ∃ p ∈ W, p ∈ s.kill k) :
    K ≤ 2 * W.card := by
  classical
  calc K = (univ : Finset (Fin K)).card := (Finset.card_fin K).symm
    _ ≤ (W.biUnion fun p => univ.filter fun k => p ∈ s.kill k).card :=
        card_le_card fun k _ => by simpa using hW k
    _ ≤ W.card * 2 := card_biUnion_le_card_mul _ _ _ fun p _ => s.card_kill_le p
    _ = 2 * W.card := mul_comm _ _

end RingState

end Canon.BraidGroup

end
