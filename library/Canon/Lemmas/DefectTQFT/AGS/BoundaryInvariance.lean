import Canon.Lemmas.DefectTQFT.AGS.BoundaryWord
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turns and automorphisms that fix the boundary

An automorphism of the free group that fixes the boundary word of a ribbon rose preserves the
coboundary of the sum of turns; hence it changes the sum of turns by a homomorphism to the
integers.  This is the combinatorial form of the functoriality of framed monodromies.

## Main results

* `DefectTQFT.IsBoundaryWord.rotationDefect_map`: the invariance of the coboundary.
* `DefectTQFT.IsBoundaryWord.rotation_map_mul`: the change of the turns is additive.
-/

open FreeGroup

namespace DefectTQFT

variable {α : Type*} [DecidableEq α] (pos : α × Bool → ℤ)

/-- The turns of a word and of its inverse are opposite. -/
theorem rotation_inv (z : FreeGroup α) : rotation pos z⁻¹ = -rotation pos z := by
  rw [rotation, rotation, toWord_inv, turnSum_invRev]

/-- The empty word has no turns. -/
theorem rotation_one : rotation pos (1 : FreeGroup α) = 0 := by
  simp [rotation, turnSum]

/-- A far away letter does not change the coboundary. -/
theorem rotationDefect_mul_letter {a b : FreeGroup α} (h : a.norm + 2 ≤ b.norm) (x : α × Bool) :
    rotationDefect pos a (b * FreeGroup.mk [x]) = rotationDefect pos a b := by
  obtain ⟨A, B, C, ha, hb, hab⟩ := exists_cancel_toWord a b
  have hlen : 2 ≤ B.length := by
    simp only [FreeGroup.norm, ha, hb, List.length_append, invRev_length] at h
    omega
  obtain ⟨B', p, q, rfl⟩ : ∃ B' p q, B = B' ++ [p, q] := by
    rcases B.eq_nil_or_concat with rfl | ⟨B₁, q, rfl⟩
    · simp at hlen
    rcases B₁.eq_nil_or_concat with rfl | ⟨B', p, rfl⟩
    · simp at hlen
    exact ⟨B', p, q, by simp⟩
  have h' := rotation_mul_letter_sub pos (z := a * b) (z' := b) (P := A ++ B')
    (P' := invRev C ++ B') (p := p) (q := q) (by simpa using hab) (by simpa using hb) x
  simp only [rotationDefect, ← mul_assoc]
  linarith

/-- A far away factor does not change the coboundary. -/
theorem rotationDefect_mul_of_le {a y : FreeGroup α} : ∀ {b : FreeGroup α},
    a.norm + y.norm + 2 ≤ b.norm → rotationDefect pos a (b * y) = rotationDefect pos a b := by
  suffices h : ∀ (L : List (α × Bool)) (b : FreeGroup α), a.norm + L.length + 2 ≤ b.norm →
      rotationDefect pos a (b * FreeGroup.mk L) = rotationDefect pos a b by
    intro b hb
    rw [← mk_toWord (x := y)]
    exact h _ b hb
  intro L
  induction L with
  | nil => intro b _; rw [← one_eq_mk, mul_one]
  | cons x L ih =>
    intro b hb
    rw [List.length_cons] at hb
    have h1 : b.norm ≤ (b * FreeGroup.mk [x]).norm + 1 := by
      have h := norm_mul_le (b * FreeGroup.mk [x]) (FreeGroup.mk [x])⁻¹
      rw [mul_inv_cancel_right, norm_inv_eq] at h
      exact h.trans (Nat.add_le_add_left (by simpa using norm_mk_le (L₁ := [x])) _)
    rw [show x :: L = [x] ++ L from rfl, ← mul_mk, ← mul_assoc, ih _ (by omega),
      rotationDefect_mul_letter pos (by omega)]

/-- A homomorphism of free groups stretches lengths by a bounded factor. -/
theorem exists_norm_map_le [Fintype α] (ρ : FreeGroup α →* FreeGroup α) :
    ∃ K, ∀ z, (ρ z).norm ≤ K * z.norm := by
  refine ⟨∑ x : α × Bool, (ρ (FreeGroup.mk [x])).norm, fun z => ?_⟩
  rw [← mk_toWord (x := z)]
  conv_rhs => rw [FreeGroup.norm, toWord_mk, isReduced_toWord.reduce_eq]
  generalize z.toWord = L
  induction L with
  | nil => simp [← one_eq_mk]
  | cons x L ih =>
    rw [show x :: L = [x] ++ L from rfl, ← mul_mk, _root_.map_mul, List.singleton_append,
      List.length_cons, Nat.mul_succ, add_comm _ (∑ _, _)]
    exact (norm_mul_le _ _).trans (Nat.add_le_add (Finset.single_le_sum
      (f := fun x => (ρ (FreeGroup.mk [x])).norm) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)) ih)

variable {pos} {R : List (α × Bool)} {σ : ℤ} (hR : IsBoundaryWord pos R σ)

include hR

/-- The coboundary at the boundary word. -/
theorem IsBoundaryWord.rotationDefect_self_eq (z : FreeGroup α) :
    rotationDefect pos z (FreeGroup.mk R) =
      if z = 1 ∨ z = (FreeGroup.mk R)⁻¹ then 0 else -σ := by
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [rotationDefect, rotation_one]
    · rw [rotationDefect, inv_mul_cancel, rotation_one, rotation_inv]
      ring
  · rw [not_or] at h
    exact hR.rotationDefect_eq h.1 h.2

/-- **Invariance of the coboundary** under automorphisms that fix the boundary word. -/
theorem IsBoundaryWord.rotationDefect_map [Fintype α] [Nonempty α]
    (ρ : FreeGroup α ≃* FreeGroup α) (hρ : ρ (FreeGroup.mk R) = FreeGroup.mk R)
    (u v : FreeGroup α) :
    rotationDefect pos (ρ u) (ρ v) = rotationDefect pos u v := by
  obtain ⟨K, hK⟩ := exists_norm_map_le ρ.toMonoidHom
  obtain ⟨K', hK'⟩ := exists_norm_map_le ρ.symm.toMonoidHom
  refine eq_of_sub_eq_zero ?_
  rw [hR.eq_const (f := fun w => rotationDefect pos (ρ u) (ρ w) - rotationDefect pos u w)
    ⟨K' * (K * u.norm + K + 2) + u.norm + 3, fun w x hw => ?_⟩ (fun w => ?_) v]
  · simp [rotationDefect, rotation_one]
  · have h1 : K * u.norm + K + 2 ≤ (ρ w).norm := by
      by_contra hlt
      have h : w.norm ≤ K' * (ρ w).norm := by simpa using hK' (ρ w)
      have := Nat.mul_le_mul_left K' (Nat.le_of_lt (Nat.not_le.1 hlt))
      rw [FreeGroup.norm] at h
      omega
    have hx : (FreeGroup.mk [x]).norm ≤ 1 := by simpa using norm_mk_le (L₁ := [x])
    have hu := hK u
    have hxK := (hK (FreeGroup.mk [x])).trans (Nat.mul_le_mul_left K hx)
    simp only [MulEquiv.coe_toMonoidHom, mul_one] at hu hxK
    rw [_root_.map_mul, rotationDefect_mul_of_le pos (by omega),
      rotationDefect_mul_of_le pos (by simp only [FreeGroup.norm] at hx hw ⊢; omega)]
  · have e : ∀ a b : FreeGroup α, rotationDefect pos a (b * FreeGroup.mk R) =
        rotationDefect pos a b + rotationDefect pos (a * b) (FreeGroup.mk R) -
          rotationDefect pos b (FreeGroup.mk R) :=
      fun a b => rotationDefect_mul a b _
    have hiff : ∀ z, (ρ z = 1 ∨ ρ z = (FreeGroup.mk R)⁻¹) ↔
        (z = 1 ∨ z = (FreeGroup.mk R)⁻¹) := fun z => by
      conv_lhs => rw [← hρ, ← _root_.map_inv, ρ.injective.eq_iff, map_eq_one_iff ρ ρ.injective]
    simp only [_root_.map_mul, hρ, e, hR.rotationDefect_self_eq]
    simp only [← _root_.map_mul, hiff]
    ring

/-- **Functoriality of the turns.** An automorphism that fixes the boundary word changes the sum
of turns by a homomorphism. -/
theorem IsBoundaryWord.rotation_map_mul [Fintype α] [Nonempty α]
    (ρ : FreeGroup α ≃* FreeGroup α) (hρ : ρ (FreeGroup.mk R) = FreeGroup.mk R)
    (u v : FreeGroup α) :
    rotation pos (ρ (u * v)) - rotation pos (u * v) =
      (rotation pos (ρ u) - rotation pos u) + (rotation pos (ρ v) - rotation pos v) := by
  have h := hR.rotationDefect_map ρ hρ u v
  simp only [rotationDefect, ← _root_.map_mul] at h
  linarith

end DefectTQFT
