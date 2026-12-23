/-
Sides of a box and their ends.
-/
import Canon.Lemmas.FerromagneticPoint.Rectangles
import Canon.Lemmas.FerromagneticPoint.Rim

/-!
# Sides of a box and their ends

Boxes in the torus whose lower side is known from the upper one: reflections, wider boxes, and the
halves of the upper side.

## Main definitions

* `ComparisonTheorems.RandomBond.leftHook`, `ComparisonTheorems.RandomBond.rightHook`: a side of a box together
  with an end of the upper side.

## Main results

* `ComparisonTheorems.RandomBond.Tells.of_noise_le`: less noise tells more.
* `ComparisonTheorems.RandomBond.exists_half`: one half of the upper side is known too.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- Less noise tells more. -/
theorem Tells.of_noise_le {V E : Type*} [Fintype E] [DecidableEq E] {ends : E → V × V} {p q : E → ℝ}
    {W A B : Set V} {ε : ℝ} (h : Tells ends p W A B ε) (hqp : ∀ e, q e ≤ p e)
    (hp : ∀ e, p e ≤ 1 / 2) : Tells ends q W A B ε := by
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_noise_eq_sum hqp hp
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  refine ⟨fun c => ∑ n, ρ n * F (c + n), fun c => sum_nonneg fun n _ => mul_nonneg (hρ₀ n) (h0 _),
    fun c c' hc => sum_congr rfl fun n _ => ?_, fun c σ a b hab ha hb => ?_, le_of_eq_of_le ?_ h3⟩
  · exact congrArg (ρ n * ·) (h1 fun e he => congrArg (· + n e) (hc e he))
  · rw [← hρ₁, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_add, add_right_comm]
    exact le_mul_of_one_le_right (hρ₀ n) (h2 _ σ a b hab ha hb)
  · simp only [noiseMean, hρ, mul_sum, sum_mul]
    refine sum_comm.trans (.trans (sum_congr rfl fun n _ => ?_) sum_comm)
    refine Fintype.sum_equiv (Equiv.addRight n) _ _ fun c => ?_
    have h4 : c + n + n = c := by
      rw [add_assoc, show n + n = 0 from funext fun e => CharTwo.add_self_eq_zero _, add_zero]
    rw [Equiv.coe_addRight, h4]
    ring

/-- The left side of a box and the beginning of its upper side. -/
def leftHook (L h a : ℕ) : Set (ZMod L × ZMod L) :=
  {v | v.1.val = 0 ∧ v.2.val ≤ h ∨ v.1.val ≤ a ∧ v.2.val = h}

/-- The right side of a box and the end of its upper side. -/
def rightHook (L h l b : ℕ) : Set (ZMod L × ZMod L) :=
  {v | v.1.val = l ∧ v.2.val ≤ h ∨ (b ≤ v.1.val ∧ v.1.val ≤ l) ∧ v.2.val = h}

/-- Membership in terms of coordinates. -/
theorem mem_leftHook {L h a : ℕ} {v : ZMod L × ZMod L} :
    v ∈ leftHook L h a ↔ v.1.val = 0 ∧ v.2.val ≤ h ∨ v.1.val ≤ a ∧ v.2.val = h :=
  Iff.rfl

/-- Membership in terms of coordinates. -/
theorem mem_rightHook {L h l b : ℕ} {v : ZMod L × ZMod L} :
    v ∈ rightHook L h l b ↔
      v.1.val = l ∧ v.2.val ≤ h ∨ (b ≤ v.1.val ∧ v.1.val ≤ l) ∧ v.2.val = h :=
  Iff.rfl

/-- The place of a face on the rim in terms of its coordinates. -/
theorem exists_rimPlace_eq {L x y : ℕ} (c : ℤ) (v : ZMod L × ZMod L) :
    ∃ i, rimPlace x y c v = (if i < c then i + 2 * (x + y) else i) ∧
      (v.2.val = y ∧ i = 2 * y + x + (x - v.1.val) ∨ v.2.val ≠ y ∧ v.1.val = 0 ∧ i = y - v.2.val ∨
        v.2.val ≠ y ∧ v.1.val ≠ 0 ∧ v.2.val = 0 ∧ i = y + v.1.val ∨
        v.2.val ≠ y ∧ v.1.val ≠ 0 ∧ v.2.val ≠ 0 ∧ i = y + x + v.2.val) := by
  refine ⟨_, rfl, ?_⟩
  simpa [coord] using rimIndex_cases 0 x 0 y (coord v)

/-- The right side of a box and the end of its upper side are connected. -/
theorem linked_rightHook {L h l b : ℕ} [NeZero L] (hb : b ≤ l) (hl : l + 2 ≤ L) (hh : h + 2 ≤ L)
    {u v : ZMod L × ZMod L} (hu : u ∈ rightHook L h l b) (hv : v ∈ rightHook L h l b) :
    Linked (edgeFaces L) (box L 0 l 0 h) (· ∈ rightHook L h l b) u v := by
  have h1 : ((l : ZMod L)).val = l := ZMod.val_natCast_of_lt (by omega)
  have h2 : ((h : ZMod L)).val = h := ZMod.val_natCast_of_lt (by omega)
  have key : ∀ u ∈ rightHook L h l b,
      Linked (edgeFaces L) (box L 0 l 0 h) (· ∈ rightHook L h l b) u (l, h) := fun u hu => by
    have h3 : rightHook L h l b ⊆ box L 0 l 0 h := fun v hv => by
      rw [mem_rightHook] at hv; rw [mem_box]; omega
    rcases hu with hu | hu
    · refine linked_box (x₁ := l) (x₂ := l) (y₁ := 0) (y₂ := h) hl (fun v hv => ?_) h3 ?_ ?_
      · rw [mem_box] at hv; rw [mem_rightHook]; omega
      · rw [mem_box]; omega
      · rw [mem_box]; dsimp only; omega
    · refine linked_box (x₁ := b) (x₂ := l) (y₁ := h) (y₂ := h) hl (fun v hv => ?_) h3 ?_ ?_
      · rw [mem_box] at hv; rw [mem_rightHook]; omega
      · rw [mem_box]; omega
      · rw [mem_box]; dsimp only; omega
  exact (key u hu).trans (key v hv).symm

/-- **One half of the upper side.** If the upper side is known from the lower one, then so is its
left half. -/
theorem exists_half {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (h l : ℕ), 0 < h → 0 < l → l + 2 ≤ L → h + 2 ≤ L →
      Tells (edgeFaces L) (fun _ => p) (box L 0 l 0 h) (box L 0 l 0 0) (box L 0 l h h) ε →
      Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (box L 0 l 0 0) (box L 0 (l / 2) h h) δ := by
  obtain ⟨ε, hε, key⟩ := exists_box_tells_or_tells hq hqp hp hδ
  refine ⟨ε, hε, fun L _ h l hh hl' hl hhL h₁ => ?_⟩
  have h2 : ((h : ZMod L)).val = h := ZMod.val_natCast_of_lt (by omega)
  have h4 : ((0 : ZMod L)).val = 0 := ZMod.val_zero
  have hlt : ∀ (u v : ZMod L × ZMod L), (u ∈ box L 0 (l / 2) h h ∧ v ∈ box L 0 l 0 0 ∨
      u ∈ box L 0 l 0 0 ∧ v ∈ box L (l / 2 + 1) l h h) →
      rimPlace l h (2 * h + l + (l - (l / 2 : ℕ))) u <
        rimPlace l h (2 * h + l + (l - (l / 2 : ℕ))) v := fun u v huv => by
    simp only [mem_box] at huv
    obtain ⟨i, h5, hi⟩ := exists_rimPlace_eq (x := l) (y := h) (2 * h + l + (l - (l / 2 : ℕ))) u
    obtain ⟨j, h6, hj⟩ := exists_rimPlace_eq (x := l) (y := h) (2 * h + l + (l - (l / 2 : ℕ))) v
    rw [h5, h6]
    clear h5 h6
    split_ifs <;> omega
  have hS : box L 0 l h h ⊆ box L 0 (l / 2) h h ∪ box L (l / 2 + 1) l h h := fun v hv => by
    simp only [Set.mem_union, mem_box] at *; omega
  have hA : box L 0 l 0 0 ⊆ rim L l h := fun v hv => by
    rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
  have hB : ∀ a, box L a l h h ⊆ rim L l h := fun a v hv => by
    rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
  have hB' : box L 0 (l / 2) h h ⊆ box L 0 l h h := fun v hv => by rw [mem_box] at *; omega
  rcases key L l h (box L 0 l 0 0) (box L 0 (l / 2) h h) (box L (l / 2 + 1) l h h)
    (2 * h + l + (l - (l / 2 : ℕ))) hl' hh hl hhL hA (hB'.trans (hB 0)) (hB _)
    ⟨(0, 0), by rw [mem_box]; dsimp only; omega⟩ ⟨(0, h), by rw [mem_box]; dsimp only; omega⟩
    (fun u hu v hv => linked_box hl subset_rfl (fun v hv => (hA hv).1) hu hv)
    (fun u hu v hv => hlt u v (.inl ⟨hu, hv⟩)) (fun u hu v hv => hlt u v (.inr ⟨hu, hv⟩))
    (h₁.mono subset_rfl subset_rfl hS le_rfl) with h₃ | h₃
  · exact h₃
  · have h5 : ∀ v : ZMod L, v.val ≤ l → ((l : ZMod L) - v).val = l - v.val := fun v hv => by
      rw [ZMod.val_sub (by rwa [ZMod.val_natCast_of_lt (by omega)]),
        ZMod.val_natCast_of_lt (by omega)]
    refine h₃.reflect l (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
    all_goals
      rw [mem_box] at *
      dsimp only
      rw [h5 _ hv.1.2]
      omega

/-- Both ends of the upper side are exchanged by a reflection. -/
theorem Tells.hook_reflect {L h l a b : ℕ} [NeZero L] {q ε : ℝ} (hl : l + 2 ≤ L) (ha : a ≤ l)
    (hb : b ≤ l)
    (h₁ : Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (leftHook L h (l - b))
      (rightHook L h l (l - a)) ε) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (leftHook L h a) (rightHook L h l b) ε := by
  have h5 : ∀ v : ZMod L, v.val ≤ l → ((l : ZMod L) - v).val = l - v.val := fun v hv => by
    rw [ZMod.val_sub (by rwa [ZMod.val_natCast_of_lt (by omega)]),
      ZMod.val_natCast_of_lt (by omega)]
  refine h₁.symm.reflect l (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  all_goals
    simp only [mem_box, mem_rightHook, mem_leftHook] at *
    rw [h5 _ (by omega)]
    omega

/-- A wider box. -/
theorem Tells.wider {L h l l' : ℕ} [NeZero L] {q p ε δ : ℝ} (hqp : q ≤ p) (hp : p ≤ 1 / 2)
    (hl : l ≤ l') (hε : ε ≤ δ)
    (h₁ : Tells (edgeFaces L) (fun _ => p) (box L 0 l 0 h) (box L 0 l 0 0) (box L 0 l h h) ε) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 l' 0 h) (box L 0 l' 0 0) (box L 0 l' h h) δ :=
  (h₁.of_noise_le (fun _ => hqp) fun _ => hp).mono (fun _ hv => ⟨⟨hv.1.1, hv.1.2.trans hl⟩, hv.2⟩)
    (fun _ hv => ⟨⟨hv.1.1, hv.1.2.trans hl⟩, hv.2⟩) (fun _ hv => ⟨⟨hv.1.1, hv.1.2.trans hl⟩, hv.2⟩)
    hε

end ComparisonTheorems.RandomBond
