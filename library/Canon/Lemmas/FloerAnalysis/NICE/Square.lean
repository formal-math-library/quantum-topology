/-
A positive domain of squares with four units of corners is an embedded rectangle.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Rectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A positive domain of squares with four corners is a rectangle

A domain of squares whose marked quadrants carry at most four units, and for which every circle
passes through a marked vertex or through a vertex with four zero quadrants, is the indicator of
the rectangle at any of its marked quadrants.

## Main statements

* `FloerAnalysis.DartMap.exists_rectangle_balanced_sub`: the rectangle below the domain.
* `FloerAnalysis.DartMap.eq_indicator`: equality when every circle has a marked or empty vertex.
-/

namespace FloerAnalysis

namespace DartMap

variable {H : Type*} {M : DartMap H}

open Classical in
/-- A domain of squares with at most four units on marked quadrants has the rectangle at a marked
quadrant below it, agrees with it at the marked vertices, which are its four corners, and what
is left is balanced. -/
theorem exists_rectangle_balanced_sub [Fintype H] {C : H → Prop} {D : H → ℤ}
    (hS : IsSquareDomain M C D) (hfour : ∑ k with C k, D k ≤ 4) {h : H} (hc : C h)
    (ht : M.IsTip D h) :
    ∃ L n, Rectangle M h L n ∧ (∀ k, M.indicator h L n k ≤ D k) ∧
      (∀ k, C k → D k = M.indicator h L n k) ∧
      (∀ k, M.Balanced (D - M.indicator h L n) k) ∧
      (∀ k, C k ↔ ∃ a b, (a = 0 ∨ a = L) ∧ (b = 0 ∨ b = n) ∧
        M.AtVertex (M.pos h a b) k) ∧
      M.IsTip D (M.rot (M.pos h L 0)) ∧ M.IsTip D (M.rot (M.rot (M.pos h L n))) ∧
      M.IsTip D (M.rot (M.rot (M.rot (M.pos h 0 n)))) := by
  obtain ⟨L, n, hR, hle, ⟨cL, tL⟩, ⟨cT, tT⟩, ⟨cN, tN⟩⟩ := exists_rectangle hS hc ht
  have hL := hR.width_pos
  have hn := hR.height_pos
  have d12 : h ≠ M.rot (M.pos h L 0) := fun e => by
    have := congrArg M.colour e; simp [colour_rot, colour_pos] at this
  have d14 : h ≠ M.rot (M.rot (M.rot (M.pos h 0 n))) := fun e => by
    have := congrArg M.colour e; simp [colour_rot, colour_pos] at this
  have d23 : M.rot (M.pos h L 0) ≠ M.rot (M.rot (M.pos h L n)) := fun e => by
    have := congrArg M.colour e; simp [colour_rot, colour_pos] at this
  have d34 : M.rot (M.rot (M.pos h L n)) ≠ M.rot (M.rot (M.rot (M.pos h 0 n))) := fun e => by
    have := congrArg M.colour e; simp [colour_rot, colour_pos] at this
  have d13 : h ≠ M.rot (M.rot (M.pos h L n)) :=
    hR.pos_ne_rot_rot 0 L 0 n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl
  have d24 : M.rot (M.pos h L 0) ≠ M.rot (M.rot (M.rot (M.pos h 0 n))) := fun e =>
    hR.pos_ne_rot_rot L 0 0 n le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl (M.rot.injective e)
  let T : Finset H := {h, M.rot (M.pos h L 0), M.rot (M.rot (M.pos h L n)),
    M.rot (M.rot (M.rot (M.pos h 0 n)))}
  have hTcard : ∑ k ∈ T, D k = 4 := by
    simp only [T]
    rw [Finset.sum_insert (by simp [d12, d13, d14]), Finset.sum_insert (by simp [d23, d24]),
      Finset.sum_pair d34, ht.1, tL.1, tT.1, tN.1]
    rfl
  have hrot : ∀ k, (C (M.rot k) ↔ C k) := hS.mark_rot
  have hTC : ∀ k ∈ T, C k := by
    intro k hk
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    exacts [hc, (hrot _).2 cL, (hS.mark_rot_rot _).2 cT, (hS.mark_rot_rot_rot _).2 cN]
  have hout : ∀ k, C k → k ∉ T → D k = 0 := by
    intro k hk hkT
    have hsub : insert k T ⊆ ({k | C k} : Finset H) := fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simp [hk]
      · simp [hTC q hq]
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := D) hsub fun i _ _ => hS.nonneg i
    rw [Finset.sum_insert hkT, hTcard] at this
    linarith [hS.nonneg k]
  have hcorner : ∀ k, C k ↔ ∃ a b, (a = 0 ∨ a = L) ∧ (b = 0 ∨ b = n) ∧
      M.AtVertex (M.pos h a b) k := by
    intro k
    constructor
    · intro hk
      obtain ⟨q, hq, hkq⟩ : ∃ q, M.IsTip D q ∧ M.AtVertex k q := by
        rcases hS.tip k hk with e | e | e | e
        exacts [⟨_, e, Or.inl rfl⟩, ⟨_, e, Or.inr (Or.inl rfl)⟩,
          ⟨_, e, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨_, e, Or.inr (Or.inr (Or.inr rfl))⟩]
      have hqT : q ∈ T := by
        by_contra hqT
        have := hout q ((hkq.iff hrot).2 hk) hqT
        rw [hq.1] at this
        omega
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
      rcases hqT with e | e | e | e <;> subst e
      · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, hkq.symm⟩
      · exact ⟨L, 0, Or.inr rfl, Or.inl rfl, (M.atVertex_refl _).rot.trans hkq.symm⟩
      · exact ⟨L, n, Or.inr rfl, Or.inr rfl, (M.atVertex_refl _).rot.rot.trans hkq.symm⟩
      · exact ⟨0, n, Or.inl rfl, Or.inr rfl, (M.atVertex_refl _).rot.rot.rot.trans hkq.symm⟩
    · rintro ⟨a, b, ha, hb, hk⟩
      refine (hk.iff hrot).2 ?_
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [hc, cN, cL, cT]
  -- what is left vanishes at the marked vertices
  have hzero : ∀ k, C k → D k = M.indicator h L n k := by
    have atC : ∀ a b, a ≤ L → b ≤ n →
        D (M.pos h a b) = (if a < L ∧ b < n then 1 else 0) →
        D (M.rot (M.pos h a b)) = (if 0 < a ∧ b < n then 1 else 0) →
        D (M.rot (M.rot (M.pos h a b))) = (if 0 < a ∧ 0 < b then 1 else 0) →
        D (M.rot (M.rot (M.rot (M.pos h a b)))) = (if a < L ∧ 0 < b then 1 else 0) →
        ∀ k, M.AtVertex (M.pos h a b) k → D k = M.indicator h L n k := by
      intro a b ha hb e0 e1 e2 e3 k hk
      obtain ⟨i0, i1, i2, i3⟩ := hR.indicator_pos ha hb
      rcases hk with rfl | rfl | rfl | rfl
      exacts [e0.trans i0.symm, e1.trans i1.symm, e2.trans i2.symm, e3.trans i3.symm]
    intro k hk
    obtain ⟨a, b, ha, hb, hkab⟩ := (hcorner k).1 hk
    obtain ⟨h1, h2, h3, h4⟩ := ht
    obtain ⟨l1, l2, l3, l4⟩ := tL
    obtain ⟨t1, t2, t3, t4⟩ := tT
    obtain ⟨m1, m2, m3, m4⟩ := tN
    rw [M.rot_four] at l4 t3 t4 m2 m3 m4
    refine atC a b (by omega) (by omega) ?_ ?_ ?_ ?_ k hkab <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [*]
  refine ⟨L, n, hR, hle, hzero, fun k => ?_, hcorner, tL, tT, tN⟩
  by_cases hk : C k
  · simp only [Balanced, Pi.sub_apply, hzero k hk, hzero _ ((hrot _).2 hk),
      hzero _ ((hS.mark_rot_rot _).2 hk), hzero _ ((hS.mark_rot_rot_rot _).2 hk), sub_self]
  · have b1 := hS.balanced k hk
    have b2 := hR.balanced_indicator k fun a b ha hb => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> apply hk <;>
        exact (hcorner k).2 ⟨a, b, ha, hb, by simp [AtVertex, e]⟩
    simp only [Balanced, Pi.sub_apply] at b1 b2 ⊢
    omega

open Classical in
/-- A domain of squares with at most four units on marked quadrants is the indicator of the
rectangle at a marked quadrant, and its marked vertices are the four corners of the rectangle. -/
theorem eq_indicator [Fintype H] {C : H → Prop} {D : H → ℤ} (hS : IsSquareDomain M C D)
    (hline : ∀ k, ∃ m : ℕ, C (M.east^[m] k) ∨ (D (M.east^[m] k) = 0 ∧
      D (M.rot (M.east^[m] k)) = 0 ∧ D (M.rot (M.rot (M.east^[m] k))) = 0 ∧
      D (M.rot (M.rot (M.rot (M.east^[m] k)))) = 0))
    (hfour : ∑ k with C k, D k ≤ 4) {h : H} (hc : C h) (ht : M.IsTip D h) :
    ∃ L n, Rectangle M h L n ∧ D = M.indicator h L n ∧
      (∀ k, C k ↔ ∃ a b, (a = 0 ∨ a = L) ∧ (b = 0 ∨ b = n) ∧
        M.AtVertex (M.pos h a b) k) ∧
      M.IsTip D (M.rot (M.pos h L 0)) ∧ M.IsTip D (M.rot (M.rot (M.pos h L n))) ∧
      M.IsTip D (M.rot (M.rot (M.rot (M.pos h 0 n)))) := by
  obtain ⟨L, n, hR, hle, hzero, hbal, hcorner, tL, tT, tN⟩ :=
    exists_rectangle_balanced_sub hS hfour hc ht
  have hind : D - M.indicator h L n = 0 := by
    refine eq_zero_of_balanced (M := M) (fun k => ?_) hbal (fun k => ?_)
    · simp only [Pi.sub_apply, hS.faceConstant k, hR.next_indicator k]
    · obtain ⟨m, hm⟩ := hline k
      refine ⟨m, ?_⟩
      generalize M.east^[m] k = v at hm ⊢
      simp only [Pi.sub_apply]
      rcases hm with hv | ⟨z0, z1, z2, z3⟩
      · simp only [hzero v hv, hzero _ ((hS.mark_rot _).2 hv), hzero _ ((hS.mark_rot_rot _).2 hv),
          hzero _ ((hS.mark_rot_rot_rot _).2 hv), sub_self, and_self]
      · have key : ∀ q, D q = 0 → D q - M.indicator h L n q = 0 := fun q hq => by
          have h1 := hle q
          have h0 : 0 ≤ M.indicator h L n q := by rw [indicator]; split_ifs <;> omega
          omega
        exact ⟨key _ z0, key _ z1, key _ z2, key _ z3⟩
  exact ⟨L, n, hR, sub_eq_zero.1 hind, hcorner, tL, tT, tN⟩

end DartMap

end FloerAnalysis
