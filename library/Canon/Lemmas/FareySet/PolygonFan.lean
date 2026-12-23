import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.FlipExistence

/-!
# The fan of a polygon

Every polygon has an ideal triangulation: the fan of all the diagonals from one vertex. This file
constructs it for the polygon with `m + 3` vertices, which has `2 m + 3` edges, and shows that
each of its diagonals lies in a square and can be exchanged.

## Main definitions and results

* `FareySet.Polygon.fan m`: the fan from the vertex `0` of the polygon with `m + 3` vertices.
* `FareySet.Polygon.fan_isEdge_iff`: its edges are the pairs containing `0` and the sides.
* `FareySet.Polygon.fan_isLiftedSquare`: three consecutive vertices other than `0` span with
  `0` a square cut by a diagonal of the fan.
* `FareySet.Polygon.fan_exists_isFlip`: that diagonal can be exchanged.
-/

namespace FareySet

namespace Polygon

open IdealTriangulation

/-- The labelling of the fan of the polygon with `m + 3` vertices: the pair `0`, `k` has index
`k - 1`, and the side from `k` to `k + 1`, for `1 ≤ k ≤ m + 1`, has index `m + 1 + k`. -/
def fanLabel (m : ℕ) (a b : Fin (m + 3)) : Option (Fin (2 * m + 3)) :=
  if a = b then none
  else if a.val = 0 then some ⟨b.val - 1, by omega⟩
  else if b.val = 0 then some ⟨a.val - 1, by omega⟩
  else if h : b.val = a.val + 1 then some ⟨m + 1 + a.val, by omega⟩
  else if h : a.val = b.val + 1 then some ⟨m + 1 + b.val, by omega⟩
  else none

/-- The labelling of the fan does not depend on the order of the two vertices. -/
theorem fanLabel_symm (m : ℕ) (a b : Fin (m + 3)) : fanLabel m a b = fanLabel m b a := by
  unfold fanLabel
  rcases eq_or_ne a b with h | h
  · subst h; rfl
  · have h' : b ≠ a := fun e => h e.symm
    have hv : a.val ≠ b.val := fun e => h (Fin.ext e)
    simp only [h, h', if_false]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The pairs with an index in the fan are the pairs containing `0` and the sides. -/
theorem fanLabel_isSome_iff (m : ℕ) (a b : Fin (m + 3)) :
    (fanLabel m a b).isSome ↔
      a ≠ b ∧ (a.val = 0 ∨ b.val = 0 ∨ b.val = a.val + 1 ∨ a.val = b.val + 1) := by
  unfold fanLabel
  split_ifs <;> simp_all

/-- The pairs without index in the fan. -/
theorem fanLabel_eq_none_iff (m : ℕ) (a b : Fin (m + 3)) :
    fanLabel m a b = none ↔
      a = b ∨ (a.val ≠ 0 ∧ b.val ≠ 0 ∧ b.val ≠ a.val + 1 ∧ a.val ≠ b.val + 1) := by
  unfold fanLabel
  split_ifs <;> simp_all

/-- The fan of the polygon with `m + 3` vertices: the trivial group, the `m + 2` pairs `0`,
`k` with the indices `k - 1`, and the `m + 1` sides from `k` to `k + 1`, `1 ≤ k ≤ m + 1`, with
the indices `m + 1 + k`. -/
noncomputable def fan (m : ℕ) :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin (m + 3)))) (Fin (m + 3)) (Fin (2 * m + 3)) :=
  ofPolygon (m + 3) (fanLabel m) (fanLabel_symm m)
    (by
      intro a b c d i h1 h2
      unfold fanLabel at h1 h2
      have e1 := h1
      have e2 := h2
      clear h1 h2
      split_ifs at e1 e2 <;>
        simp only [Option.some.injEq] at e1 e2 <;>
        (first
          | exact absurd e1 (by simp)
          | exact absurd e2 (by simp)
          | (have h3 := congrArg Fin.val e1
             have h4 := congrArg Fin.val e2
             simp only [] at h3 h4
             simp only [Fin.ext_iff]
             omega)))
    (by
      intro i
      by_cases hi : i.val ≤ m + 1
      · refine ⟨0, ⟨i.val + 1, by omega⟩, ?_⟩
        unfold fanLabel
        have : (0 : Fin (m + 3)) ≠ ⟨i.val + 1, by omega⟩ := by
          intro e
          have := congrArg Fin.val e
          simp at this
        simp [this]
      · refine ⟨⟨i.val - (m + 1), by omega⟩, ⟨i.val - (m + 1) + 1, by omega⟩, ?_⟩
        unfold fanLabel
        have h1 : (⟨i.val - (m + 1), by omega⟩ : Fin (m + 3)) ≠
            ⟨i.val - (m + 1) + 1, by omega⟩ := by
          intro e
          have := congrArg Fin.val e
          simp at this
        have h2 : i.val - (m + 1) ≠ 0 := by omega
        simp only [h1, if_false, h2]
        simp only [Nat.add_eq_zero_iff, h2, one_ne_zero, and_false, if_false]
        rw [dif_pos trivial]
        congr 1
        ext
        simp only []
        omega)
    (by intro a; unfold fanLabel; simp)
    (by
      intro a b c d h1 h2 h3 h4
      rw [fanLabel_isSome_iff] at h1 h2
      rw [Fin.sbtw_iff] at h3 h4
      simp only [Fin.lt_def] at h3 h4
      omega)
    (by
      intro a b hab h
      rw [fanLabel_eq_none_iff] at h
      rcases h with h | ⟨h1, h2, h3, h4⟩
      · exact absurd h hab
      · have hv : a.val ≠ b.val := fun e => hab (Fin.ext e)
        rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
        · refine ⟨⟨a.val + 1, by omega⟩, 0, ?_, ?_, ?_⟩
          · rw [fanLabel_isSome_iff]
            refine ⟨?_, Or.inr (Or.inl rfl)⟩
            intro e
            have := congrArg Fin.val e
            simp at this
          · rw [Fin.sbtw_iff]
            simp only [Fin.lt_def]
            omega
          · rw [Fin.sbtw_iff]
            simp only [Fin.lt_def]
            have : ((0 : Fin (m + 3)) : ℕ) = 0 := rfl
            omega
        · refine ⟨0, ⟨b.val + 1, by omega⟩, ?_, ?_, ?_⟩
          · rw [fanLabel_isSome_iff]
            refine ⟨?_, Or.inl rfl⟩
            intro e
            have := congrArg Fin.val e
            simp at this
          · rw [Fin.sbtw_iff]
            simp only [Fin.lt_def]
            have : ((0 : Fin (m + 3)) : ℕ) = 0 := rfl
            omega
          · rw [Fin.sbtw_iff]
            simp only [Fin.lt_def]
            omega)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩

/-- The indices of the pairs of vertices in the fan. -/
theorem fan_label (m : ℕ) (a b : Fin (m + 3)) : (fan m).label s(a, b) = fanLabel m a b :=
  rfl

/-- The edges of the fan are the pairs containing the vertex `0` and the sides. -/
theorem fan_isEdge_iff (m : ℕ) (a b : Fin (m + 3)) :
    (fan m).IsEdge s(a, b) ↔
      a ≠ b ∧ (a = 0 ∨ b = 0 ∨ b.val = a.val + 1 ∨ a.val = b.val + 1) := by
  change (fanLabel m a b).isSome ↔ _
  rw [fanLabel_isSome_iff, Fin.ext_iff (a := a), Fin.ext_iff (a := b)]
  rfl

/-- Three consecutive vertices `a`, `b`, `c` other than `0` span with `0` a square of the fan,
cut by the diagonal from `b` to `0`. -/
theorem fan_isLiftedSquare (m : ℕ) {a b c : Fin (m + 3)} (ha : 0 < a.val)
    (hb : b.val = a.val + 1) (hc : c.val = b.val + 1) : (fan m).IsLiftedSquare a b c 0 := by
  have h0 : ((0 : Fin (m + 3)) : ℕ) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sbtw_iff]
    simp only [Fin.lt_def]
    omega
  · rw [Fin.sbtw_iff]
    simp only [Fin.lt_def]
    omega
  all_goals
    rw [fan_isEdge_iff]
    refine ⟨fun e => ?_, ?_⟩
    · have h := congrArg Fin.val e
      omega
    · first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl (by omega)))

/-- In the fan, the diagonal from a vertex `b` with neighbours `a` and `c` other than `0` to
the vertex `0` can be exchanged for the diagonal from `a` to `c`. -/
theorem fan_exists_isFlip (m : ℕ) {a b c : Fin (m + 3)} (ha : 0 < a.val)
    (hb : b.val = a.val + 1) (hc : c.val = b.val + 1) :
    ∃ (i : Fin (2 * m + 3))
      (T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin (m + 3)))) (Fin (m + 3))
        (Fin (2 * m + 3))),
      (fan m).label s(b, 0) = some i ∧ (fan m).IsFlip T' i ∧ T'.label s(a, c) = some i := by
  have h0 : ((0 : Fin (m + 3)) : ℕ) = 0 := rfl
  have hk : (fan m).label s(b, 0) = some ⟨b.val - 1, by omega⟩ := by
    rw [fan_label]
    unfold fanLabel
    have h1 : b ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      omega
    have h2 : b.val ≠ 0 := by omega
    simp [h1, h2]
  have hne : ∀ (x y : Fin (m + 3)) (j : ℕ) (hj : j < 2 * m + 3),
      (x.val = 0 → y.val - 1 ≠ j) → (y.val = 0 → x.val - 1 ≠ j) → j ≤ m + 1 →
      (fan m).label s(x, y) ≠ some ⟨j, hj⟩ := by
    intro x y j hj h1 h2 h3
    rw [fan_label]
    unfold fanLabel
    split_ifs <;> simp only [ne_eq, Option.some.injEq, Fin.mk.injEq, reduceCtorEq,
      not_false_eq_true] <;> omega
  obtain ⟨T', hT', hl⟩ := (fan_isLiftedSquare m ha hb hc).exists_isFlip hk
    (hne a b _ _ (by omega) (by omega) (by omega))
    (hne b c _ _ (by omega) (by omega) (by omega))
    (hne c 0 _ _ (by omega) (by omega) (by omega))
    (hne 0 a _ _ (by omega) (by omega) (by omega))
  exact ⟨_, T', hk, hT', hl⟩

end Polygon

end FareySet
