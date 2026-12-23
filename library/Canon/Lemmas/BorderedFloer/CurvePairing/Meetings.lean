/-
Where translates of two periodic words pass through one square.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Linking
import Canon.Lemmas.BorderedFloer.CurvePairing.WordVertices

/-!
# Meetings of two words

The label of a vertex of each of two periodic words is the element that translates the second
vertex to the first.  Two pairs of vertices with one label are joined by a run of matched letters,
and a run has one start.

## Main definitions

* `BorderedFloer.CurvePairing.label`: the translation between two vertices.
* `BorderedFloer.CurvePairing.Joined`: the two squares at a pair of letters have one label.

## Main statements

* `BorderedFloer.CurvePairing.joined_iff_matched`: joined letters are matched.
* `BorderedFloer.CurvePairing.exists_run_of_label_eq`: equal labels lie on one run.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus

variable {k k' : ℕ} (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)

/-- The translation of the second vertex to the first. -/
def label (n m : ℤ) : FreeGroup (Fin 2) :=
  vertex w n * (vertex w' m)⁻¹

/-- The offset of the square at an end of a letter. -/
def offset (b : Bool) : ℤ :=
  if b then 1 else 0

/-- The square behind a pair of letters and the one ahead have one label. -/
def Joined (n m : ℤ) (b : Bool) : Prop :=
  label w w' (n + 1) (m + offset b) = label w w' n (m + offset (!b))

variable {w w'}

/-- Labels under shifts by periods. -/
theorem label_add_period (n m a c : ℤ) :
    label w w' (n + a * (k + 1)) (m + c * (k' + 1)) =
      periodWord w ^ a * label w w' n m * periodWord w' ^ (-c) := by
  simp only [label, vertex_add_mul_period, mul_inv_rev, ← zpow_neg, mul_assoc]

/-- Two labels agree when the segments between the vertices agree. -/
theorem label_eq_iff (n m n' m' : ℤ) :
    label w w' n' m' = label w w' n m ↔
      (vertex w n)⁻¹ * vertex w n' = (vertex w' m)⁻¹ * vertex w' m' := by
  rw [label, label, mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul]

/-- Joined letters are equal, or opposite when the second word runs backwards. -/
theorem joined_iff (n m : ℤ) (b : Bool) :
    Joined w w' n m b ↔
      w (stepIdx k n) = if b then w' (stepIdx k' m) else w' (stepIdx k' m) + 2 := by
  rw [Joined, label_eq_iff, vertex_add_one, inv_mul_cancel_left]
  cases b
  · simp only [offset, Bool.not_false, if_true, Bool.false_eq_true, if_false, add_zero]
    rw [vertex_add_one, mul_inv_rev, inv_mul_cancel_right, FreeGroup.inv_mk,
      ← FreeGroup.toWord_inj, FreeGroup.toWord_mk, FreeGroup.toWord_mk]
    generalize w (stepIdx k n) = p
    generalize w' (stepIdx k' m) = q
    revert p q; decide
  · simp only [offset, Bool.not_true, if_true, Bool.false_eq_true, if_false, add_zero]
    rw [vertex_add_one, inv_mul_cancel_left, ← FreeGroup.toWord_inj, FreeGroup.toWord_mk,
      FreeGroup.toWord_mk]
    generalize w (stepIdx k n) = p
    generalize w' (stepIdx k' m) = q
    revert p q; decide

/-- Joined letters are matched points of the arc systems. -/
theorem joined_iff_matched {r r' : ℕ} (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2)) (n m : ℤ) (b : Bool) :
    Joined w w' n m b ↔ (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ')
      (stepIdx k n, stepIdx k' m, b) := by
  rw [joined_iff, matched_wordSystem_iff]

/-- The step forward of the second word in a direction. -/
def direction (b : Bool) : ℤ :=
  if b then 1 else -1

/-- The label does not change along joined letters. -/
theorem label_run (n m : ℤ) (b : Bool) :
    ∀ T : ℕ, (∀ t < T, Joined w w' (n + t) (m + t * direction b) b) →
      label w w' (n + T) (m + T * direction b + offset (!b)) = label w w' n (m + offset (!b))
  | 0, _ => by simp
  | T + 1, h => by
    rw [← label_run n m b T fun t ht => h t (by omega), ← h T (by omega)]
    cases b <;> simp [offset, direction] <;> congr 1 <;> ring

/-- Vertices with one label are joined by a run. -/
theorem exists_run_of_label_eq (hw : IsReducedWord w) (hw' : IsReducedWord w') (n m m' : ℤ)
    (d : ℕ) (h : label w w' (n + d) m' = label w w' n m) :
    ∃ (b : Bool) (m₀ : ℤ), m = m₀ + offset (!b) ∧ m' = m₀ + d * direction b + offset (!b) ∧
      ∀ t < d, Joined w w' (n + t) (m₀ + t * direction b) b := by
  have hL := congrArg FreeGroup.toWord ((label_eq_iff n m (n + d) m').1 h)
  rw [toWord_inv_vertex_mul_vertex hw] at hL
  rcases le_total m m' with hm | hm <;> obtain ⟨e, rfl⟩ := Int.le.dest hm
  · rw [toWord_inv_vertex_mul_vertex hw'] at hL
    obtain rfl : e = d := by simpa [segment] using (congrArg List.length hL).symm
    refine ⟨true, m, by simp [offset], by simp [offset, direction], fun t ht => ?_⟩
    rw [joined_iff, if_pos rfl]
    simp only [direction, if_true, mul_one]
    exact PuncturedTorus.dirLetter_injective (congrFun (List.ofFn_inj.1 hL) ⟨t, ht⟩)
  · rw [show (vertex w' (m' + e))⁻¹ * vertex w' m' =
        ((vertex w' m')⁻¹ * vertex w' (m' + e))⁻¹ by simp, FreeGroup.toWord_inv,
      toWord_inv_vertex_mul_vertex hw'] at hL
    obtain rfl : e = d := by
      simpa [segment, FreeGroup.invRev] using (congrArg List.length hL).symm
    refine ⟨false, m' + e - 1, by simp [offset], by simp [offset, direction]; ring,
      fun t ht => ?_⟩
    rw [joined_iff, if_neg Bool.false_ne_true]
    have h1 := congrArg (fun L : List (Fin 2 × Bool) => L[t]?) hL
    simp [segment, FreeGroup.invRev, ht] at h1
    have key : ∀ p q : ZMod 4,
        dirLetter p = ((dirLetter q).1, !(dirLetter q).2) → p = q + 2 := by decide
    refine key _ _ (h1.trans ?_)
    have e1 : m' + (e : ℤ) - 1 + t * direction false = m' + ((e - 1 - t : ℕ) : ℤ) := by
      simp only [direction, Bool.false_eq_true, if_false]
      push_cast [Nat.cast_sub (show t ≤ e - 1 by omega), Nat.cast_sub (show 1 ≤ e by omega)]
      ring
    rw [e1]

/-- A run does not turn round: neighbouring letters are joined in one direction. -/
theorem joined_pred_of_meet (hw : IsReducedWord w) {n m m₁ : ℤ}
    {b b₁ : Bool} (h : Joined w w' n m b) (h₁ : Joined w w' (n + 1) m₁ b₁)
    (he : m + offset b = m₁ + offset (!b₁)) : b₁ = b ∧ m₁ = m + direction b := by
  cases b <;> cases b₁ <;> simp [offset] at he
  · exact ⟨rfl, by simp [direction]; omega⟩
  · exfalso
    obtain rfl : m = m₁ := by omega
    rw [joined_iff, if_neg Bool.false_ne_true] at h
    rw [joined_iff, if_pos rfl, stepIdx_add_one] at h₁
    exact hw (stepIdx k n) (by rw [h₁, h, add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero])
  · exfalso
    obtain rfl : m = m₁ := by omega
    rw [joined_iff, if_pos rfl] at h
    rw [joined_iff, if_neg Bool.false_ne_true, stepIdx_add_one] at h₁
    exact hw (stepIdx k n) (by rw [h₁, h])
  · exact ⟨rfl, by simp [direction]; omega⟩

/-- Two joined pairs that leave one pair of squares forwards are the same. -/
theorem joined_unique (hw' : IsReducedWord w') {n m m₁ : ℤ} {b b₁ : Bool}
    (h : Joined w w' n m b) (h₁ : Joined w w' n m₁ b₁)
    (he : m + offset (!b) = m₁ + offset (!b₁)) : b₁ = b ∧ m₁ = m := by
  cases b <;> cases b₁ <;> simp [offset] at he
  · exact ⟨rfl, by omega⟩
  · exfalso
    obtain rfl : m₁ = m + 1 := he.symm
    rw [joined_iff, if_neg Bool.false_ne_true] at h
    rw [joined_iff, if_pos rfl, stepIdx_add_one] at h₁
    exact hw' (stepIdx k' m) (h₁.symm.trans h)
  · exfalso
    obtain rfl : m = m₁ + 1 := he
    rw [joined_iff, if_pos rfl, stepIdx_add_one] at h
    rw [joined_iff, if_neg Bool.false_ne_true] at h₁
    exact hw' (stepIdx k' m₁) (h.symm.trans h₁)
  · exact ⟨rfl, by omega⟩

end BorderedFloer.CurvePairing
