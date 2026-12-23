/-
The glued quadratic functional is one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.WickSetting

/-!
# The glued quadratic functional

* `BVBFV.SeamData.isQuadratic_glued`: the glued functional is an even formal quadratic functional.
* `BVBFV.SeamData.glued_left_second`: it does not join fields of the second kind to the first
  space.
-/

open Finset

universe u

noncomputable section

namespace BVBFV.SeamData

variable {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D] (d : SeamData W₁ W₂ D)

/-- The glued functional vanishes off lists of two entries. -/
theorem glued_eq_zero_of_length {l : List (W₁.prod W₂).Point} (h : l.length ≠ 2) :
    d.glued l = 0 := by
  match l, h with
  | [], _ => rfl
  | [⟨Sum.inl _, _⟩], _ => rfl
  | [⟨Sum.inr _, _⟩], _ => rfl
  | [_, _], h => exact absurd rfl h
  | ⟨Sum.inl _, _⟩ :: ⟨Sum.inl _, _⟩ :: _ :: _, _ => rfl
  | ⟨Sum.inl _, _⟩ :: ⟨Sum.inr _, _⟩ :: _ :: _, _ => rfl
  | ⟨Sum.inr _, _⟩ :: ⟨Sum.inl _, _⟩ :: _ :: _, _ => rfl
  | ⟨Sum.inr _, _⟩ :: ⟨Sum.inr _, _⟩ :: _ :: _, _ => rfl

/-- The glued functional is linear in its entries and graded symmetric. -/
theorem glued_pair (x y : (W₁.prod W₂).Point) :
    d.glued [x, y] =
        koszulSign ℂ ((W₁.prod W₂).degree x.1) ((W₁.prod W₂).degree y.1) * d.glued [y, x] ∧
      ∀ (i : (W₁.prod W₂).Index) (v v' : (W₁.prod W₂).space i) (r : ℝ),
        d.glued [⟨i, v + v'⟩, y] = d.glued [⟨i, v⟩, y] + d.glued [⟨i, v'⟩, y] ∧
          d.glued [⟨i, r • v⟩, y] = r • d.glued [⟨i, v⟩, y] := by
  refine ⟨?_, ?_⟩
  · rcases x with ⟨i | i, v⟩ <;> rcases y with ⟨j | j, w⟩
    · exact d.quadratic₁.1.2.2 [] [] ⟨i, v⟩ ⟨j, w⟩
    · show d.cross ⟨i, v⟩ ⟨j, w⟩ = koszulSign ℂ (W₁.degree i) (W₂.degree j) *
        (koszulSign ℂ (W₂.degree j) (W₁.degree i) * d.cross ⟨i, v⟩ ⟨j, w⟩)
      rw [← mul_assoc, koszulSign_comm (W₂.degree j), koszulSign_mul_self, one_mul]
    · rfl
    · exact d.quadratic₂.1.2.2 [] [] ⟨i, v⟩ ⟨j, w⟩
  · rintro (i | i) v v' r <;> rcases y with ⟨j | j, w⟩
    · exact ⟨d.quadratic₁.1.1 [] [⟨j, w⟩] i v v', d.quadratic₁.1.2.1 [] [⟨j, w⟩] i r v⟩
    · exact d.cross_linear_left i v v' r ⟨j, w⟩
    · obtain ⟨h1, h2⟩ := d.cross_linear_right ⟨j, w⟩ i v v' r
      exact ⟨(congrArg _ h1).trans (mul_add _ _ _),
        (congrArg _ h2).trans (mul_smul_comm _ _ _)⟩
    · exact ⟨d.quadratic₂.1.1 [] [⟨j, w⟩] i v v', d.quadratic₂.1.2.1 [] [⟨j, w⟩] i r v⟩

/-- **The glued functional is quadratic.** -/
theorem isQuadratic_glued : IsQuadratic (W₁.prod W₂) ℂ d.glued := by
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩,
    fun b => funext fun l => ?_, fun l hl => d.glued_eq_zero_of_length hl⟩
  · by_cases hlen : pre.length + post.length = 1
    swap
    · simp [d.glued_eq_zero_of_length (l := pre ++ _ :: post) (by simp; omega)]
    rcases pre with _ | ⟨y, _ | ⟨y', pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
      simp at hlen <;> try omega
    · exact ((d.glued_pair z z).2 i v v' 0).1
    · show d.glued [y, _] = d.glued [y, _] + d.glued [y, _]
      rw [(d.glued_pair y ⟨i, v + v'⟩).1, ((d.glued_pair y y).2 i v v' 0).1,
        (d.glued_pair y ⟨i, v⟩).1, (d.glued_pair y ⟨i, v'⟩).1, mul_add]
  · by_cases hlen : pre.length + post.length = 1
    swap
    · simp [d.glued_eq_zero_of_length (l := pre ++ _ :: post) (by simp; omega)]
    rcases pre with _ | ⟨y, _ | ⟨y', pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
      simp at hlen <;> try omega
    · exact ((d.glued_pair z z).2 i v v r).2
    · show d.glued [y, _] = r • d.glued [y, _]
      rw [(d.glued_pair y ⟨i, r • v⟩).1, ((d.glued_pair y y).2 i v v r).2,
        (d.glued_pair y ⟨i, v⟩).1, mul_smul_comm]
  · by_cases hlen : pre.length + post.length = 0
    swap
    · simp [d.glued_eq_zero_of_length (l := pre ++ _ :: _ :: post) (by simp; omega)]
    rcases pre with _ | ⟨z, pre⟩ <;> rcases post with _ | ⟨z', post⟩ <;> simp at hlen
    exact (d.glued_pair x y).1
  · by_cases hlen : l.length = 2
    swap
    · simp [twist, d.glued_eq_zero_of_length hlen]
    match l, hlen with
    | [x, y], _ =>
      simp only [twist, listDegree_cons, koszulSign_add_right]
      simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil, koszulSign_zero_right,
        mul_one]
      rcases x with ⟨i | i, v⟩ <;> rcases y with ⟨j | j, w⟩
      · have h := congrFun (d.quadratic₁.2.1 b) [⟨i, v⟩, ⟨j, w⟩]
        simp only [twist, listDegree_cons, koszulSign_add_right] at h
        simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil, koszulSign_zero_right,
          mul_one] at h
        exact h
      · exact d.cross_parity ⟨i, v⟩ ⟨j, w⟩ b
      · have h := d.cross_parity ⟨j, w⟩ ⟨i, v⟩ b
        show koszulSign ℂ b (W₂.degree i) * koszulSign ℂ b (W₁.degree j) *
          (koszulSign ℂ (W₂.degree i) (W₁.degree j) * d.cross ⟨j, w⟩ ⟨i, v⟩) = _
        rw [mul_left_comm, mul_comm (koszulSign ℂ b (W₂.degree i)), h]
        rfl
      · have h := congrFun (d.quadratic₂.2.1 b) [⟨i, v⟩, ⟨j, w⟩]
        simp only [twist, listDegree_cons, koszulSign_add_right] at h
        simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil, koszulSign_zero_right,
          mul_one] at h
        exact h

/-- The glued functional does not join a field of the second kind to the first space through the
joining term. -/
theorem glued_left_second (x : W₁.Point) (q : D) (J : d.B q) :
    d.glued [rightEntry W₁ (d.secondPoint q J), leftEntry W₂ x] = 0 := by
  rw [glued_right_left, cross]
  simp only [secondPoint, d.isotropic₂, mul_zero, sum_const_zero]

end BVBFV.SeamData
