/-
The edges of a cube are given by a direction and one of their ends.
-/
import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# An edge of the cube by its direction and one end

The edge through the vertex `α` in the direction `j` is the only edge in that direction with tail
`α`, when `α j = false`, and the only one with head `α`, when `α j = true`.

## Main results

* `Khovanov.CubeEdge.eq_ofTail_iff_tail`
* `Khovanov.CubeEdge.eq_ofTail_iff_head`
-/

namespace Khovanov

namespace CubeEdge

universe u

variable {X : Type u}

private theorem eq_of_label {ξ η : CubeEdge X} (h : ξ.label = η.label) : ξ = η := by
  have hs : ξ.star = η.star := (η.label_eq_none_iff _).1 (h ▸ (ξ.label_eq_none_iff _).2 rfl)
  cases ξ
  cases η
  simp_all

variable [DecidableEq X] {α : X → Bool} {j : X} {ξ : CubeEdge X}

/-- The edge through a vertex `α` with `α j = false` in the direction `j` is the one with star `j`
and tail `α`. -/
theorem eq_ofTail_iff_tail (hj : α j = false) :
    ξ = ofTail α j ↔ ξ.tail = α ∧ ξ.star = j := by
  constructor
  · rintro rfl
    refine ⟨funext fun x => ?_, rfl⟩
    obtain rfl | h := eq_or_ne x j <;> simp [tail, ofTail, *]
  · rintro ⟨rfl, rfl⟩
    refine eq_of_label (funext fun x => ?_)
    obtain rfl | hx := eq_or_ne x ξ.star
    · simp [ofTail, (ξ.label_eq_none_iff _).2]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt (ξ.label_eq_none_iff x).1 hx)
      simp [ofTail, tail, hx, hb]

/-- The edge through a vertex `α` with `α j = true` in the direction `j` is the one with star `j`
and head `α`. -/
theorem eq_ofTail_iff_head (hj : α j = true) :
    ξ = ofTail α j ↔ ξ.head = α ∧ ξ.star = j := by
  constructor
  · rintro rfl
    refine ⟨funext fun x => ?_, rfl⟩
    obtain rfl | h := eq_or_ne x j <;> simp [head, ofTail, *]
  · rintro ⟨rfl, rfl⟩
    refine eq_of_label (funext fun x => ?_)
    obtain rfl | hx := eq_or_ne x ξ.star
    · simp [ofTail, (ξ.label_eq_none_iff _).2]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt (ξ.label_eq_none_iff x).1 hx)
      simp [ofTail, head, hx, hb]

end CubeEdge

end Khovanov
