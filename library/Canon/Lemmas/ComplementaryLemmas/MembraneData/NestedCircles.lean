/-
A circle inside a square circle, as an example of a web.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A circle inside a square

* `ComplementaryLemmas.NestedCircles.corner`: the corners of a square.
* `ComplementaryLemmas.NestedCircles.inner`: a circle along a triangle inside the square, with a corner at
  the centre of the square.
* `ComplementaryLemmas.NestedCircles.nested`: this circle together with one along the sides of the square.
-/

namespace ComplementaryLemmas.NestedCircles

open GlFoam

/-- The corners of a square, anticlockwise. -/
def corner : Fin 4 → ℝ × ℝ := ![(0, 0), (4, 0), (4, 4), (0, 4)]

/-- The corners of a triangle inside the square, the first one at its centre, and those of the
square, all anticlockwise. -/
def point : Fin 7 → ℝ × ℝ := ![(2, 2), (3, 2), (2, 3), (0, 0), (4, 0), (4, 4), (0, 4)]

/-- The corner after a corner of one of the two polygons. -/
def next : Fin 7 → Fin 7 :=
  ![1, 2, 0, 4, 5, 6, 3]

theorem point_injective : Function.Injective point := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [point, Prod.ext_iff]

/-- Two of the seven sides have nothing but a common corner in common. -/
theorem meet (i j : Fin 7) (h : i ≠ j) :
    segment ℝ (point i) (point (next i)) ∩ segment ℝ (point j) (point (next j)) ⊆
      ({point i, point (next i)} : Set (ℝ × ℝ)) ∩ {point j, point (next j)} := by
  rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl h
      | (simp [point, next, Prod.ext_iff] at hx hy ⊢
         constructor <;>
           first
             | (left; constructor <;> linarith)
             | (right; constructor <;> linarith))

/-- The web of some of the seven sides, each of thickness one. -/
def web {n : ℕ} (f : Fin n → Fin 7) (hf : Function.Injective f)
    (hd : ∀ v, (∃ e, f e = v ∨ next (f e) = v) →
      (Finset.univ.filter fun e => f e = v ∨ next (f e) = v).card ∈ ({2, 3} : Finset ℕ))
    (hflow : ∀ v, (Finset.univ.filter fun e => next (f e) = v).card =
      (Finset.univ.filter fun e => f e = v).card) : PlaneWeb where
  numEdges := n
  tail e := point (f e)
  head e := point (next (f e))
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  tail_ne_head e h := (by decide : ∀ i, i ≠ next i) _ (point_injective h)
  meet e e' h := meet _ _ (hf.ne h)
  degree p hp := by
    obtain ⟨v, rfl, hv⟩ : ∃ v, point v = p ∧ ∃ e, f e = v ∨ next (f e) = v := by
      rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
      exacts [⟨_, rfl, e, Or.inl rfl⟩, ⟨_, rfl, e, Or.inr rfl⟩]
    simpa only [point_injective.eq_iff] using hd v hv
  flow p := by
    by_cases hp : ∃ v, point v = p
    · obtain ⟨v, rfl⟩ := hp
      simpa only [point_injective.eq_iff, Finset.sum_const, smul_eq_mul, mul_one] using hflow v
    · rw [Finset.filter_eq_empty_iff.2 fun e _ h => hp ⟨_, h⟩,
        Finset.filter_eq_empty_iff.2 fun e _ h => hp ⟨_, h⟩]

/-- The circle along the triangle. -/
def inner : PlaneWeb :=
  web ![0, 1, 2] (by decide) (by decide) (by decide)

/-- The two circles along the triangle and along the square. -/
def nested : PlaneWeb :=
  web id Function.injective_id (by decide) (by decide)

end ComplementaryLemmas.NestedCircles
