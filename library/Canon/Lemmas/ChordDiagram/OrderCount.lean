/-
A linear functional on the space of chord diagrams that counts the diagrams of a given order.
-/
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.ChordDiagram.Order

/-!
# Counting the diagrams of a given order

The four diagrams of a four-term relation have the same number of chords. So the function that is
`1` on the chord diagrams with `n` chords and `0` on the others induces a linear functional on the
space of chord diagrams modulo the four-term relations (`ChordDiagram.Space.orderCount`). It shows
that the class of a chord diagram is not zero (`ChordDiagram.Space.of_ne_zero`), and more
generally that a combination of classes of diagrams with `n` chords whose coefficients do not add
up to zero is not zero.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The four diagrams of a four-term relation have the same number of chords: the function that
is `1` on the diagrams with `n` chords and `0` elsewhere vanishes on the four-term relations. -/
theorem fourTerm_le_ker_orderCount (k n : ℕ) :
    fourTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R fun D : OnCircles k => if D.order = n then (1 : R) else 0) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, -, rfl⟩
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  have horder : ∀ (c : Fin k) (i : ℕ) (_ : i ≤ (w c).length) (h : IsCode (insertAt w c i b)),
      (OnCircles.mk _ h).order = ((flat w).length + 1) / 2 := fun c i hi h => by
    rw [OnCircles.order_mk, ← length_flat, length_flat_insertAt w c hi]
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  rw [horder c₁ i₁ hi₁.le k₁, horder c₁ (i₁ + 1) hi₁ k₂, horder c₂ i₂ hi₂.le k₃,
    horder c₂ (i₂ + 1) hi₂ k₄]
  abel

/-- The linear functional on the space of chord diagrams on `k` circles that counts the diagrams
with `n` chords: its value at the class of a diagram is `1` when the diagram has `n` chords and
`0` otherwise. -/
def Space.orderCount (k n : ℕ) : Space R k →ₗ[R] R :=
  (fourTerm R k).liftQ
    (Finsupp.linearCombination R fun D : OnCircles k => if D.order = n then (1 : R) else 0)
    (fourTerm_le_ker_orderCount R k n)

/-- The value of the counting functional at the class of a diagram. -/
theorem Space.orderCount_of (n : ℕ) (D : OnCircles k) :
    Space.orderCount R k n (Space.of R D) = if D.order = n then 1 else 0 := by
  have h : Space.orderCount R k n (Space.of R D)
      = Finsupp.linearCombination R (fun D : OnCircles k => if D.order = n then (1 : R) else 0)
        (single D 1) := rfl
  rw [h, Finsupp.linearCombination_single, one_smul]

/-- The value of the counting functional at the class of a Gauss code with `2 n` letters. -/
theorem Space.orderCount_ofWords {w : Fin k → List ℕ} (hw : IsCode w) {n : ℕ}
    (hn : (flat w).length = 2 * n) : Space.orderCount R k n (Space.ofWords R w) = 1 := by
  rw [Space.ofWords_of_isCode R hw, Space.orderCount_of, OnCircles.order_mk, ← length_flat, hn,
    Nat.mul_div_cancel_left n (by decide : 0 < 2), if_pos rfl]

/-- Over a nontrivial ring the class of a chord diagram is not zero. -/
theorem Space.of_ne_zero [Nontrivial R] (D : OnCircles k) : Space.of R D ≠ 0 := by
  intro h
  have h1 := Space.orderCount_of R D.order D
  rw [h, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

end ChordDiagram

end
