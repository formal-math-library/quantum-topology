import Canon.Lemmas.Diagram.FlatColouring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Graded dimensions of flat diagrams without ends

A family of graded dimensions on flat words without ends that is `1` in degree zero on the empty
word, is kept by exchanges of heights and zigzags, and takes a bubble to two copies shifted by `p`
and `q`, gives on each word the number of ways to choose `p` or `q` on each circle with a given
total.  With `p, q = ±(1, 1)` these are the bigraded dimensions of the flat kernels of Cautis and
Kamnitzer, which lie on the diagonal as the enhanced states of a vertex of the cube do.

## Main results

* `Diagram.FlatWord.dimension_eq_card`
* `Diagram.FlatWord.shiftCount_eq_zero_of_notMem`
-/

namespace Diagram.FlatWord

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of choices of `p` or `q` on each of `m` circles with total `g`. -/
def shiftCount (p q : G) (m : ℕ) (g : G) : ℕ :=
  Fintype.card {s : Fin m → Bool // ∑ c, (if s c = true then p else q) = g}

/-- One more circle. -/
theorem shiftCount_succ (p q : G) (m : ℕ) (g : G) :
    shiftCount p q (m + 1) g = shiftCount p q m (g - p) + shiftCount p q m (g - q) := by
  unfold shiftCount
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Fin.sum_univ_succ, eq_sub_iff_add_eq, add_comm]

/-- No circles. -/
theorem shiftCount_zero (p q g : G) : shiftCount p q 0 g = if g = 0 then 1 else 0 := by
  unfold shiftCount
  simp only [Fintype.card_subtype, Finset.card_filter, Finset.univ_eq_empty, Finset.sum_empty]
  simp [eq_comm]

/-- **The graded dimensions of a flat word without ends count the choices on its circles.** -/
theorem dimension_eq_card (V : List (Bool × ℕ) → G → ℕ) (p q : G)
    (nil : ∀ g, V [] g = if g = 0 then 1 else 0)
    (exchange : ∀ (A C : List (Bool × ℕ)) (i j : ℕ),
      IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0 →
        (j ≤ i → V (A ++ ([(false, j), (true, i + 2)] ++ C)) =
          V (A ++ ([(true, i), (false, j)] ++ C))) ∧
        (i ≤ j → V (A ++ ([(false, j + 2), (true, i)] ++ C)) =
          V (A ++ ([(true, i), (false, j)] ++ C))))
    (zigzag : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      (IsPath 0 (A ++ ([(false, j), (true, j + 1)] ++ C)) 0 →
        V (A ++ ([(false, j), (true, j + 1)] ++ C)) = V (A ++ C)) ∧
      (IsPath 0 (A ++ ([(false, j + 1), (true, j)] ++ C)) 0 →
        V (A ++ ([(false, j + 1), (true, j)] ++ C)) = V (A ++ C)))
    (circle : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0 → ∀ g,
        V (A ++ ([(false, j), (true, j)] ++ C)) g = V (A ++ C) (g - p) + V (A ++ C) (g - q))
    {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) (g : G) :
    V w g = shiftCount p q (numCircles w) g := by
  revert g
  refine induction_on_closed (P := fun w => ∀ g, V w g = shiftCount p q (numCircles w) g)
    (fun g => ?_) (fun A C i j h hV => ⟨fun hji _ => ?_, fun hij _ => ?_⟩)
    (fun A C j h hV => ⟨fun h' => ?_, fun h' => ?_⟩) (fun A C j h hV h' g => ?_) hw
  · rw [numCircles_nil, shiftCount_zero, nil]
  · rw [(exchange A C i j h).1 hji, (numCircles_exchange A C i j h).1 hji]
    exact hV
  · rw [(exchange A C i j h).2 hij, (numCircles_exchange A C i j h).2 hij]
    exact hV
  · rw [(zigzag A C j h).1 h', (numCircles_zigzag A C j).1 h']
    exact hV
  · rw [(zigzag A C j h).2 h', (numCircles_zigzag A C j).2 h']
    exact hV
  · rw [circle A C j h h' g, numCircles_circle A C j h', shiftCount_succ, hV, hV]

/-- If `p` and `q` lie in a subgroup, so does the whole support. -/
theorem shiftCount_eq_zero_of_notMem {p q g : G} {m : ℕ} (S : AddSubgroup G) (hp : p ∈ S)
    (hq : q ∈ S) (hg : g ∉ S) : shiftCount p q m g = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun s => hg (s.2 ▸ S.sum_mem fun c _ => by
    split_ifs
    exacts [hp, hq])⟩

end Diagram.FlatWord
