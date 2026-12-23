import Canon.Export.Surface.Signing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Tests of signings and dominated signings

* With every sign positive every colouring by corner arcs has a signing, and every signing is a
  dominated one.
* Colourings of odd sum, or against a triangle inequality, have none.
* Places on the boundary may be negative in a signing and are excluded by positivity on the
  boundary, which asks nothing of interior edges.
* A chain of simple positive permutations keeps the number of negative places, does not lower
  the sum of their numbers, never makes the first place negative and never frees the last.
* On a square a negative sign on the diagonal is allowed for the arcs at one end of it and bad for
  those at the other.
* Two places of an interior edge are numbered in opposite orders from its two sides.
* On three triangles a dominated signing which is no signing, and negative choices which are not
  even dominated, one of them with a choice of as many places with larger sum and no bad corner.
-/

namespace Export.SigningSanity

open Finset

variable {F E : Type*}

/-- All signs positive form a signing. -/
theorem isColourSigning_false {side : F → Fin 3 → E} {c : E → ℕ}
    (h : IsCornerColouring side c) : IsColourSigning side c fun _ _ _ => False :=
  ⟨h, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ h' => h'⟩

/-- All signs positive are positive on the boundary. -/
theorem isPositiveOnBoundary_false {side : F → Fin 3 → E} {c : E → ℕ} :
    IsPositiveOnBoundary side c fun _ _ _ => False :=
  fun _ _ _ _ _ => id

/-- Every signing is dominated. -/
theorem isDominatedColourSigning_of_isColourSigning {side : F → Fin 3 → E} {c : E → ℕ}
    {N : F → Fin 3 → ℕ → Prop} (h : IsColourSigning side c N) :
    IsDominatedColourSigning side c N :=
  ⟨h.1, h.2.1, N, h.2.2, fun _ _ => Relation.ReflTransGen.refl⟩

/-- One triangle, with three boundary edges. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The pushed side has one corner arc, at the vertex `0`. -/
theorem cornerArcNumber_triangle :
    cornerArcNumber triangle ![1, 0, 1] () = ![0, 0, 1] := by
  funext k
  fin_cases k <;> rfl

theorem isCornerColouring_triangle : IsCornerColouring triangle ![1, 0, 1] := by
  unfold IsCornerColouring triangle
  decide

/-- An odd sum has no signing, though no corner is bad. -/
theorem not_isColourSigning_odd :
    ¬ IsColourSigning triangle ![1, 0, 0] fun _ _ _ => False :=
  fun h => absurd (h.1 () 0).1 (by decide)

/-- Nor has a colouring against a triangle inequality. -/
theorem not_isColourSigning_inequality :
    ¬ IsColourSigning triangle ![3, 1, 0] fun _ _ _ => False :=
  fun h => absurd (h.1 () 1).2 (by decide)

/-- A signing may be negative on the boundary. -/
theorem isColourSigning_boundary :
    IsColourSigning triangle ![1, 0, 1] fun _ _ _ => True :=
  ⟨isCornerColouring_triangle, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ h => h⟩

/-- Then it is not positive on the boundary. -/
theorem not_isPositiveOnBoundary_triangle :
    ¬ IsPositiveOnBoundary triangle ![1, 0, 1] fun _ _ _ => True :=
  fun h => h () 0 (by unfold triangle; decide) 0 (by decide) trivial

/-- A boundary edge without places asks nothing: numbers beyond the places play no part. -/
theorem isPositiveOnBoundary_noPlaces :
    IsPositiveOnBoundary triangle ![0, 0, 0] fun _ _ _ => True := fun _ k _ p hp => by
  fin_cases k <;> simp [triangle] at hp

/-- Two triangles with the common edge `0`. -/
def square : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 3, 4]]

/-- The places of the diagonal negative, the others positive. -/
def diagonal : Fin 2 → Fin 3 → ℕ → Prop := fun _ k _ => k = 0

/-- Arcs at the heads of the diagonal may be negative on it. -/
theorem isColourSigning_square : IsColourSigning square ![1, 1, 0, 1, 0] diagonal := by
  unfold IsColourSigning IsCornerColouring IsEdgeCompatible HasNoBadCorner square diagonal
    cornerArcNumber
  decide

/-- Positivity on the boundary asks nothing of the diagonal, an interior edge. -/
theorem isPositiveOnBoundary_square :
    IsPositiveOnBoundary square ![1, 1, 0, 1, 0] diagonal := by
  unfold IsPositiveOnBoundary square diagonal
  decide

/-- An edge glued to another side of the same triangle is interior. -/
theorem isPositiveOnBoundary_selfFolded :
    IsPositiveOnBoundary (fun (_ : Unit) => (![0, 0, 1] : Fin 3 → Fin 2)) ![1, 0]
      fun _ k _ => k ≠ 2 := by
  unfold IsPositiveOnBoundary
  decide

/-- An arc at its tail may not: it would be negative on the side after the corner and positive
on the side before it. -/
theorem not_isColourSigning_badCorner :
    ¬ IsColourSigning square ![1, 1, 0, 0, 1] diagonal :=
  fun h => absurd (h.2.2 1 2 0 (by decide) rfl) (by unfold diagonal; decide)

/-- One negative place seen from both sides of the diagonal, which number it `0` and `1`. -/
def oneOfTwo : Fin 2 → Fin 3 → ℕ → Prop := fun f k p => k = 0 ∧ p = (f : ℕ)

/-- The same number on both sides. -/
def samePlace : Fin 2 → Fin 3 → ℕ → Prop := fun _ k p => k = 0 ∧ p = 0

theorem isColourSigning_oneOfTwo : IsColourSigning square ![2, 2, 0, 2, 0] oneOfTwo := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsCornerColouring square
    decide
  · intro f k g l
    fin_cases f <;> fin_cases k <;> fin_cases g <;> fin_cases l <;>
      simp [square, oneOfTwo] <;> omega
  · intro f k
    fin_cases f <;> fin_cases k <;> simp [square, oneOfTwo, cornerArcNumber]

theorem not_isColourSigning_samePlace :
    ¬ IsColourSigning square ![2, 2, 0, 2, 0] samePlace := fun h =>
  absurd (h.2.1 0 0 1 0 rfl (by decide) 0 (by decide)) (by unfold samePlace square; decide)

/-- A triangle with two interior sides, the edges `0` and `2`. -/
def threeFaces : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 2], ![0, 3, 4], ![2, 5, 6]]

/-- Two arcs in the middle triangle, between its interior sides, and their continuations. -/
def colour : Fin 7 → ℕ := ![2, 0, 2, 2, 0, 2, 0]

/-- The first place negative on both interior sides of the middle triangle. -/
def lowPlaces : Fin 3 → Fin 3 → ℕ → Prop := fun f k p =>
  (f = 0 ∧ k ≠ 1 ∧ p = 0) ∨ (f ≠ 0 ∧ k = 0 ∧ p = 1)

/-- The last place negative there. -/
def highPlaces : Fin 3 → Fin 3 → ℕ → Prop := fun f k p =>
  (f = 0 ∧ k ≠ 1 ∧ p = 1) ∨ (f ≠ 0 ∧ k = 0 ∧ p = 0)

/-! ### Chains of simple positive permutations -/

/-- A chain keeps the number of negative places, and the sum of their numbers does not fall; it
is unchanged only by the empty chain. -/
theorem card_eq_and_sum_le {n : ℕ} {A B : Finset ℕ}
    (h : Relation.ReflTransGen (IsSimplePositiveMove n) A B) :
    B.card = A.card ∧ ∑ p ∈ A, p ≤ ∑ p ∈ B, p ∧
      (∑ p ∈ A, p = ∑ p ∈ B, p → A = B) := by
  induction h with
  | refl => exact ⟨rfl, le_rfl, fun _ => rfl⟩
  | @tail B' C _ hbc ih =>
    obtain ⟨hc, hs, -⟩ := ih
    obtain ⟨p, -, hp, hp1, rfl⟩ := hbc
    have hq : p + 1 ∉ B'.erase p := fun h => hp1 (Finset.mem_of_mem_erase h)
    have he := Finset.card_erase_add_one hp
    have he' := Finset.add_sum_erase B' (fun q => q) hp
    simp only [Finset.card_insert_of_notMem hq, Finset.sum_insert hq] at *
    exact ⟨by omega, by omega, fun h => absurd h (by omega)⟩

/-- The first place can never become negative. -/
theorem zero_notMem_of_chain {n : ℕ} {A B : Finset ℕ}
    (h : Relation.ReflTransGen (IsSimplePositiveMove n) A B) (h0 : 0 ∉ A) : 0 ∉ B := by
  induction h with
  | refl => exact h0
  | tail _ hbc ih =>
    obtain ⟨p, -, -, -, rfl⟩ := hbc
    simp [ih]

/-- The last place stays negative. -/
theorem last_mem_of_chain {n : ℕ} {A B : Finset ℕ}
    (h : Relation.ReflTransGen (IsSimplePositiveMove n) A B) {q : ℕ} (hq : q + 1 = n)
    (hA : q ∈ A) : q ∈ B := by
  induction h with
  | refl => exact hA
  | tail _ hbc ih =>
    obtain ⟨p, hp, -, -, rfl⟩ := hbc
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, ih⟩)

/-- A negative sign before a positive one moves one place on. -/
theorem isSimplePositiveMove_two : IsSimplePositiveMove 2 {0} {1} :=
  ⟨0, by decide, by decide, by decide, by decide⟩

open Classical in
/-- On the middle triangle of three, with `n` places on each interior side, a negative last place
of the side after the corner and a positive first place of the side before it are not dominated. -/
theorem not_isDominated_of_ends {N : Fin 3 → Fin 3 → ℕ → Prop} (m : ℕ)
    (hlast : N 0 0 m) (hfirst : ¬ N 0 2 0) :
    ¬ IsDominatedColourSigning threeFaces ![m + 1, 0, m + 1, m + 1, 0, m + 1, 0] N := by
  rintro ⟨-, -, N', hN', hd⟩
  have h0 : m ∈ negativePlaces threeFaces ![m + 1, 0, m + 1, m + 1, 0, m + 1, 0] N' 0 0 :=
    last_mem_of_chain (hd 0 0) (by simp [threeFaces]) (by simp [negativePlaces, threeFaces, hlast])
  have h2 : 0 ∉ negativePlaces threeFaces ![m + 1, 0, m + 1, m + 1, 0, m + 1, 0] N' 0 2 :=
    zero_notMem_of_chain (hd 0 2) (by simp [negativePlaces, threeFaces, hfirst])
  simp [negativePlaces, threeFaces] at h0 h2
  have hbad := hN' 0 2 0 (by simp [threeFaces, cornerArcNumber]; omega)
  simp [threeFaces] at hbad
  exact h2 (hbad h0)

set_option synthInstance.maxSize 1000 in
/-- A dominated signing that is no signing. -/
theorem isDominated_lowPlaces :
    IsDominatedColourSigning threeFaces colour lowPlaces ∧
      ¬ IsColourSigning threeFaces colour lowPlaces := by
  refine ⟨⟨?_, ?_, fun f k p => (f = 0 ∧ k = 0 ∧ p = 0) ∨ (f = 0 ∧ k = 2 ∧ p = 1) ∨
    (f ≠ 0 ∧ k = 0 ∧ p = 1), ?_, fun f k => ?_⟩, fun h => ?_⟩
  · unfold IsCornerColouring threeFaces colour
    decide
  · intro f k g l
    unfold lowPlaces
    fin_cases f <;> fin_cases k <;> fin_cases g <;> fin_cases l <;> decide
  · intro f k
    beta_reduce
    fin_cases f <;> fin_cases k <;> decide
  · by_cases hfk : f = 0 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := hfk
      refine Relation.ReflTransGen.single ⟨0, by decide, ?_, ?_, ?_⟩
      · simp only [negativePlaces, Finset.mem_filter, Finset.mem_range, lowPlaces]
        decide
      · simp only [negativePlaces, Finset.mem_filter, Finset.mem_range, lowPlaces]
        decide
      · ext p
        simp only [negativePlaces, threeFaces, colour, lowPlaces, Finset.mem_filter,
          Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
        simp
        omega
    · suffices h : negativePlaces threeFaces colour lowPlaces f k = negativePlaces threeFaces colour
          (fun f k p => (f = 0 ∧ k = 0 ∧ p = 0) ∨ (f = 0 ∧ k = 2 ∧ p = 1) ∨
            (f ≠ 0 ∧ k = 0 ∧ p = 1)) f k by rw [h]
      ext p
      simp only [negativePlaces, Finset.mem_filter, Finset.mem_range, lowPlaces]
      refine and_congr_right fun _ => ?_
      rcases Decidable.not_and_iff_or_not.1 hfk with h | h
      · simp [h]
      · rcases (by decide : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1) k h with rfl | rfl <;> simp
  · have := h.2.2 0 2 1 (by decide)
    simp [lowPlaces, threeFaces, colour] at this

/-- Negative signs on the last places cannot be moved up, and this choice is not dominated. -/
theorem not_isDominated_highPlaces :
    ¬ IsDominatedColourSigning threeFaces colour highPlaces :=
  not_isDominated_of_ends 1 (by simp [highPlaces]) (by simp [highPlaces])

/-- Four arcs in the middle triangle in place of two. -/
def colourFour : Fin 7 → ℕ := ![4, 0, 4, 4, 0, 4, 0]

/-- The outer places negative on one interior side, the inner ones on the other. -/
def outerInner : Fin 3 → Fin 3 → ℕ → Prop := fun f k p =>
  ((f = 0 ∨ f = 1) ∧ k = 0 ∧ (p = 0 ∨ p = 3)) ∨
    (((f = 0 ∧ k = 2) ∨ (f = 2 ∧ k = 0)) ∧ (p = 1 ∨ p = 2))

/-- Other places of the same sum are no domination. -/
theorem not_isDominated_outerInner :
    ¬ IsDominatedColourSigning threeFaces colourFour outerInner :=
  not_isDominated_of_ends 3 (by simp [outerInner]) (by simp [outerInner])

/-- Five arcs there. -/
def colourFive : Fin 7 → ℕ := ![5, 0, 5, 5, 0, 5, 0]

/-- The outer places negative on the side after the corner, two inner ones of smaller sum on the
side before it. -/
def outerLow : Fin 3 → Fin 3 → ℕ → Prop := fun f k p =>
  ((f = 0 ∨ f = 1) ∧ k = 0 ∧ (p = 0 ∨ p = 4)) ∨
    (f = 0 ∧ k = 2 ∧ (p = 1 ∨ p = 2)) ∨ (f = 2 ∧ k = 0 ∧ (p = 2 ∨ p = 3))

/-- A larger sum of the numbers of as many places is no domination: the negative signs of
`outerLow` on the side before the corner would have to go to `0` and `4`. -/
theorem not_isDominated_outerLow :
    ¬ IsDominatedColourSigning threeFaces colourFive outerLow :=
  not_isDominated_of_ends 4 (by simp [outerLow]) (by simp [outerLow])

set_option synthInstance.maxSize 1000 in
/-- Yet `outerLow` is compatible across the edges and positive on the boundary. -/
theorem outerLow_isEdgeCompatible :
    IsEdgeCompatible threeFaces colourFive outerLow ∧
      IsPositiveOnBoundary threeFaces colourFive outerLow := by
  unfold outerLow
  refine ⟨fun f k g l => ?_, fun f k => ?_⟩
  · fin_cases f <;> fin_cases k <;> fin_cases g <;> fin_cases l <;> decide
  · fin_cases f <;> fin_cases k <;> decide

end Export.SigningSanity
