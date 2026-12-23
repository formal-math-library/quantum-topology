/-
Lemmas on the link diagram of a polygonal link.
-/
import Canon.Diagram.Polygonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemmas on diagrams of polygonal links

Tools for checking `Diagram.PD.IsDiagramOfPolygons` on explicit vertex lists.
-/

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- The point at position `s` of an edge is the affine combination of its two ends. -/
theorem polygonPoint_eq (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin k) (i : Fin (m j + 1)) (s : ℝ) :
    polygonPoint v (⟨j, i⟩, s) = (1 - s) • v j i + s • v j (i + 1) := by
  simp [polygonPoint, Knot.polygonPath, AffineMap.lineMap_apply_module]

/-- The coordinates of the point at position `s` of an edge. -/
theorem polygonPoint_apply (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin k) (i : Fin (m j + 1)) (s : ℝ) (c : Fin 3) :
    polygonPoint v (⟨j, i⟩, s) c = (1 - s) * v j i c + s * v j (i + 1) c := by
  rw [polygonPoint_eq]
  simp

/-- A criterion for `Diagram.IsNextOnCircle`: the candidate `y`, shifted by `z` periods, lies
after `x` in the direction `τ`, and every member `s` of `S` has a copy `s + n * T` that is not
after `x`, while the following copy of `s` is not before the shifted candidate. -/
theorem isNextOnCircle_of_gaps {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (z : ℤ) (h1 : 0 < (τ : ℝ) * (y + z * T - x))
    (hS : ∀ s ∈ S, ∃ n : ℤ, (τ : ℝ) * (s + n * T - x) ≤ 0 ∧
      (τ : ℝ) * (y + z * T - x) ≤ (τ : ℝ) * (s + n * T - x) + T) :
    IsNextOnCircle S T τ x y := by
  refine ⟨z, h1, ?_⟩
  rintro s hs w ⟨h2, h3⟩
  obtain ⟨n, hn1, hn2⟩ := hS s hs
  have key : (τ : ℝ) * (s + w * T - x) = (τ : ℝ) * (s + n * T - x) + (τ * (w - n) : ℤ) * T := by
    push_cast
    ring
  have hτ2 : (τ : ℝ) * τ = 1 := by
    rcases hτ with rfl | rfl <;> norm_num
  have h3' : (τ : ℝ) * (s + w * T - x) < (τ : ℝ) * (y + z * T - x) := by
    have : (τ : ℝ) * (y + z * T - (s + w * T)) =
        (τ : ℝ) * (y + z * T - x) - (τ : ℝ) * (s + w * T - x) := by ring
    linarith
  rw [key] at h2 h3'
  have hT : 0 < T := by
    by_contra hT
    rw [not_lt] at hT
    rcases le_or_gt (τ * (w - n)) 0 with hle | hgt
    · have hc : ((τ * (w - n) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith
    · have hc : (1 : ℝ) ≤ ((τ * (w - n) : ℤ) : ℝ) := by exact_mod_cast hgt
      nlinarith
  rcases le_or_gt (τ * (w - n)) 0 with hle | hgt
  · have hc : ((τ * (w - n) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  · have hc : (1 : ℝ) ≤ ((τ * (w - n) : ℤ) : ℝ) := by exact_mod_cast hgt
    nlinarith

/-- The criterion `Diagram.isNextOnCircle_of_gaps` for a set of places with at most two members
`s₁`, `s₂`: the shifts `n₁`, `n₂` of the two members are given. -/
theorem isNextOnCircle_of_two {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y s₁ s₂ : ℝ}
    (hS : ∀ s ∈ S, s = s₁ ∨ s = s₂) (hτ : τ = 1 ∨ τ = -1) (z n₁ n₂ : ℤ)
    (h1 : 0 < (τ : ℝ) * (y + z * T - x))
    (ha : (τ : ℝ) * (s₁ + n₁ * T - x) ≤ 0 ∧
      (τ : ℝ) * (y + z * T - x) ≤ (τ : ℝ) * (s₁ + n₁ * T - x) + T)
    (hb : (τ : ℝ) * (s₂ + n₂ * T - x) ≤ 0 ∧
      (τ : ℝ) * (y + z * T - x) ≤ (τ : ℝ) * (s₂ + n₂ * T - x) + T) :
    IsNextOnCircle S T τ x y := by
  refine isNextOnCircle_of_gaps hτ z h1 fun s hs => ?_
  rcases hS s hs with rfl | rfl
  · exact ⟨n₁, ha⟩
  · exact ⟨n₂, hb⟩

/-- Upwards, the next place after `x` is `y` when `x < y` and every place lies, up to one period,
outside the open interval from `x` to `y`. -/
theorem isNextOnCircle_up {S : Set ℝ} {T x y : ℝ} (hxy : x < y)
    (hS : ∀ s ∈ S, (s ≤ x ∧ y ≤ s + T) ∨ (y ≤ s ∧ s ≤ x + T)) : IsNextOnCircle S T 1 x y := by
  refine isNextOnCircle_of_gaps (Or.inl rfl) 0 (by push_cast; linarith) fun s hs => ?_
  rcases hS s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨-1, by push_cast; linarith, by push_cast; linarith⟩

/-- Upwards, the next place after the last place `x` is the first place `y`, met one period
later. -/
theorem isNextOnCircle_up_wrap {S : Set ℝ} {T x y : ℝ} (hxy : x < y + T)
    (hS : ∀ s ∈ S, y ≤ s ∧ s ≤ x) : IsNextOnCircle S T 1 x y := by
  refine isNextOnCircle_of_gaps (Or.inl rfl) 1 (by push_cast; linarith) fun s hs => ?_
  obtain ⟨h1, h2⟩ := hS s hs
  exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩

/-- Downwards, the next place after `x` is `y` when `y < x` and every place lies, up to one
period, outside the open interval from `y` to `x`. -/
theorem isNextOnCircle_down {S : Set ℝ} {T x y : ℝ} (hxy : y < x)
    (hS : ∀ s ∈ S, (x ≤ s ∧ s ≤ y + T) ∨ (s ≤ y ∧ x ≤ s + T)) : IsNextOnCircle S T (-1) x y := by
  refine isNextOnCircle_of_gaps (Or.inr rfl) 0 (by push_cast; linarith) fun s hs => ?_
  rcases hS s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩

/-- Downwards, the next place after the first place `x` is the last place `y`, met one period
earlier. -/
theorem isNextOnCircle_down_wrap {S : Set ℝ} {T x y : ℝ} (hxy : y < x + T)
    (hS : ∀ s ∈ S, x ≤ s ∧ s ≤ y) : IsNextOnCircle S T (-1) x y := by
  refine isNextOnCircle_of_gaps (Or.inr rfl) (-1) (by push_cast; linarith) fun s hs => ?_
  obtain ⟨h1, h2⟩ := hS s hs
  exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩

/-- Exchanging two edges changes the sign of their turn. -/
theorem polygonTurn_swap (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (e f : Σ j : Fin k, Fin (m j + 1)) : polygonTurn v f e = -polygonTurn v e f := by
  unfold polygonTurn
  ring

/-- Every place of a passage on a polygon is the place of some `a c` or of some `b c`. -/
theorem exists_of_mem_places {n : ℕ} {a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ} {j : Fin k}
    {s : ℝ} (hs : s ∈ polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = j}) :
    ∃ c, s = polygonPlace (a c) ∨ s = polygonPlace (b c) := by
  obtain ⟨p, ⟨⟨c, rfl | rfl⟩, -⟩, rfl⟩ := hs
  · exact ⟨c, Or.inl rfl⟩
  · exact ⟨c, Or.inr rfl⟩

/-- A statement about all darts holds if it holds for the four darts at each crossing. -/
theorem forall_dart_iff {n : ℕ} {P : Fin n × ZMod 4 → Prop} :
    (∀ d, P d) ↔ ∀ c, P (c, 0) ∧ P (c, 1) ∧ P (c, 2) ∧ P (c, 3) := by
  constructor
  · intro h c
    exact ⟨h _, h _, h _, h _⟩
  · rintro h ⟨c, i⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      revert i
      decide
    rcases hi with rfl | rfl | rfl | rfl
    · exact (h c).1
    · exact (h c).2.1
    · exact (h c).2.2.1
    · exact (h c).2.2.2

section Darts

variable {n : ℕ} (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
  (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin n → ℤˣ) (c : Fin n)

private theorem one_ne : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide

private theorem three_ne : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide

private theorem one_ne_zero' : (1 : ZMod 4) ≠ 0 := by decide

private theorem two_ne_zero' : (2 : ZMod 4) ≠ 0 := by decide

private theorem two_ne_one' : (2 : ZMod 4) ≠ 1 := by decide

private theorem three_ne_zero' : (3 : ZMod 4) ≠ 0 := by decide

private theorem three_ne_one' : (3 : ZMod 4) ≠ 1 := by decide

private theorem three_ne_two' : (3 : ZMod 4) ≠ 2 := by decide

/-- The dart `0` lies on the passage `a`. -/
theorem dartPassage_zero : dartPassage a b (c, 0) = a c :=
  if_pos (Or.inl rfl)

/-- The dart `1` lies on the passage `b`. -/
theorem dartPassage_one : dartPassage a b (c, 1) = b c :=
  if_neg one_ne

/-- The dart `2` lies on the passage `a`. -/
theorem dartPassage_two : dartPassage a b (c, 2) = a c :=
  if_pos (Or.inr rfl)

/-- The dart `3` lies on the passage `b`. -/
theorem dartPassage_three : dartPassage a b (c, 3) = b c :=
  if_neg three_ne

/-- The dart `0` leaves its crossing in the direction `ε`. -/
theorem dartDirection_zero : dartDirection v a b ε (c, 0) = ε c :=
  if_pos rfl

/-- The dart `1` leaves its crossing to the left of the dart `0`. -/
theorem dartDirection_one : dartDirection v a b ε (c, 1) =
    ε c * SignType.sign (polygonTurn v (a c).1 (b c).1) := by
  unfold dartDirection
  rw [if_neg one_ne_zero', if_pos rfl]

/-- The dart `2` leaves its crossing opposite to the dart `0`. -/
theorem dartDirection_two : dartDirection v a b ε (c, 2) = -ε c := by
  unfold dartDirection
  rw [if_neg two_ne_zero', if_neg two_ne_one', if_pos rfl]

/-- The dart `3` leaves its crossing opposite to the dart `1`. -/
theorem dartDirection_three : dartDirection v a b ε (c, 3) =
    -(ε c * SignType.sign (polygonTurn v (a c).1 (b c).1)) := by
  unfold dartDirection
  rw [if_neg three_ne_zero', if_neg three_ne_one', if_neg three_ne_two']

private theorem two_not_zero_one : ¬((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide

private theorem three_not_zero_one : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide

private theorem one_not_zero_three : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3) := by decide

private theorem two_not_zero_three : ¬((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 3) := by decide

/-- Where the shadow of the passage `b` crosses that of the passage `a` from right to left, the
darts `0` and `1` leave in the direction `ε` and the darts `2` and `3` against it. -/
theorem dartDirection_of_pos (i : ZMod 4) (h : 0 < polygonTurn v (a c).1 (b c).1) :
    dartDirection v a b ε (c, i) = if i = 0 ∨ i = 1 then (ε c : ℤ) else -(ε c : ℤ) := by
  have hs : SignType.sign (polygonTurn v (a c).1 (b c).1) = 1 := sign_pos h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [dartDirection_zero, if_pos (Or.inl rfl)]
  · rw [dartDirection_one, hs, if_pos (Or.inr rfl)]
    simp
  · rw [dartDirection_two, if_neg two_not_zero_one]
  · rw [dartDirection_three, hs, if_neg three_not_zero_one]
    simp

/-- Where the shadow of the passage `b` crosses that of the passage `a` from left to right, the
darts `0` and `3` leave in the direction `ε` and the darts `1` and `2` against it. -/
theorem dartDirection_of_neg (i : ZMod 4) (h : polygonTurn v (a c).1 (b c).1 < 0) :
    dartDirection v a b ε (c, i) = if i = 0 ∨ i = 3 then (ε c : ℤ) else -(ε c : ℤ) := by
  have hs : SignType.sign (polygonTurn v (a c).1 (b c).1) = -1 := sign_neg h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [dartDirection_zero, if_pos (Or.inl rfl)]
  · rw [dartDirection_one, hs, if_neg one_not_zero_three]
    simp
  · rw [dartDirection_two, if_neg two_not_zero_three]
  · rw [dartDirection_three, hs, if_pos (Or.inr rfl)]
    simp

end Darts

end Diagram
