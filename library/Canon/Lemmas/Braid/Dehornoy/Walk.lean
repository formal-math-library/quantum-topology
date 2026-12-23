import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic

/-!
# Walks of signed words in a monoid

Let `M` be a monoid with a family of generators `s : Fin N → M` and let `X` be a set of elements
of `M`, the *arena*. A signed word is a list of letters `(i, e)`, where the flag `e = true` stands
for the generator `s i` and `e = false` for its formal inverse. Such a word is a *walk* from `a`
to `b` inside `X` when one can follow it letter by letter, multiplying on the right by `s i` at a
positive letter and dividing on the right by `s i` at a negative letter, without leaving `X`.

This file sets up walks and the elementary transformations of walks that keep the two end points:
the exchange of two neighbouring letters whose generators commute, the two reversing moves for a
pair of generators that satisfy the braid relation, and the deletion of a letter next to its
inverse. They are the steps of Dehornoy's handle reduction, read inside a set of divisors of a
power of Garside's element; see `Canon.Lemmas.Braid.Dehornoy.HandleReduction`.
-/

namespace HandleReduction

variable {M : Type*} [Monoid M] {N : ℕ}

/-- `Walk s X a w b`: the signed word `w` can be followed from `a` to `b` inside `X`. A positive
letter `(i, true)` moves from `c` to `c * s i`, a negative letter `(i, false)` moves from `c` to
some `c'` with `c' * s i = c`, and every vertex met, the two ends included, lies in `X`. -/
inductive Walk (s : Fin N → M) (X : Set M) : M → List (Fin N × Bool) → M → Prop
  | nil {a : M} (ha : a ∈ X) : Walk s X a [] a
  | pos {a b : M} {i : Fin N} {w : List (Fin N × Bool)} (ha : a ∈ X)
      (h : Walk s X (a * s i) w b) : Walk s X a ((i, true) :: w) b
  | neg {a a' b : M} {i : Fin N} {w : List (Fin N × Bool)} (ha : a ∈ X) (ha' : a' * s i = a)
      (h : Walk s X a' w b) : Walk s X a ((i, false) :: w) b

variable {s : Fin N → M} {X : Set M}

/-- The empty word walks from `a` to `b` exactly when `a = b` lies in the arena. -/
theorem walk_nil_iff {a b : M} : Walk s X a [] b ↔ a ∈ X ∧ a = b := by
  constructor
  · intro h
    cases h with
    | nil ha => exact ⟨ha, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact Walk.nil ha

/-- A walk that starts with a positive letter. -/
theorem walk_pos_iff {a b : M} {i : Fin N} {w : List (Fin N × Bool)} :
    Walk s X a ((i, true) :: w) b ↔ a ∈ X ∧ Walk s X (a * s i) w b := by
  constructor
  · intro h
    cases h with
    | pos ha h => exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩
    exact Walk.pos ha h

/-- A walk that starts with a negative letter. -/
theorem walk_neg_iff {a b : M} {i : Fin N} {w : List (Fin N × Bool)} :
    Walk s X a ((i, false) :: w) b ↔ a ∈ X ∧ ∃ a', a' * s i = a ∧ Walk s X a' w b := by
  constructor
  · intro h
    cases h with
    | neg ha ha' h => exact ⟨ha, _, ha', h⟩
  · rintro ⟨ha, a', ha', h⟩
    exact Walk.neg ha ha' h

/-- The starting point of a walk lies in the arena. -/
theorem Walk.mem_left {a b : M} {w : List (Fin N × Bool)} (h : Walk s X a w b) : a ∈ X := by
  cases h with
  | nil ha => exact ha
  | pos ha _ => exact ha
  | neg ha _ _ => exact ha

/-- The end point of a walk lies in the arena. -/
theorem Walk.mem_right {a b : M} {w : List (Fin N × Bool)} (h : Walk s X a w b) : b ∈ X := by
  induction h with
  | nil ha => exact ha
  | pos _ _ ih => exact ih
  | neg _ _ _ ih => exact ih

/-- Walks can be composed. -/
theorem Walk.append {a b c : M} {w w' : List (Fin N × Bool)} (h : Walk s X a w b)
    (h' : Walk s X b w' c) : Walk s X a (w ++ w') c := by
  induction h with
  | nil _ => exact h'
  | pos ha _ ih => exact Walk.pos ha (ih h')
  | neg ha ha' _ ih => exact Walk.neg ha ha' (ih h')

/-- A walk along a product of two words passes through an intermediate vertex. -/
theorem walk_append_iff {a c : M} {w w' : List (Fin N × Bool)} :
    Walk s X a (w ++ w') c ↔ ∃ b, Walk s X a w b ∧ Walk s X b w' c := by
  constructor
  · intro h
    induction w generalizing a with
    | nil => exact ⟨a, Walk.nil h.mem_left, h⟩
    | cons x w ih =>
      obtain ⟨i, e⟩ := x
      cases e with
      | true =>
        rw [List.cons_append, walk_pos_iff] at h
        obtain ⟨b, h₁, h₂⟩ := ih h.2
        exact ⟨b, Walk.pos h.1 h₁, h₂⟩
      | false =>
        rw [List.cons_append, walk_neg_iff] at h
        obtain ⟨ha, a', ha', h⟩ := h
        obtain ⟨b, h₁, h₂⟩ := ih h
        exact ⟨b, Walk.neg ha ha' h₁, h₂⟩
  · rintro ⟨b, h₁, h₂⟩
    exact h₁.append h₂

/-- The value of a signed word in a group, for a family `σ` of elements of the group: the
product of the `σ i` and their inverses along the word. -/
def val {G : Type*} [Group G] (σ : Fin N → G) (w : List (Fin N × Bool)) : G :=
  (w.map fun l => cond l.2 (σ l.1) (σ l.1)⁻¹).prod

section val

variable {G : Type*} [Group G] (σ : Fin N → G)

/-- The value of the empty word is the unit. -/
@[simp]
theorem val_nil : val σ ([] : List (Fin N × Bool)) = 1 := rfl

/-- The value of a word is the value of its first letter times the value of the rest. -/
@[simp]
theorem val_cons (l : Fin N × Bool) (w : List (Fin N × Bool)) :
    val σ (l :: w) = cond l.2 (σ l.1) (σ l.1)⁻¹ * val σ w := by
  simp [val]

/-- The value of a concatenation is the product of the values. -/
@[simp]
theorem val_append (w w' : List (Fin N × Bool)) : val σ (w ++ w') = val σ w * val σ w' := by
  simp [val]

/-- The word read backwards with all signs changed has the inverse value. -/
theorem val_invRev (w : List (Fin N × Bool)) :
    val σ ((w.map fun l => (l.1, !l.2)).reverse) = (val σ w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e <;> simp [ih]

end val

/-- Along a walk, the image of the end point under a homomorphism to a group is the image of the
starting point times the value of the word. -/
theorem Walk.map_eq {G : Type*} [Group G] (ι : M →* G) {a b : M} {w : List (Fin N × Bool)}
    (h : Walk s X a w b) : ι b = ι a * val (fun i => ι (s i)) w := by
  induction h with
  | nil _ => simp
  | pos _ _ ih => rw [ih, map_mul]; simp [mul_assoc]
  | neg _ ha' _ ih =>
    rw [ih, ← ha', map_mul]; simp [mul_assoc]

end HandleReduction
