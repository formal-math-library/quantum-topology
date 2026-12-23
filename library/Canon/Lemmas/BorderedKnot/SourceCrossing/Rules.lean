/-
The rules for the crossing of two strands in closed form.
-/
import Canon.Lemmas.BorderedKnot.SourceCrossing.Definition

/-!
# The rules for the crossing of two strands in closed form

This file contains lemmas and auxiliary definitions for them only.
-/

namespace BorderedKnot.SourceCrossing

open SliceState

/-- The change of the count at the left strand. -/
def Shifts.left : Shifts → ℤ
  | .L₁ | .L₁L₂ => 1
  | .R₁ | .R₂R₁ => -1
  | _ => 0

/-- The change of the count at the right strand. -/
def Shifts.right : Shifts → ℤ
  | .L₂ | .L₁L₂ => 1
  | .R₂ | .R₂R₁ => -1
  | _ => 0

/-- A product of shifts moves by at most one. -/
theorem Shifts.bounds (s : Shifts) :
    (s.left ≤ 1 ∧ -1 ≤ s.left) ∧ (s.right ≤ 1 ∧ -1 ≤ s.right) := by
  cases s <;> decide

namespace Elementary

variable {a b : Elementary}

/-- The doubled weight at the left strand. -/
def weight₁ (a : Elementary) : ℕ := 2 * a.u₁ + a.shifts.left.natAbs

/-- The doubled weight at the right strand. -/
def weight₂ (a : Elementary) : ℕ := 2 * a.u₂ + a.shifts.right.natAbs

/-- Elementary elements are determined by their weights and the changes of the counts. -/
theorem ext_weight (h₁ : a.shifts.left = b.shifts.left) (h₂ : a.shifts.right = b.shifts.right)
    (h₃ : a.weight₁ = b.weight₁) (h₄ : a.weight₂ = b.weight₂) : a = b := by
  obtain ⟨s, p, q⟩ := a
  obtain ⟨s', p', q'⟩ := b
  obtain rfl : s = s' := by
    cases s <;> cases s' <;> simp_all [Shifts.left, Shifts.right]
  simp only [weight₁, weight₂] at h₃ h₄
  obtain rfl : p = p' := by omega
  obtain rfl : q = q' := by omega
  rfl

/-- Multiplication by `U₁` and `U₂` keeps the shifts. -/
theorem shifts_mul (r s : ℕ) : (a.mul r s).shifts = a.shifts := rfl

/-- Multiplication by `U₁` raises the weight at the left strand. -/
theorem weight₁_mul (r s : ℕ) : (a.mul r s).weight₁ = a.weight₁ + 2 * r := by
  simp only [weight₁, mul]; omega

/-- Multiplication by `U₂` raises the weight at the right strand. -/
theorem weight₂_mul (r s : ℕ) : (a.mul r s).weight₂ = a.weight₂ + 2 * s := by
  simp only [weight₂, mul]; omega

end Elementary

/-- The change of the count at the left position below a corner. -/
def liftLeft : Corner → ℤ
  | .west => 1
  | _ => 0

/-- The change of the count at the right position below a corner. -/
def liftRight : Corner → ℤ
  | .east => -1
  | _ => 0

/-- A term with one input balances the counts and the weights and fulfils the closed rule. -/
theorem One.spec {X Y a b} (h : One X a b Y) :
    (b.shifts.left = a.shifts.left + liftLeft X - liftLeft Y ∧
      b.shifts.right = a.shifts.right + liftRight X - liftRight Y ∧
      (b.weight₁ : ℤ) = a.weight₂ + (X.grading.1 - Y.grading.1) / 2 ∧
      (b.weight₂ : ℤ) = a.weight₁ + (X.grading.2 - Y.grading.2) / 2) ∧
    (X = .south ∧ Y = .south ∧ a.weight₁ = a.weight₂ ∨
      crossingMoves a.weight₁ a.weight₂ X Y) := by
  induction h with
  | arrow h =>
    simp only [diagram, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
      exact ⟨by decide, by simp [crossingMoves, Elementary.weight₁, Elementary.weight₂,
        Shifts.left, Shifts.right]⟩
  | @both X Y a b h ih | @north₁ Y a b h ih | @north₂ Y a b h ih | @west₁ Y a b h ih
  | @east₂ Y a b h ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := ih
    simp only [Elementary.shifts_mul, Elementary.weight₁_mul, Elementary.weight₂_mul]
    refine ⟨⟨h1, h2, by push_cast; omega, by push_cast; omega⟩, ?_⟩
    first
      | cases X <;> cases Y <;> simp only [crossingMoves] at h5 ⊢ <;> omega
      | cases Y <;> simp [crossingMoves] at h5 ⊢ <;> omega

/-- The condition of `crossingTwo` on the doubled weights of the inputs. -/
def Crosses (p q p' q' : ℕ) (Y : Corner) : Prop :=
  q < p ∧ (p + p' < q + q' ∨ p + p' = q + q' ∧ Y = .east) ∨
    p < q ∧ (q + q' < p + p' ∨ p + p' = q + q' ∧ Y = .west)

/-- A term with two inputs balances the counts and the weights and fulfils the closed rule. -/
theorem Two.spec {Y a a' b} (h : Two a a' b Y) :
    (b.shifts.left = a.shifts.left + a'.shifts.left - liftLeft Y ∧
      b.shifts.right = a.shifts.right + a'.shifts.right - liftRight Y ∧
      (b.weight₁ : ℤ) = a.weight₂ + a'.weight₂ + (-1 - Y.grading.1) / 2 ∧
      (b.weight₂ : ℤ) = a.weight₁ + a'.weight₁ + (-1 - Y.grading.2) / 2) ∧
    Y ≠ .south ∧ Crosses a.weight₁ a.weight₂ a'.weight₁ a'.weight₂ Y := by
  induction h with
  | first h ih | second h ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := ih
    simp only [Crosses, Elementary.shifts_mul, Elementary.weight₁_mul, Elementary.weight₂_mul] at *
    refine ⟨⟨h1, h2, by push_cast; omega, by push_cast; omega⟩, h5, ?_⟩
    exact h6.imp (And.imp (by omega) (Or.imp (by omega) (And.imp_left (by omega))))
      (And.imp (by omega) (Or.imp (by omega) (And.imp_left (by omega))))
  | east t | west n | north_zero n | north_zero' t =>
    simp [Crosses, Elementary.weight₁, Elementary.weight₂, Shifts.left, Shifts.right, liftLeft,
      liftRight, Corner.grading]
    try omega
  | @east_lt n t a a' h ha | @east_le n t a a' h ha | @west_lt n t a a' h ha
  | @west_le n t a a' h ha | @north_lt n t a a' h ha | @north_le n t a a' h ha
  | @north_lt' n t a a' h ha | @north_le' n t a a' h ha =>
    rcases ha with ha | ha | ha <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha <;>
      simp [Crosses, Elementary.weight₁, Elementary.weight₂, Shifts.left, Shifts.right, liftLeft,
        liftRight, Corner.grading] <;> omega

/-- The shifts lead from a state that has the middle interval (`u`) or not to one that has it (`v`)
or not. -/
def Shifts.Joins (u v : Prop) : Shifts → Prop
  | .one => u ↔ v
  | .L₁ | .R₂ => u ∧ ¬ v
  | .R₁ | .L₂ => ¬ u ∧ v
  | .L₁L₂ | .R₂R₁ => u ∧ v

/-- The diagram has an arrow from `X` to `Y` with the input `a`. -/
def HasArrow (X : Corner) (a : Elementary) (Y : Corner) : Prop :=
  ∃ e ∈ diagram, e.1 = X ∧ e.2.1 = a ∧ e.2.2.2 = Y

/-- The diagram can be searched. -/
instance (X a Y) : Decidable (HasArrow X a Y) :=
  inferInstanceAs (Decidable (∃ e ∈ diagram, _))

/-- An arrow is a term. -/
theorem HasArrow.one {X a Y} (h : HasArrow X a Y) : ∃ b, One X a b Y := by
  obtain ⟨⟨X, a, b, Y⟩, h, rfl, rfl, rfl⟩ := h
  exact ⟨b, .arrow h⟩

/-- The terms from the corner north. -/
theorem HasArrow.north {Y s} (h : HasArrow .north ⟨s, 0, 0⟩ Y) (p q : ℕ) :
    ∃ b, One .north ⟨s, p, q⟩ b Y := by
  induction p with
  | zero =>
    induction q with
    | zero => exact h.one
    | succ q ih => exact ⟨_, ih.choose_spec.north₂⟩
  | succ p ih => exact ⟨_, ih.choose_spec.north₁⟩

/-- The terms from the corner west. -/
theorem HasArrow.west {Y s r p q} (h : HasArrow .west ⟨s, r, 0⟩ Y) (hp : q + r ≤ p) :
    ∃ b, One .west ⟨s, p, q⟩ b Y := by
  induction q generalizing p with
  | zero =>
    induction p, hp using Nat.le_induction with
    | base => rw [Nat.zero_add]; exact h.one
    | succ p _ ih => exact ⟨_, ih.choose_spec.west₁⟩
  | succ q ih =>
    obtain _ | p := p
    · omega
    · exact ⟨_, (ih (p := p) (by omega)).choose_spec.both⟩

/-- The terms from the corner east. -/
theorem HasArrow.east {Y s r p q} (h : HasArrow .east ⟨s, 0, r⟩ Y) (hp : p + r ≤ q) :
    ∃ b, One .east ⟨s, p, q⟩ b Y := by
  induction p generalizing q with
  | zero =>
    induction q, hp using Nat.le_induction with
    | base => rw [Nat.zero_add]; exact h.one
    | succ p _ ih => exact ⟨_, ih.choose_spec.east₂⟩
  | succ p ih =>
    obtain _ | q := q
    · omega
    · exact ⟨_, (ih (q := q) (by omega)).choose_spec.both⟩

/-- The terms from the corner south. -/
theorem HasArrow.south {Y s} (h : HasArrow .south ⟨s, 0, 0⟩ Y) (p : ℕ) :
    ∃ b, One .south ⟨s, p, p⟩ b Y := by
  induction p with
  | zero => exact h.one
  | succ p ih => exact ⟨_, ih.choose_spec.both⟩

/-- Every term that the closed rule for one input allows is a term of the source. -/
theorem exists_one {X Y a} (h : a.shifts.Joins (X = .north) (Y = .north))
    (h' : X = .south ∧ Y = .south ∧ a.weight₁ = a.weight₂ ∨
      crossingMoves a.weight₁ a.weight₂ X Y) : ∃ b, One X a b Y := by
  obtain ⟨s, p, q⟩ := a
  cases X <;> cases Y <;> cases s <;>
    simp [Shifts.Joins, crossingMoves, Elementary.weight₁, Elementary.weight₂, Shifts.left,
      Shifts.right] at h h' <;>
    first
    | exact HasArrow.north (by decide) p q
    | exact HasArrow.west (r := 0) (by decide) (by omega)
    | exact HasArrow.west (r := 1) (by decide) (by omega)
    | exact HasArrow.east (r := 0) (by decide) (by omega)
    | exact HasArrow.east (r := 1) (by decide) (by omega)
    | exact h' ▸ HasArrow.south (by decide) p

/-- The lines of the table for two inputs. -/
theorem exists_two_base {Y : Corner} {u : Prop} (hY : Y ≠ .south) {s s' : Shifts} {p q p' q' : ℕ}
    (h1 : s.Joins False u) (h2 : s'.Joins u (Y = .north))
    (h3 : s.left + s'.left - liftLeft Y ≤ 1 ∧ -1 ≤ s.left + s'.left - liftLeft Y)
    (h4 : s.right + s'.right - liftRight Y ≤ 1 ∧ -1 ≤ s.right + s'.right - liftRight Y)
    (h5 : s = .R₁ → s' = .R₂ → p + p' = 0) (h6 : s = .L₂ → s' = .L₁ → q + q' = 0)
    (h7 : Crosses (Elementary.weight₁ ⟨s, p, q⟩) (Elementary.weight₂ ⟨s, p, q⟩)
      (Elementary.weight₁ ⟨s', p', q'⟩) (Elementary.weight₂ ⟨s', p', q'⟩) Y)
    (hp : p = 0 ∨ q = 0) (hp' : p' = 0 ∨ q' = 0) : ∃ b, Two ⟨s, p, q⟩ ⟨s', p', q'⟩ b Y := by
  set n := (Elementary.weight₁ ⟨s, p, q⟩ + Elementary.weight₁ ⟨s', p', q'⟩) / 2 with hn
  set t := (Elementary.weight₂ ⟨s, p, q⟩ + Elementary.weight₂ ⟨s', p', q'⟩) / 2 with ht
  by_cases hu : u <;> cases s <;> cases s' <;> cases Y <;>
    simp [Shifts.Joins, Crosses, Elementary.weight₁, Elementary.weight₂, Shifts.left, Shifts.right,
      liftLeft, liftRight, hu] at h1 h2 h3 h4 h5 h6 h7 hY hn ht
  all_goals obtain h7 | h7 := h7
  all_goals first
    | omega
    | exact ⟨_, .east_lt (n := n - 1) (t := t) (by omega) (by simp; omega)⟩
    | exact ⟨_, .east_le (n := n - 1) (t := t) (by omega) (by simp; omega)⟩
    | exact ⟨_, .west_lt (n := n) (t := t - 1) (by omega) (by simp; omega)⟩
    | exact ⟨_, .west_le (n := n) (t := t - 1) (by omega) (by simp; omega)⟩
    | exact ⟨_, .north_lt (n := n - 1) (t := t) (by omega) (by simp; omega)⟩
    | exact ⟨_, .north_le (n := n - 1) (t := t) (by omega) (by simp; omega)⟩
    | exact ⟨_, .north_lt' (n := n) (t := t - 1) (by omega) (by simp; omega)⟩
    | exact ⟨_, .north_le' (n := n) (t := t - 1) (by omega) (by simp; omega)⟩
    | skip
  · obtain rfl | h : p = 0 ∨ 1 ≤ p := by omega
    · obtain ⟨t, rfl⟩ : ∃ t, q' = t + 1 := ⟨q' - 1, by omega⟩
      obtain ⟨rfl, rfl⟩ : q = 0 ∧ p' = 0 := by omega
      exact ⟨_, .north_zero' _⟩
    · exact ⟨_, .north_le' (n := n) (t := t - 1) (by omega) (by simp; omega)⟩
  · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ p' = 0 ∧ q = 0 := by omega
    exact ⟨_, .east q'⟩
  · obtain rfl | h : q = 0 ∨ 1 ≤ q := by omega
    · obtain ⟨n, rfl⟩ : ∃ n, p' = n + 1 := ⟨p' - 1, by omega⟩
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q' = 0 := by omega
      exact ⟨_, .north_zero _⟩
    · exact ⟨_, .north_le (n := n - 1) (t := t) (by omega) (by simp; omega)⟩
  · obtain ⟨rfl, rfl, rfl⟩ : q = 0 ∧ q' = 0 ∧ p = 0 := by omega
    exact ⟨_, .west p'⟩

/-- Every term that the closed rule for two inputs allows is a term of the source, if its output
neither moves too far nor vanishes. -/
theorem exists_two {Y : Corner} {u : Prop} (hY : Y ≠ .south) {a a' : Elementary}
    (h1 : a.shifts.Joins False u) (h2 : a'.shifts.Joins u (Y = .north))
    (h3 : a.shifts.left + a'.shifts.left - liftLeft Y ≤ 1 ∧
      -1 ≤ a.shifts.left + a'.shifts.left - liftLeft Y)
    (h4 : a.shifts.right + a'.shifts.right - liftRight Y ≤ 1 ∧
      -1 ≤ a.shifts.right + a'.shifts.right - liftRight Y)
    (h5 : a.shifts = .R₁ → a'.shifts = .R₂ → a.u₁ + a'.u₁ = 0)
    (h6 : a.shifts = .L₂ → a'.shifts = .L₁ → a.u₂ + a'.u₂ = 0)
    (h7 : Crosses a.weight₁ a.weight₂ a'.weight₁ a'.weight₂ Y) : ∃ b, Two a a' b Y := by
  obtain ⟨s, p, q⟩ := a
  obtain ⟨s', p', q'⟩ := a'
  dsimp only at h1 h2 h3 h4 h5 h6
  induction hn : min p q + min p' q' generalizing p q p' q' with
  | zero => exact exists_two_base hY h1 h2 h3 h4 h5 h6 h7 (by omega) (by omega)
  | succ n ih =>
    simp only [Crosses, Elementary.weight₁, Elementary.weight₂] at h7 ih
    by_cases h : p = 0 ∨ q = 0
    · obtain ⟨p', rfl⟩ : ∃ r, p' = r + 1 := ⟨p' - 1, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
      obtain ⟨b, hb⟩ := ih (p := p) (q := q) (p' := p') (q' := q')
        (fun e e' => by have := h5 e e'; omega) (fun e e' => by have := h6 e e'; omega)
        (h7.imp (And.imp (by omega) (Or.imp (by omega) (And.imp_left (by omega))))
          (And.imp (by omega) (Or.imp (by omega) (And.imp_left (by omega))))) (by omega)
      exact ⟨_, hb.second⟩
    · obtain ⟨p, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      obtain ⟨b, hb⟩ := ih (p := p) (q := q) (p' := p') (q' := q')
        (fun e e' => by have := h5 e e'; omega) (fun e e' => by have := h6 e e'; omega)
        (h7.imp (And.imp (by omega) (Or.imp (by omega) (And.imp_left (by omega))))
          (And.imp (by omega) (Or.imp (by omega) (And.imp_left (by omega))))) (by omega)
      exact ⟨_, hb.first⟩

/-- The condition of `crossingOne` on the doubled weights `p`, `q` of an input of which `C_j` is
used up, `j = 2` or `j = 1`. -/
def UsesUp (j p q : ℕ) (Y : Corner) : Prop :=
  j = 2 ∧ (Y = .west ∧ p = q ∨ Y = .north ∧ p = q + 1 ∨ Y = .east ∧ p = q + 2) ∨
    j = 1 ∧ (Y = .east ∧ q = p ∨ Y = .north ∧ q = p + 1 ∨ Y = .west ∧ q = p + 2)

/-- A further action uses up one exterior generator and balances the counts and the weights. -/
theorem exterior_spec {Y a b J K} (h : (a, J, b, K, Y) ∈ exteriorActions) (r : ℕ) :
    (b.shifts.left = a.shifts.left - liftLeft Y ∧ b.shifts.right = a.shifts.right - liftRight Y) ∧
      Y ≠ .south ∧ ∃ j ∈ J, K = (J \ {j}).image (Equiv.swap 1 2) ∧
        UsesUp j (a.mul r r).weight₁ (a.mul r r).weight₂ Y ∧
        ((b.mul r r).weight₁ : ℤ) =
          (a.mul r r).weight₂ + (if j = 2 then 2 else 0) + (-1 - Y.grading.1) / 2 ∧
        ((b.mul r r).weight₂ : ℤ) =
          (a.mul r r).weight₁ + (if j = 1 then 2 else 0) + (-1 - Y.grading.2) / 2 := by
  simp only [exteriorActions, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h <;>
    refine ⟨by decide, by decide, ?_⟩
  all_goals first
    | refine ⟨2, by decide, by decide, ?_⟩
    | refine ⟨1, by decide, by decide, ?_⟩
  all_goals
    simp only [Elementary.weight₁_mul, Elementary.weight₂_mul]
    simp [UsesUp, Elementary.weight₁, Elementary.weight₂, Shifts.left, Shifts.right, Corner.grading]
    try omega

/-- Only one exterior generator is used up. -/
theorem UsesUp.eq {j j' p q Y} (h : UsesUp j p q Y) (h' : UsesUp j' p q Y) : j = j' := by
  unfold UsesUp at h h'
  cases Y <;> simp at h h' <;> omega

/-- The list of further actions has an entry from `a C_J` to `Y` that puts out `C_K`. -/
def HasExterior (a : Elementary) (J K : Finset ℕ) (Y : Corner) : Prop :=
  ∃ e ∈ exteriorActions, e.1 = a ∧ e.2.1 = J ∧ e.2.2.2.1 = K ∧ e.2.2.2.2 = Y

/-- The list of further actions can be searched. -/
instance (a J K Y) : Decidable (HasExterior a J K Y) :=
  inferInstanceAs (Decidable (∃ e ∈ exteriorActions, _))

/-- The multiples of an entry by `U₁ U₂`. -/
theorem HasExterior.exists_mul {s p q J K Y} (h : HasExterior ⟨s, p, q⟩ J K Y) (r : ℕ) :
    ∃ a b t, (a, J, b, K, Y) ∈ exteriorActions ∧ a.mul t t = ⟨s, r + p, r + q⟩ := by
  obtain ⟨⟨a, J, b, K, Y⟩, h, rfl, rfl, rfl, rfl⟩ := h
  rw [Nat.add_comm r, Nat.add_comm r]
  exact ⟨_, _, r, h, rfl⟩

/-- Every further action that the closed rule allows is one of the source. -/
theorem exists_exterior {Y a j J} (hJ : J ⊆ {1, 2}) (hj : j ∈ J)
    (h : a.shifts.Joins False (Y = .north)) (h' : UsesUp j a.weight₁ a.weight₂ Y) :
    ∃ a₀ b r, (a₀, J, b, (J \ {j}).image (Equiv.swap 1 2), Y) ∈ exteriorActions ∧
      a₀.mul r r = a := by
  obtain ⟨s, p, q⟩ := a
  have hJ' : J ∈ ({1, 2} : Finset ℕ).powerset := Finset.mem_powerset.2 hJ
  rw [show ({1, 2} : Finset ℕ).powerset = {∅, {1}, {2}, {1, 2}} by decide] at hJ'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'
  rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> rcases hJ' with rfl | rfl | rfl | rfl <;>
    simp at hj <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> cases s <;>
    simp [Shifts.Joins, Elementary.weight₁, Elementary.weight₂, Shifts.left, Shifts.right] at h h'
  all_goals first
    | exact h' ▸ HasExterior.exists_mul (p := 0) (q := 0) (by decide) _
    | obtain rfl : p = q + 1 := by omega
      exact HasExterior.exists_mul (p := 1) (q := 0) (by decide) _
    | obtain rfl : q = p + 1 := by omega
      exact HasExterior.exists_mul (p := 0) (q := 1) (by decide) _

/-- The terms without input. -/
theorem action_nil {X Y : Corner} {b : Elementary × Finset ℕ} :
    Action X [] b Y ↔ Y = .south ∧ (X = .west ∧ b = (⟨.L₁, 0, 0⟩, ∅) ∨
      X = .east ∧ b = (⟨.R₂, 0, 0⟩, ∅)) := by
  constructor
  · intro h
    cases h with
    | west => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | east => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.west, .east]

/-- The terms with two inputs. -/
theorem action_two {X Y : Corner} {a a' b : Elementary × Finset ℕ} :
    Action X [a, a'] b Y ↔ X = .south ∧ Disjoint a.2 a'.2 ∧ Two a.1 a'.1 b.1 Y ∧
      b.2 = (a.2 ∪ a'.2).image (Equiv.swap 1 2) := by
  constructor
  · intro h
    cases h with
    | two h hJ => exact ⟨rfl, hJ, h, rfl⟩
  · obtain ⟨b, K⟩ := b
    rintro ⟨rfl, h, h', rfl⟩
    exact .two h' h

/-- There are no terms with more inputs. -/
theorem action_long {X Y : Corner} {a a' a'' b : Elementary × Finset ℕ}
    {as : List (Elementary × Finset ℕ)} : ¬ Action X (a :: a' :: a'' :: as) b Y :=
  nofun

/-- The terms with one input. -/
theorem action_one {X Y : Corner} {a b : Elementary × Finset ℕ} :
    Action X [a] b Y ↔ One X a.1 b.1 Y ∧ b.2 = a.2.image (Equiv.swap 1 2) ∨
      X = .south ∧ ∃ a₀ b₀ r, (a₀, a.2, b₀, b.2, Y) ∈ exteriorActions ∧ a.1 = a₀.mul r r ∧
        b.1 = b₀.mul r r := by
  constructor
  · intro h
    cases h with
    | one h J => exact .inl ⟨h, rfl⟩
    | exterior h r => exact .inr ⟨rfl, _, _, r, h, rfl, rfl⟩
  · obtain ⟨a, J⟩ := a
    obtain ⟨b, K⟩ := b
    rintro (⟨h, rfl⟩ | ⟨rfl, a₀, b₀, r, h, rfl, rfl⟩)
    exacts [.one h J, .exterior h r]

/-- The shifts `R₁` and `R₂` lead to the corner east. -/
theorem eq_east {Y : Corner} {u : Prop} (hY : Y ≠ .south) (h : Shifts.R₂.Joins u (Y = .north))
    (h' : -1 ≤ Shifts.R₁.left + Shifts.R₂.left - liftLeft Y) : Y = .east := by
  cases Y <;> simp [Shifts.Joins, Shifts.left, liftLeft] at hY h h' ⊢

/-- The shifts `L₂` and `L₁` lead to the corner west. -/
theorem eq_west {Y : Corner} {u : Prop} (hY : Y ≠ .south) (h : Shifts.L₁.Joins u (Y = .north))
    (h' : Shifts.L₂.right + Shifts.L₁.right - liftRight Y ≤ 1) : Y = .west := by
  cases Y <;> simp [Shifts.Joins, Shifts.right, liftRight] at hY h h' ⊢

end BorderedKnot.SourceCrossing
