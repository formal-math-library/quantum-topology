/-
The symmetry forced on two labelled families of counts by the two decompositions of a rectangle.
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric labels from one product identity

The triangles of the surgery triangle with the two tops as corners fall into classes labelled by
the integers.  A quadruple with a fourth family gives, for every pair of labels `k`, `l`, an
identity `f k * g l = A (k - l) * B (k + l)`: the two sides are the two ways of cutting a rectangle
into triangles.  Knowing only the labels `0` and `1`, where the counts are one, forces
`f k = f (1 - k)`, so that the triangles of the two tops cancel in pairs modulo two in every
multiplicity at the basepoint.  No count of a triangle that covers the basepoint is needed.

## Main results

* `FloerAnalysis.Surgery.symmetric_of_mul_eq`: the symmetry.
* `FloerAnalysis.Surgery.symmetric_of_mul_eq_of_isUnit`: it needs of the second family only that
  the labels `0` and `1` are units.
-/

namespace FloerAnalysis.Surgery

variable {R : Type*} [CommRing R] {f g A B : ℤ → R}

/-- The value at an even label, from those at half of it and its negative. -/
theorem label_two_mul (h : ∀ k l, f k * g l = A (k - l) * B (k + l)) (hf : f 0 = 1) (hg : g 0 = 1)
    (m : ℤ) : f (2 * m) = f m * g (-m) * (f m * g m) ∧ g (2 * m) = f (-m) * g m * (f m * g m) := by
  have h₀ := h 0 0
  have hx := h (2 * m) 0
  have hy := h 0 (2 * m)
  have h₁ := h m m
  have h₂ := h m (-m)
  have h₃ := h (-m) m
  simp only [hf, hg, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self] at h₀ hx hy h₁
  rw [show m + m = 2 * m by ring] at h₁
  rw [show m - -m = 2 * m by ring, add_neg_cancel] at h₂
  rw [show -m - m = -(2 * m) by ring, neg_add_cancel] at h₃
  constructor
  · rw [h₁, h₂, hx]
    linear_combination (A (2 * m) * B (2 * m)) * h₀
  · rw [h₁, h₃, hy]
    linear_combination (A (-(2 * m)) * B (2 * m)) * h₀

/-- The value at an odd label, from those at its two halves and their negatives. -/
theorem label_two_mul_add_one (h : ∀ k l, f k * g l = A (k - l) * B (k + l)) (hf : f 0 = 1)
    (hf' : f 1 = 1) (hg : g 0 = 1) (m : ℤ) :
    f (2 * m + 1) = f (m + 1) * g (-m) * (f (m + 1) * g m) ∧
      g (2 * m + 1) = f (-m) * g (m + 1) * (f (m + 1) * g m) := by
  have h₀ := h 1 0
  have hx := h (2 * m + 1) 0
  have hy := h 0 (2 * m + 1)
  have h₁ := h (m + 1) m
  have h₂ := h (m + 1) (-m)
  have h₃ := h (-m) (m + 1)
  simp only [hf, hf', hg, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add] at h₀ hx hy
  rw [show m + 1 - m = 1 by ring, show m + 1 + m = 2 * m + 1 by ring] at h₁
  rw [show m + 1 - -m = 2 * m + 1 by ring, show m + 1 + -m = 1 by ring] at h₂
  rw [show -m - (m + 1) = -(2 * m + 1) by ring, show -m + (m + 1) = 1 by ring] at h₃
  constructor
  · rw [h₁, h₂, hx]
    linear_combination (A (2 * m + 1) * B (2 * m + 1)) * h₀
  · rw [h₁, h₃, hy]
    linear_combination (A (-(2 * m + 1)) * B (2 * m + 1)) * h₀

/-- **The labels are symmetric.**  If two families of elements of a commutative ring have the
product identity of a rectangle and are one at the labels `0` and `1`, then each is invariant
under `k ↦ 1 - k`, and the two are equal. -/
theorem symmetric_of_mul_eq (h : ∀ k l, f k * g l = A (k - l) * B (k + l)) (hf : f 0 = 1)
    (hf' : f 1 = 1) (hg : g 0 = 1) (hg' : g 1 = 1) (k : ℤ) : f k = f (1 - k) ∧ g k = f k := by
  induction hn : (2 * k - 1).natAbs using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  subst hn
  -- it suffices to treat an even label, the odd ones being their mirror images
  suffices key : ∀ m : ℤ, (∀ j : ℤ, (2 * j - 1).natAbs < (4 * m - 1).natAbs →
      f j = f (1 - j) ∧ g j = f j) →
      f (2 * m) = f (1 - 2 * m) ∧ g (2 * m) = f (2 * m) ∧ g (1 - 2 * m) = f (1 - 2 * m) by
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨e₁, e₂, -⟩ := key m fun j hj => ih _ (by omega) j rfl
      exact ⟨e₁, e₂⟩
    · obtain ⟨e₁, -, e₃⟩ := key (-m) fun j hj => ih _ (by omega) j rfl
      rw [show (1 : ℤ) - 2 * -m = 2 * m + 1 by ring] at e₁ e₃
      exact ⟨by rw [show (1 : ℤ) - (2 * m + 1) = 2 * -m by ring]; exact e₁.symm, e₃⟩
  intro m ihm
  obtain ⟨a₁, a₂⟩ := label_two_mul h hf hg m
  obtain ⟨b₁, b₂⟩ := label_two_mul_add_one h hf hf' hg (-m)
  rw [show 2 * -m + 1 = 1 - 2 * m by ring, neg_neg, show -m + 1 = 1 - m by ring] at b₁ b₂
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨p₁, p₂⟩ := ihm m (by omega)
    obtain ⟨-, q₂⟩ := ihm (-m) (by omega)
    obtain ⟨-, r₂⟩ := ihm (1 - m) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [a₁, b₁, p₁, q₂]; ring
    · rw [a₁, a₂, p₂, q₂]; ring
    · rw [b₁, b₂, r₂, p₂, q₂]; ring
  · simp [hf, hf', hg, hg']
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm'
    · -- the first labels beyond `0` and `1`
      obtain ⟨c₁, -⟩ := label_two_mul_add_one h hf hf' hg (-1)
      norm_num at a₁ a₂ b₁ b₂ c₁ ⊢
      simp only [hf, hf', hg, hg', mul_one, one_mul] at a₁ a₂ b₁ b₂ c₁ ⊢
      exact ⟨a₁.trans c₁.symm, a₂.trans (c₁.trans a₁.symm), c₁.symm⟩
    · obtain ⟨p₁, p₂⟩ := ihm m (by omega)
      obtain ⟨-, q₂⟩ := ihm (-m) (by omega)
      obtain ⟨-, r₂⟩ := ihm (1 - m) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [a₁, b₁, p₁, q₂]; ring
      · rw [a₁, a₂, p₂, q₂]; ring
      · rw [b₁, b₂, r₂, p₂, q₂]; ring

/-- **The symmetry needs little of the second family.**  It is enough that the first family is
one at the labels `0` and `1` and the second a unit there: a linear exponent in the label of the
second family is absorbed by the two others. -/
theorem symmetric_of_mul_eq_of_isUnit (h : ∀ k l, f k * g l = A (k - l) * B (k + l))
    (hf : f 0 = 1) (hf' : f 1 = 1) (hg : IsUnit (g 0)) (hg' : IsUnit (g 1)) (k : ℤ) :
    f k = f (1 - k) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hg'
  -- `g l` times `a⁻¹ (a / b) ^ l`; the two sums of a label split `l` between the two factors
  set Y : Rˣ := a * b⁻¹
  refine (symmetric_of_mul_eq (f := f) (g := fun l => ↑(a⁻¹ * Y ^ l) * g l)
    (A := fun m => ↑(a⁻¹ * Y ^ (-(m / 2))) * A m) (B := fun n => ↑(Y ^ (n / 2)) * B n) ?_ hf hf'
    ?_ ?_ k).1
  · intro k l
    have hpow : Y ^ l = Y ^ (-((k - l) / 2)) * Y ^ ((k + l) / 2) := by
      rw [← zpow_add]
      congr 1
      omega
    simp only [hpow, Units.val_mul]
    linear_combination ((↑a⁻¹ : R) * ↑(Y ^ (-((k - l) / 2))) * ↑(Y ^ ((k + l) / 2))) * h k l
  · simp [← ha]
  · simp [Y, ← hb]

end FloerAnalysis.Surgery
