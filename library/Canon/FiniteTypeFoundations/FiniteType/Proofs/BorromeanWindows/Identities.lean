/-
Identities among commutators of full twists of neighbouring strands.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Identities among windows

In a group, for elements `a`, `b`, `c` with the braid relations of neighbouring crossings, the
commutators of squares of neighbours satisfy antisymmetry, additivity in a band of two strands
and the identity of Hall and Witt.  They are used for the Borromean windows of braids.

## Main definitions

* `FiniteTypeFoundations.squareWindow`: the commutator of the squares of two elements.

## Main results

* `FiniteTypeFoundations.squareWindow_antisymm_left`, `squareWindow_antisymm_right`.
* `FiniteTypeFoundations.squareWindow_band`, `squareWindow_hallWitt`.
-/

namespace FiniteTypeFoundations

variable {G : Type*} [Group G] {a b c : G}

/-- The commutator of the squares of two elements. -/
def squareWindow (a b : G) : G :=
  a * a * (b * b) * (a * a)⁻¹ * (b * b)⁻¹

/-- The full twist of two strands commutes with the passage of the third round both. -/
theorem commute_pair_twist (h : a * b * a = b * a * b) : Commute (a * a) (b * (a * a) * b) := by
  have e : Commute a (b * (a * a) * b) :=
    calc a * (b * (a * a) * b) = (a * b * a) * (a * b) := by simp only [mul_assoc]
      _ = b * a * (b * a * b) := by rw [h]; simp only [mul_assoc]
      _ = b * a * (a * b * a) := by rw [h]
      _ = b * (a * a) * b * a := by simp only [mul_assoc]
  exact e.mul_left e

/-- A square conjugated by a neighbour, the other way round. -/
theorem conj_square_neighbour (h : a * b * a = b * a * b) :
    a⁻¹ * (b * b) * a = b * (a * a) * b⁻¹ := by
  have h1 : a⁻¹ * b * a = b * a * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul]
    simpa only [mul_assoc] using h.symm
  calc a⁻¹ * (b * b) * a = (a⁻¹ * b * a) * (a⁻¹ * b * a) := by group
    _ = _ := by rw [h1]; group

/-- **Antisymmetry in the first two strands.** -/
theorem squareWindow_antisymm_left (h : a * b * a = b * a * b) :
    a⁻¹ * squareWindow a b * a *
      ((a⁻¹ * (b * b) * a) * squareWindow a b * (a⁻¹ * (b * b) * a)⁻¹) = 1 := by
  unfold squareWindow
  calc _ = a * a * ((a⁻¹ * (b * b) * a) * (b * b)) * (a * a)⁻¹ *
        ((a⁻¹ * (b * b) * a) * (b * b))⁻¹ := by group
    _ = a * a * (b * (a * a) * b) * (a * a)⁻¹ * (b * (a * a) * b)⁻¹ := by
        rw [conj_square_neighbour h]; group
    _ = 1 := by rw [(commute_pair_twist h).eq]; group

/-- **Antisymmetry in the last two strands.** -/
theorem squareWindow_antisymm_right (h : a * b * a = b * a * b) :
    (a * (b * b) * a⁻¹) * squareWindow a b * (a * (b * b) * a⁻¹)⁻¹ *
      (b⁻¹ * squareWindow a b * b) = 1 := by
  unfold squareWindow
  calc _ = (a * (b * b) * a⁻¹) * (a * a * (b * b) * (a * a)⁻¹ * (b * b)⁻¹) *
        (a * (b * b) * a⁻¹)⁻¹ *
        ((b⁻¹ * (a * a) * b) * (b * b) * (b⁻¹ * (a * a) * b)⁻¹ * (b * b)⁻¹) := by group
    _ = (a * (b * b) * a) * (b * b) * (a * (b * b) * a)⁻¹ * (b * b)⁻¹ := by
        rw [conj_square_neighbour h.symm]; group
    _ = 1 := by rw [← (commute_pair_twist h.symm).eq]; group

/-- **Additivity in a band of two strands.** -/
theorem squareWindow_band (h : a * b * a = b * a * b) (hac : Commute a c) :
    b * (a * a) * b * (c * c) * (b * (a * a) * b)⁻¹ * (c * c)⁻¹ =
      b * (a * a) * b⁻¹ * squareWindow b c * (b * (a * a) * b⁻¹)⁻¹ *
        (a⁻¹ * squareWindow b c * a) := by
  have hc : a⁻¹ * (c * c) * a = c * c := by
    rw [mul_assoc, ((hac.mul_right hac).eq).symm, inv_mul_cancel_left]
  calc _ = b * (a * a) * b⁻¹ * squareWindow b c * (b * (a * a) * b⁻¹)⁻¹ *
        (b * (a * a) * b⁻¹ * (c * c) * (b * (a * a) * b⁻¹)⁻¹ * (c * c)⁻¹) := by
        unfold squareWindow; group
    _ = b * (a * a) * b⁻¹ * squareWindow b c * (b * (a * a) * b⁻¹)⁻¹ *
        ((a⁻¹ * (b * b) * a) * (a⁻¹ * (c * c) * a) * (a⁻¹ * (b * b) * a)⁻¹ *
          (a⁻¹ * (c * c) * a)⁻¹) := by rw [conj_square_neighbour h, hc]
    _ = _ := by unfold squareWindow; group

/-- The nested window which the crossing `c` makes of the window of `a` and `b`. -/
def nestedWindow (a b c q : G) : G :=
  q * (squareWindow a b * (c * c) * (squareWindow a b)⁻¹ * (c * c)⁻¹) * q⁻¹

/-- **The identity of Hall and Witt for three loops of one strand.** -/
theorem squareWindow_hallWitt (h : a * b * a = b * a * b) (h' : b * c * b = c * b * c)
    (hac : Commute a c) :
    nestedWindow a b c (a * (b * b) * a⁻¹) *
      nestedWindow a b c ((a * b * c * b)⁻¹ * (a * (b * b) * a⁻¹)) *
      nestedWindow a b c ((a * b * c * b)⁻¹ * (a * b * c * b)⁻¹ * (a * (b * b) * a⁻¹)) = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, x = b * b := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = a * (b * b) * a⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = c * c := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = a * b * c * b := ⟨_, rfl⟩
  have eb : ∀ w, b * (c * (b * w)) = c * (b * (c * w)) := fun w => by
    simpa only [mul_assoc] using congrArg (· * w) h'
  have ea : ∀ w, a * (b * (a * w)) = b * (a * (b * w)) := fun w => by
    simpa only [mul_assoc] using congrArg (· * w) h
  have ca : ∀ w, c * (a * w) = a * (c * w) := fun w => hac.symm.left_comm w
  have hzk : k⁻¹ * z * k = x := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, hz, hx, hk]
    calc c * c * (a * b * c * b) = a * (c * (c * (b * (c * b)))) := by
          simp only [mul_assoc, ca]
      _ = a * (c * (b * (c * (b * b)))) := by rw [← eb]
      _ = a * b * c * b * (b * b) := by simp only [← eb, mul_assoc]
  have hyk : k⁻¹ * y * k = z := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, hy, hz, hk]
    calc a * (b * b) * a⁻¹ * (a * b * c * b) = a * (b * (b * (b * (c * (b * 1))))) := by group
      _ = a * (b * (b * (c * (b * (c * 1))))) := by rw [eb]
      _ = a * (b * (c * (b * (c * (c * 1))))) := by rw [eb]
      _ = a * b * c * b * (c * c) := by simp only [mul_one, mul_assoc]
  have hxk : k⁻¹ * x * k = y := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, hx, hy, hk]
    calc b * b * (a * b * c * b) = b * (b * (a * (b * (c * b)))) := by simp only [mul_assoc]
      _ = b * (a * (b * (a * (c * b)))) := by rw [ea]
      _ = a * (b * (a * (a * (c * b)))) := by rw [← ea]
      _ = a * b * c * (a * (a * b * a) * a⁻¹) := by
          simp only [mul_assoc, ca, mul_inv_cancel, mul_one]
      _ = a * b * c * (a * (b * a * b) * a⁻¹) := by rw [h]
      _ = a * b * c * (a * (b * (a * (b * a⁻¹)))) := by simp only [mul_assoc]
      _ = _ := by rw [ea]; simp only [mul_assoc]
  have hd : squareWindow a b = y⁻¹ * (x * y * x⁻¹ * y⁻¹) * y := by
    have hcomm := (commute_pair_twist h.symm).eq
    rw [hx, hy]
    unfold squareWindow
    calc a * a * (b * b) * (a * a)⁻¹ * (b * b)⁻¹ = (a * (b * b) * a⁻¹)⁻¹ *
          ((a * (b * b) * a) * (b * b) * ((a * a)⁻¹ * (b * b)⁻¹)) := by group
      _ = (a * (b * b) * a⁻¹)⁻¹ * ((b * b) * (a * (b * b) * a) * ((a * a)⁻¹ * (b * b)⁻¹)) := by
          rw [hcomm]
      _ = _ := by group
  obtain ⟨T, hT⟩ : ∃ T : G → G → G → G, T = fun u v w =>
      u * v * u⁻¹ * v⁻¹ * (v * w * v⁻¹) * (u * v * u⁻¹ * v⁻¹)⁻¹ * (v * w * v⁻¹)⁻¹ := ⟨_, rfl⟩
  have h1 : nestedWindow a b c y = T x y z := by
    rw [nestedWindow, ← hz, hd, hT]; group
  have conj : ∀ u v w, k⁻¹ * T u v w * k = T (k⁻¹ * u * k) (k⁻¹ * v * k) (k⁻¹ * w * k) :=
    fun u v w => by rw [hT]; group
  have hshift : ∀ q, nestedWindow a b c (k⁻¹ * q) = k⁻¹ * nestedWindow a b c q * k := fun q => by
    simp only [nestedWindow]; group
  rw [← hy, ← hk, mul_assoc k⁻¹ k⁻¹, hshift, hshift (k⁻¹ * y), hshift, h1, conj, hxk, hyk, hzk,
    conj, hxk, hyk, hzk, hT]
  group

end FiniteTypeFoundations
