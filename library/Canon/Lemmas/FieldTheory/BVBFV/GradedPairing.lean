/-
Pairings of degree `-1` on two families of spaces from pairings between their members.
-/
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pairings of two shifted families

For families `A` and `B` indexed by natural numbers let the part of degree `g` be the product of
the `A p`, `p = 1 - g`, and the `B q`, `q = d - g`.  Bilinear maps `B q → A p → ℝ` that vanish
unless `p + q = d + 2` give a pairing of degree `-1` on the parts, symmetric or antisymmetric.
-/

noncomputable section

namespace BVBFV

variable {A B : ℕ → Type*} [∀ p, AddCommGroup (A p)] [∀ p, Module ℝ (A p)]
  [∀ q, AddCommGroup (B q)] [∀ q, Module ℝ (B q)]

variable (A B) in
/-- The part of degree `g` of the two families shifted by `1` and by `d`. -/
abbrev ShiftedPart (d g : ℤ) : Type _ :=
  ((k : {k : ℕ // (k : ℤ) = 1 - g}) → A k.1) × ((k : {k : ℕ // (k : ℤ) = d - g}) → B k.1)

/-- The pairing of the second family with the first between two degrees. -/
def crossPairing (d : ℤ) (c : ∀ p q, B q →ₗ[ℝ] A p →ₗ[ℝ] ℝ) (g h : ℤ) :
    ShiftedPart A B d g →ₗ[ℝ] ShiftedPart A B d h →ₗ[ℝ] ℝ :=
  if hq : 0 ≤ d - g then
    if hp : 0 ≤ 1 - h then
      ((c (1 - h).toNat (d - g).toNat) ∘ₗ
        (LinearMap.proj (R := ℝ) (φ := fun k : {k : ℕ // (k : ℤ) = d - g} => B k.1)
          ⟨(d - g).toNat, Int.toNat_of_nonneg hq⟩ ∘ₗ LinearMap.snd ℝ _ _)).compl₂
        (LinearMap.proj (R := ℝ) (φ := fun k : {k : ℕ // (k : ℤ) = 1 - h} => A k.1)
          ⟨(1 - h).toNat, Int.toNat_of_nonneg hp⟩ ∘ₗ LinearMap.fst ℝ _ _)
    else 0
  else 0

/-- The pairing between two degrees at given indices. -/
theorem crossPairing_apply (d : ℤ) (c : ∀ p q, B q →ₗ[ℝ] A p →ₗ[ℝ] ℝ) {g h : ℤ} {p q : ℕ}
    (hq : (q : ℤ) = d - g) (hp : (p : ℤ) = 1 - h) (v : ShiftedPart A B d g)
    (w : ShiftedPart A B d h) :
    crossPairing d c g h v w = c p q (v.2 ⟨q, hq⟩) (w.1 ⟨p, hp⟩) := by
  obtain rfl : q = (d - g).toNat := by omega
  obtain rfl : p = (1 - h).toNat := by omega
  rw [crossPairing, dif_pos (by omega), dif_pos (by omega)]
  rfl

/-- The pairing between two degrees vanishes on a vector without second component. -/
theorem crossPairing_eq_zero (d : ℤ) (c : ∀ p q, B q →ₗ[ℝ] A p →ₗ[ℝ] ℝ) {g h : ℤ}
    (v : ShiftedPart A B d g) (w : ShiftedPart A B d h) (hv : v.2 = 0 ∨ w.1 = 0) :
    crossPairing d c g h v w = 0 := by
  by_cases hq : 0 ≤ d - g
  · by_cases hp : 0 ≤ 1 - h
    · rw [crossPairing_apply d c (Int.toNat_of_nonneg hq) (Int.toNat_of_nonneg hp)]
      rcases hv with hv | hv <;> simp [hv]
    · rw [crossPairing, dif_pos hq, dif_neg hp]; rfl
  · rw [crossPairing, dif_neg hq]; rfl

/-- **Pairings between the two families give a pairing of degree `-1` with a given symmetry.** -/
theorem exists_shiftedPairing (d : ℤ) (c : ∀ p q, B q →ₗ[ℝ] A p →ₗ[ℝ] ℝ)
    (hc : ∀ p q : ℕ, (p : ℤ) + q ≠ d + 2 → c p q = 0) (ε : ℝ) (hε : ε * ε = 1) :
    ∃ b : ∀ g h, ShiftedPart A B d g →ₗ[ℝ] ShiftedPart A B d h →ₗ[ℝ] ℝ,
      (∀ g h v w, b g h v w = ε * b h g w v) ∧ (∀ g h, g + h ≠ -1 → b g h = 0) ∧
      (∀ g h v w, v.2 = 0 → w.2 = 0 → b g h v w = 0) ∧
      (∀ g h v w, v.1 = 0 → w.1 = 0 → b g h v w = 0) ∧
      ∀ (p q : ℕ) (hp : (p : ℤ) = 1 - (1 - p)) (hq : (q : ℤ) = d - (d - q)) v w,
        v.1 = 0 → w.2 = 0 → b (d - q) (1 - p) v w = c p q (v.2 ⟨q, hq⟩) (w.1 ⟨p, hp⟩) := by
  refine ⟨fun g h => if g + h = -1 then crossPairing d c g h + ε • (crossPairing d c h g).flip else 0,
    fun g h v w => ?_, fun g h hgh => if_neg hgh, fun g h v w hv hw => ?_,
    fun g h v w hv hw => ?_, fun p q hp hq v w hv hw => ?_⟩
  · by_cases hgh : g + h = -1
    · simp only [hgh, show h + g = -1 by omega, ↓reduceIte, LinearMap.add_apply,
        LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination (-(crossPairing d c g h v w)) * hε
    · simp [hgh, show h + g ≠ -1 by omega]
  · by_cases hgh : g + h = -1
    · simp [hgh, crossPairing_eq_zero d c v w (Or.inl hv), crossPairing_eq_zero d c w v (Or.inl hw)]
    · simp [hgh]
  · by_cases hgh : g + h = -1
    · simp [hgh, crossPairing_eq_zero d c v w (Or.inr hw), crossPairing_eq_zero d c w v (Or.inr hv)]
    · simp [hgh]
  · by_cases hgh : d - (q : ℤ) + (1 - p) = -1
    · simp only [hgh, ↓reduceIte, LinearMap.add_apply, LinearMap.flip_apply,
        LinearMap.smul_apply, crossPairing_eq_zero d c w v (Or.inl hw), smul_zero, add_zero, crossPairing_apply d c hq hp]
    · simp [hgh, hc p q (by omega)]

end BVBFV

end
