/-
Cartan data are Lusztig's: an even symmetric form on the free abelian group of the index set.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cartan data as symmetric forms

Lusztig's Cartan datum on `I` is a symmetric integral form on the free abelian group `ℤ[I]` for
which `i · i` is one of `2, 4, 6, …` and `-2 (i · j) / (i · i)` is one of `0, 1, 2, …` for `i ≠ j`.
The library's `QuantumGroup.CartanDatum` is a Cartan matrix with its symmetrizers.

## Main results

* `Checks.CartanData.IsLusztigForm B`: the form `B` on `ℤ[I]` is a Cartan datum in Lusztig's sense.
* `Checks.CartanData.bijective_cartanForm`: every such form comes from exactly one `CartanDatum`,
  with `i · j = d i * a i j`.
-/

open Finsupp QuantumGroup

namespace Checks.CartanData

variable {I : Type*}

/-- The form `B` on the free abelian group of `I` is a Cartan datum in Lusztig's sense: it is
symmetric, `i · i` is a positive even number, and `-2 (i · j) / (i · i)` is a natural number for
`i ≠ j`. -/
structure IsLusztigForm (B : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ) : Prop where
  symm : ∀ x y, B x y = B y x
  even_pos : ∀ i, ∃ n : ℕ, 0 < n ∧ B (single i 1) (single i 1) = 2 * n
  quotient : ∀ i j, i ≠ j →
    ∃ n : ℕ, -2 * ((B (single i 1) (single j 1) : ℤ) : ℚ) / (B (single i 1) (single i 1) : ℤ) = n

/-- The bilinear form of a Cartan datum on the free abelian group of its index set. -/
noncomputable def cartanForm (C : CartanDatum I) : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  lift _ ℤ I fun i => lift _ ℤ I fun j => C.pairing i j

/-- The value of the form of a Cartan datum at two basis elements `i` and `j` is `i · j`. -/
theorem cartanForm_single (C : CartanDatum I) (i j : I) :
    cartanForm C (single i 1) (single j 1) = C.pairing i j := by
  simp [cartanForm]

/-- The form of a Cartan datum is a Cartan datum in Lusztig's sense. -/
theorem isLusztigForm_cartanForm (C : CartanDatum I) : IsLusztigForm (cartanForm C) where
  symm x y := by
    have h : cartanForm C = (cartanForm C).flip := by
      refine lhom_ext' fun i => LinearMap.ext_ring (lhom_ext' fun j => LinearMap.ext_ring ?_)
      simpa [cartanForm_single, CartanDatum.pairing] using C.symm i j
    exact LinearMap.congr_fun₂ h x y
  even_pos i := ⟨C.d i, C.d_pos i, by
    rw [cartanForm_single, CartanDatum.pairing, C.cartan_diag, mul_comm]⟩
  quotient i j hij := ⟨(-C.cartan i j).toNat, by
    have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    have h : (((-C.cartan i j).toNat : ℤ) : ℚ) = -(C.cartan i j : ℚ) := by
      rw [Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos i j hij)), Int.cast_neg]
    rw [← Int.cast_natCast, h, cartanForm_single, cartanForm_single, CartanDatum.pairing,
      CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp⟩

/-- **Cartan data are Lusztig's.**  Sending a Cartan matrix with its symmetrizers to the form
`i · j = d i * a i j` is a bijection onto the symmetric forms on `ℤ[I]` with `i · i` in
`{2, 4, 6, …}` and `-2 (i · j) / (i · i)` in `{0, 1, 2, …}` for `i ≠ j`. -/
theorem bijective_cartanForm :
    Function.Bijective fun C : CartanDatum I =>
      (⟨cartanForm C, isLusztigForm_cartanForm C⟩ :
        {B : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ // IsLusztigForm B}) := by
  refine ⟨fun C C' h => ?_, fun ⟨B, hB⟩ => ?_⟩
  · have hp : ∀ i j, (C.d i : ℤ) * C.cartan i j = C'.d i * C'.cartan i j := fun i j => by
      have := LinearMap.congr_fun₂ (congrArg Subtype.val h) (single i 1) (single j 1)
      simpa only [cartanForm_single, CartanDatum.pairing] using this
    have hd : ∀ i, C.d i = C'.d i := fun i => by
      have := hp i i
      rw [C.cartan_diag, C'.cartan_diag] at this
      omega
    obtain ⟨a, d, h₁, h₂, h₃, h₄⟩ := C
    obtain ⟨a', d', h₁', h₂', h₃', h₄'⟩ := C'
    obtain rfl : d = d' := funext hd
    obtain rfl : a = a' := Matrix.ext fun i j =>
      mul_left_cancel₀ (Int.natCast_ne_zero.2 (h₃ i).ne') (hp i j)
    rfl
  · choose d hd hdB using hB.even_pos
    have hq : ∀ i j, ∃ a : ℤ, (i = j → a = 2) ∧ (i ≠ j → a ≤ 0) ∧
        (d i : ℤ) * a = B (single i 1) (single j 1) := fun i j => by
      by_cases hij : i = j
      · subst hij
        exact ⟨2, fun _ => rfl, fun h => absurd rfl h, by rw [hdB, mul_comm]⟩
      · obtain ⟨n, hn⟩ := hB.quotient i j hij
        refine ⟨-n, fun h => absurd h hij, fun _ => neg_nonpos.2 (Int.natCast_nonneg n), ?_⟩
        have h0 : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hd i).ne'
        rw [hdB] at hn
        push_cast at hn
        rw [div_eq_iff (mul_ne_zero two_ne_zero h0)] at hn
        have : ((d i : ℤ) * -n : ℚ) = (B (single i 1) (single j 1) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast this
    choose a ha ha' haB using hq
    refine ⟨⟨Matrix.of a, d, fun i => ha i i rfl, fun i j => ha' i j, hd, fun i j => ?_⟩, ?_⟩
    · rw [Matrix.of_apply, Matrix.of_apply, haB, haB, hB.symm]
    · refine Subtype.ext (lhom_ext' fun i => LinearMap.ext_ring (lhom_ext' fun j =>
        LinearMap.ext_ring ?_))
      exact (cartanForm_single _ i j).trans (haB i j)

end Checks.CartanData
