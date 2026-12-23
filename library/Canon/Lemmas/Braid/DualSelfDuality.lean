/-
The complement on the dual simple elements reverses the prefix order.
-/
import Canon.Lemmas.Braid.DualSimplesBands

/-!
# Self-duality of the dual simple elements

In a simple product `c * q` of simple elements the right factor is a prefix too. So the
complement `x ↦ x⁻¹ * δ` reverses the prefix order of the simple elements, on any number of
strands, and the interval between `1` and `δ` is self-dual.

## Main results

* `Braid.DualSimples.le_mul_of_mem_simples`: the right factor of a simple product is a prefix.
* `Braid.DualSimples.complement_le_iff`: the complement reverses the order.
-/

open Equiv

namespace Braid.DualSimples

open BraidGroup

variable {n : ℕ}

/-- If `c * band i j` is simple, the band generator is a prefix of it. -/
theorem band_le_mul_band {c : BraidGroup n} {i j : Fin n} (hc : c ∈ bandSubmonoid n)
    (h : c * band i j ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    dualPrefixLE (band i j) (c * band i j) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [band_self, mul_one]
    exact one_le_iff.2 hc
  have hc' := mem_simples_of_le h (one_le_iff.2 hc) (by
    rw [dualPrefixLE, inv_mul_cancel_left]
    exact band_mem_bandSubmonoid i j)
  refine (band_le_iff_sameCycle h i j).2 ?_
  rw [map_mul, toPerm_band]
  exact (Perm.sameCycle_mul_swap_iff_of_not_sameCycle
    (not_sameCycle_of_mul_band hij hc' h) i j).2
    (Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩))

/-- The right factor of a simple product of simple elements is a prefix of it. -/
theorem le_mul_of_mem_simples {c q : BraidGroup n} (hc : c ∈ bandSubmonoid n)
    (hq : q ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (h : c * q ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    dualPrefixLE q (c * q) := by
  refine (dualPrefixLE_iff_setoid_le hq h).2 fun i j hij => ?_
  have hb : dualPrefixLE (band i j) q := (band_le_iff_sameCycle hq i j).2 hij
  have hle : dualPrefixLE (c * band i j) (c * q) := by
    rwa [dualPrefixLE, show (c * band i j)⁻¹ * (c * q) = (band i j)⁻¹ * q by group]
  exact sameCycle_of_band_le h (dualPrefixLE_trans (band_le_mul_band hc (mem_simples_of_le h
    (one_le_iff.2 (mul_mem hc (band_mem_bandSubmonoid i j))) hle)) hle)

/-- The complement of a simple element is simple. -/
theorem complement_mem_simples {x : BraidGroup n}
    (hx : x ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    x⁻¹ * dualGarside n ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  inv_mul_mem_simples (dual_dualGarside_mem_simples n) (one_le_iff.2 hx.1) (mem_simples_iff.1 hx).2
    (dualPrefixLE_refl _)

/-- The complement reverses a prefix relation. -/
theorem complement_le_of_le {x y : BraidGroup n}
    (hx : x ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hy : y ∈ Garside.simples (bandGenerators n) (dualGarside n)) (h : dualPrefixLE x y) :
    dualPrefixLE (y⁻¹ * dualGarside n) (x⁻¹ * dualGarside n) := by
  have e : x⁻¹ * dualGarside n = x⁻¹ * y * (y⁻¹ * dualGarside n) := by group
  rw [e]
  exact le_mul_of_mem_simples h (complement_mem_simples hy) (e ▸ complement_mem_simples hx)

/-- **Self-duality.** On any number of strands the complement reverses the prefix order of the
simple elements. -/
theorem complement_le_iff {x y : BraidGroup n}
    (hx : x ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hy : y ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    dualPrefixLE (y⁻¹ * dualGarside n) (x⁻¹ * dualGarside n) ↔ dualPrefixLE x y := by
  refine ⟨fun h => ?_, complement_le_of_le hx hy⟩
  have h' := DualGarside.dualGarside_conj_mem
    (complement_le_of_le (complement_mem_simples hy) (complement_mem_simples hx) h)
  unfold dualPrefixLE
  convert h' using 1
  group

end Braid.DualSimples
