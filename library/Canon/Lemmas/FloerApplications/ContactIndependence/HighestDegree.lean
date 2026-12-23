/-
Chains of one degree in the levels below zero of a complex with few generators.
-/
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

/-!
# Chains of one degree

Give the pair `[x, i]`, `i ≤ 0`, the degree `M x + 2 i`.  If `M` is one at `x` and zero elsewhere,
then `[x, 0]` is the only pair of degree one and no pair has a higher degree.  If there are two
generators `x` and `y` and the boundary of `[x, i]` is `k [y, i]`, then the homogeneous cycles are
the multiples of the pairs `[y, i]`, and boundaries are divisible by `k`.

## Main results

* `FarFloer.TopGeneratorModel.exists_eq_single`: a chain of degree one is a multiple of `[x, 0]`.
* `FarFloer.TopGeneratorModel.eq_zero_of_degree`: a chain of higher degree is zero.
* `FarFloer.TopGeneratorModel.exists_eq_single_of_isCycle`: the cycles of one degree.
-/

open Set

namespace FarFloer.TopGeneratorModel

/-- The level zero. -/
abbrev levelZero : ↥(Iic (0 : ℤ)) := ⟨0, mem_Iic.2 le_rfl⟩

variable {G : Type*} {M : G → ℤ} {x y : G} {v : G × ↥(Iic (0 : ℤ)) →₀ ℤ}

/-- A chain of degree one is a multiple of `[x, 0]`. -/
theorem exists_eq_single (h1 : M x = 1) (h0 : ∀ y, y ≠ x → M y = 0)
    (hv : ∀ p ∈ v.support, M p.1 + 2 * (p.2 : ℤ) = 1) :
    ∃ r : ℤ, v = Finsupp.single (x, levelZero) r := by
  refine Finsupp.support_subset_singleton'.1 fun p hp => Finset.mem_singleton.2 ?_
  have h := hv p hp
  have hi : (p.2 : ℤ) ≤ 0 := p.2.2
  by_cases hx : p.1 = x
  · rw [hx, h1] at h
    exact Prod.ext hx (Subtype.ext (show (p.2 : ℤ) = 0 by omega))
  · rw [h0 _ hx] at h
    omega

/-- A chain of higher degree is zero. -/
theorem eq_zero_of_degree (h1 : M x = 1) (h0 : ∀ y, y ≠ x → M y = 0) {e : ℤ} (he : 1 < e)
    (hv : ∀ p ∈ v.support, M p.1 + 2 * (p.2 : ℤ) = e) : v = 0 := by
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_)
  have h := hv p hp
  have hi : (p.2 : ℤ) ≤ 0 := p.2.2
  by_cases hx : p.1 = x
  · rw [hx, h1] at h
    omega
  · rw [h0 _ hx] at h
    omega

section Boundary

variable (hG : ∀ w, w = x ∨ w = y) {k : ℤ}
  {δ : (G × ↥(Iic (0 : ℤ)) →₀ ℤ) →ₗ[ℤ] (G × ↥(Iic (0 : ℤ)) →₀ ℤ)}
  (h1 : ∀ i r, δ (Finsupp.single (x, i) r) = Finsupp.single (y, i) (r * k))
  (h2 : ∀ i r, δ (Finsupp.single (y, i) r) = 0)

include hG h1 h2

/-- The coefficient of a boundary at `[y, i]`. -/
theorem boundary_apply (hxy : x ≠ y) (v : G × ↥(Iic (0 : ℤ)) →₀ ℤ) (i : ↥(Iic (0 : ℤ))) :
    δ v (y, i) = v (x, i) * k := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg, add_mul]
  | single p r =>
    obtain ⟨w, j⟩ := p
    rcases hG w with rfl | rfl
    · rw [h1, Finsupp.single_apply, Finsupp.single_apply]
      by_cases e : j = i <;> simp [e]
    · rw [h2, Finsupp.single_apply, if_neg fun h => hxy (congrArg Prod.fst h).symm]
      simp

/-- A cycle of one degree is a multiple of some `[y, i]`. -/
theorem exists_eq_single_of_isCycle (hxy : x ≠ y) (hk : k ≠ 0) (hv : δ v = 0) {e : ℤ}
    (hM : ∀ p ∈ v.support, M p.1 + 2 * (p.2 : ℤ) = e) : ∃ i r, v = Finsupp.single (y, i) r := by
  have hsecond : ∀ p ∈ v.support, p.1 = y := fun p hp => by
    refine (hG p.1).resolve_left fun h => Finsupp.mem_support_iff.1 hp ?_
    have h' := boundary_apply hG h1 h2 hxy v p.2
    rw [hv, Finsupp.zero_apply, ← h] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_right hk
  rcases v.support.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · exact ⟨levelZero, 0, by rw [Finsupp.support_eq_empty.1 h0, Finsupp.single_zero]⟩
  · refine ⟨p.2, Finsupp.support_subset_singleton'.1 fun q hq => Finset.mem_singleton.2 ?_⟩
    have e1 := hM p hp
    have e2 := hM q hq
    rw [hsecond p hp] at e1
    rw [hsecond q hq] at e2
    exact Prod.ext (hsecond q hq) (Subtype.ext (show (q.2 : ℤ) = p.2 by omega))

end Boundary

end FarFloer.TopGeneratorModel
