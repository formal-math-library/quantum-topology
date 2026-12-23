/-
Signed triangle counts against a cycle commute with the differentials.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-!
# The chain map of signed triangle counts

Over a commutative ring let the signed count of the ends of the spaces of triangles of index one
vanish: a strip breaks off at the first vertex, at the middle one with the sign of reordering
`κ` of the first corner, or at the last one.  Then the triangle counts against a cycle at the
middle vertex are a chain map (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.chainMap_of_signed_entries`: the chain map.
-/

open Finsupp (single)

namespace FarFloer.Signs

variable {R A B C : Type*} [CommRing R] [Fintype A] [Fintype B] [Fintype C]

omit [Fintype C] in
/-- A linear map from finitely many generators is read off from its entries. -/
theorem apply_eq_sum_single (T : (A →₀ R) →ₗ[R] (C →₀ R)) (v : A →₀ R) (w : C) :
    T v w = ∑ x, v x * T (single x 1) w := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- **The signed chain map.**  If the signed ends vanish, the counts against a cycle at the middle
vertex commute with the differentials. -/
theorem chainMap_of_signed_entries (dA : (A →₀ R) →ₗ[R] (A →₀ R))
    (dB : (B →₀ R) →ₗ[R] (B →₀ R)) (dC : (C →₀ R) →ₗ[R] (C →₀ R)) (n : A → B → C → R)
    (κ : A → R)
    (h : ∀ x y w, (∑ x', dA (single x 1) x' * n x' y w) +
      κ x * (∑ y', dB (single y 1) y' * n x y' w) -
      ∑ w', n x y w' * dC (single w' 1) w = 0)
    {θ : B →₀ R} (hθ : dB θ = 0) (F : (A →₀ R) →ₗ[R] (C →₀ R))
    (hF : ∀ x w, F (single x 1) w = ∑ y, θ y * n x y w) :
    dC ∘ₗ F = F ∘ₗ dA := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun w => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [apply_eq_sum_single dC, apply_eq_sum_single F]
  simp only [hF]
  have hB : ∀ y', ∑ y, θ y * dB (single y 1) y' = 0 := fun y' => by
    rw [← apply_eq_sum_single dB, hθ, Finsupp.zero_apply]
  have hmid : ∑ y, θ y * (κ x * ∑ y', dB (single y 1) y' * n x y' w) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y' _ => ?_
    calc ∑ y, θ y * (κ x * (dB (single y 1) y' * n x y' w))
        = (∑ y, θ y * dB (single y 1) y') * (κ x * n x y' w) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := by rw [hB, zero_mul]
  have hsum : ∑ y, θ y * ((∑ x', dA (single x 1) x' * n x' y w) -
      ∑ w', n x y w' * dC (single w' 1) w) = 0 := by
    refine Eq.trans ?_ (neg_eq_zero.2 hmid)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination θ y * h x y w
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hsum
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset A))]
  have e1 : ∀ y x', dA (single x 1) x' * (θ y * n x' y w) =
      θ y * (dA (single x 1) x' * n x' y w) := fun _ _ => by ring
  have e2 : ∀ y w', θ y * n x y w' * dC (single w' 1) w =
      θ y * (n x y w' * dC (single w' 1) w) := fun _ _ => by ring
  simp only [e1, e2]
  exact (sub_eq_zero.1 hsum).symm

end FarFloer.Signs
