import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Bounded torsion and the Koszul pro-system of one element

For an element `f` of a Noetherian ring the elements killed by a power of `f` are killed by one
power `f ^ c`. Hence for `n + c ≤ m` multiplication by `f ^ (m - n)` descends to a linear map
`φ` from the ideal of `f ^ m` to the ring with `f ^ n * φ = id`: the map of quasi-ideals through
which the transition map from the derived quotient by `f ^ m` to that by `f ^ n` factors through
the ordinary quotient by `f ^ m`. For several generators one adds one element at a time, the two
filtrations being cofinal by `Ideal.sup_span_pow_le`.

## Main results

* `IsNoetherianRing.exists_pow_mul_eq_zero_bound`: the bound on the torsion.
* `IsNoetherianRing.exists_section_span_pow`: the map of quasi-ideals.
* `Ideal.sup_span_pow_le`, `Ideal.pow_sup_span_pow_le`: cofinality of the filtrations.
-/

variable {Q : Type*} [CommRing Q]

/-- In a Noetherian ring the elements killed by some power of `f` are killed by a fixed power. -/
theorem IsNoetherianRing.exists_pow_mul_eq_zero_bound [IsNoetherianRing Q] (f : Q) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : Q), f ^ n * x = 0 → f ^ c * x = 0 := by
  let T : ℕ →o Ideal Q :=
    ⟨fun n => LinearMap.ker (LinearMap.mulLeft Q (f ^ n)), fun n m hnm x hx => by
      simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hx ⊢
      rw [← Nat.sub_add_cancel hnm, pow_add, mul_assoc, hx, mul_zero]⟩
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance T
  refine ⟨c, fun n x hx => ?_⟩
  rcases le_total c n with h | h
  · have hx' : x ∈ T n := hx
    rw [← hc n h] at hx'
    exact hx'
  · exact T.monotone h (show x ∈ T n from hx)

/-- For `n + c ≤ m` there is a linear map on the ideal of `f ^ m` that sends `f ^ m * a` to
`f ^ (m - n) * a`, so that multiplying it by `f ^ n` gives the identity. -/
theorem IsNoetherianRing.exists_section_span_pow [IsNoetherianRing Q] (f : Q) :
    ∃ c : ℕ, ∀ n m : ℕ, n + c ≤ m →
      ∃ φ : Ideal.span {f ^ m} →ₗ[Q] Q,
        (∀ y, f ^ n * φ y = y) ∧
          ∀ a : Q, φ ⟨f ^ m * a, Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)⟩ =
            f ^ (m - n) * a := by
  obtain ⟨c, hc⟩ := exists_pow_mul_eq_zero_bound f
  refine ⟨c, fun n m hnm => ?_⟩
  have key : ∀ a b : Q, f ^ m * a = f ^ m * b → f ^ (m - n) * a = f ^ (m - n) * b := by
    intro a b h
    have hz : f ^ c * (a - b) = 0 := hc m _ (by rw [mul_sub, h, sub_self])
    rw [← sub_eq_zero, ← mul_sub, ← Nat.sub_add_cancel (show c ≤ m - n by omega), pow_add,
      mul_assoc, hz, mul_zero]
  have hex : ∀ y : Ideal.span {f ^ m}, ∃ a : Q, (y : Q) = f ^ m * a := fun y =>
    Ideal.mem_span_singleton.mp y.2
  choose a ha using hex
  refine ⟨{ toFun := fun y => f ^ (m - n) * a y, map_add' := fun y z => ?_,
            map_smul' := fun r y => ?_ }, fun y => ?_, fun b => ?_⟩
  · rw [← mul_add]
    exact key _ _ (by rw [mul_add, ← ha, ← ha, ← ha]; rfl)
  · simp only [RingHom.id_apply, smul_eq_mul, mul_left_comm r (f ^ (m - n))]
    exact key _ _ (by rw [← ha, mul_left_comm, ← ha]; rfl)
  · change f ^ n * (f ^ (m - n) * a y) = y
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (show n ≤ m by omega), ← ha]
  · exact key _ _ (ha _).symm

namespace Ideal

/-- A high power of `J + (f)` lies in `J ^ n + (f ^ m)`. -/
theorem sup_span_pow_le (J : Ideal Q) (f : Q) (n m : ℕ) :
    (J ⊔ span {f}) ^ (n + m) ≤ J ^ n ⊔ span {f ^ m} :=
  sup_pow_add_le_pow_sup_pow.trans (sup_le_sup le_rfl (span_singleton_pow f m).le)

/-- `J ^ n + (f ^ n)` lies in the `n`th power of `J + (f)`. -/
theorem pow_sup_span_pow_le (J : Ideal Q) (f : Q) (n : ℕ) :
    J ^ n ⊔ span {f ^ n} ≤ (J ⊔ span {f}) ^ n :=
  sup_le (pow_right_mono le_sup_left n)
    ((span_singleton_pow f n).ge.trans (pow_right_mono le_sup_right n))

end Ideal
