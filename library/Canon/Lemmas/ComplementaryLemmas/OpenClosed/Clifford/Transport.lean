/-
Functions on tuples of bits which are determined, up to a factor, by how signed shifts act on them.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Signed shifts

A signed shift acts on the functions on an abelian group by `K ↦ (z ↦ ± K (z + v))`. Let the signed
shifts `D s` and `A s`, for `s` in a finite set, anticommute. For a permutation `π` of this set the
functions `K` with `D s K = A (π s) K` for all `s` are the multiples of one function, if this is
true for the identity: the operator `D s - D t` carries the functions for `π` to those for `π * swap
s t`.

These functions are the amplitudes of an open-closed field theory whose open strings have the states
of a Clifford algebra with one generator.

## Main definitions and results

* `ComplementaryLemmas.Clifford.shift`: the signed shifts.
* `ComplementaryLemmas.Clifford.exists_transported`: the function for a permutation.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Clifford

/-- The sign `(-1)^a`. -/
def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := if_pos rfl

@[simp] theorem sgn_one : sgn 1 = -1 := if_neg one_ne_zero

theorem eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl <;>
    simp [add_self]

theorem prod_sgn {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, sgn (f i) = sgn (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, sgn_add, ih]

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, add_self, sgn_zero]

section Shift

variable {G : Type*} [AddCommGroup G]

/-- The signed shift by `v` with the signs `φ`. -/
def shift (v : G) (φ : G → ZMod 2) : Module.End ℂ (G → ℂ) where
  toFun K z := sgn (φ z) * K (z + v)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem shift_apply (v : G) (φ : G → ZMod 2) (K : G → ℂ) (z : G) :
    shift v φ K z = sgn (φ z) * K (z + v) :=
  rfl

/-- Two signed shifts commute up to a sign. -/
theorem shift_mul_shift {v w : G} {φ ψ : G → ZMod 2} {c : ZMod 2}
    (h : ∀ z, φ z + ψ (z + v) = c + (ψ z + φ (z + w))) :
    shift v φ * shift w ψ = sgn c • (shift w ψ * shift v φ) := by
  refine LinearMap.ext fun K => funext fun z => ?_
  change sgn (φ z) * (sgn (ψ (z + v)) * K (z + v + w)) =
    sgn c * (sgn (ψ z) * (sgn (φ (z + w)) * K (z + w + v)))
  rw [← mul_assoc, ← sgn_add, h z, sgn_add, sgn_add, add_right_comm]
  ring

/-- The square of a signed shift by an element of order two is a sign. -/
theorem shift_mul_self {v : G} {φ : G → ZMod 2} {c : ZMod 2} (hv : v + v = 0)
    (h : ∀ z, φ z + φ (z + v) = c) : shift v φ * shift v φ = sgn c • 1 := by
  refine LinearMap.ext fun K => funext fun z => ?_
  change sgn (φ z) * (sgn (φ (z + v)) * K (z + v + v)) = sgn c * K z
  rw [← mul_assoc, ← sgn_add, h z, add_assoc, hv, add_zero]

theorem sgn_eq_neg {a b : ZMod 2} (h : a ≠ b) : sgn a = -sgn b := by
  rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl <;>
    simp at h ⊢

theorem sgn_ne_zero (a : ZMod 2) : sgn a ≠ 0 := fun h => by
  have := sgn_mul_self a
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- Two signed shifts by an element of order two agree on a function when it vanishes wherever the
signs differ. -/
theorem shift_eq_shift_iff {v : G} {φ ψ : G → ZMod 2} (hv : v + v = 0) {K : G → ℂ} :
    shift v φ K = shift v ψ K ↔ ∀ z, φ (z + v) ≠ ψ (z + v) → K z = 0 := by
  have e : ∀ z : G, z + v + v = z := fun z => by rw [add_assoc, hv, add_zero]
  refine ⟨fun h z hz => ?_, fun h => funext fun z => ?_⟩
  · have h1 := congrFun h (z + v)
    rw [shift_apply, shift_apply, e, sgn_eq_neg hz, neg_mul] at h1
    exact (mul_eq_zero.1 (self_eq_neg.1 h1.symm)).resolve_left (sgn_ne_zero _)
  · rw [shift_apply, shift_apply]
    by_cases hz : φ z = ψ z
    · rw [hz]
    · rw [h (z + v) (by rwa [e]), mul_zero, mul_zero]

/-- A signed shift keeps the sums of products. -/
theorem sum_shift_mul [Fintype G] (v : G) (φ : G → ZMod 2) (K K' : G → ℂ) :
    ∑ z, shift v φ K z * shift v φ K' z = ∑ z, K z * K' z := by
  rw [← Equiv.sum_comp (Equiv.addRight v) fun z => K z * K' z]
  refine sum_congr rfl fun z _ => ?_
  rw [shift_apply, shift_apply, Equiv.coe_addRight, mul_mul_mul_comm, sgn_mul_self, one_mul]

end Shift

section Swap

variable {G : Type*} {T : Type*} [Fintype T] [DecidableEq T] {D A : T → Module.End ℂ (G → ℂ)}

omit [Fintype T] in
/-- The difference of two of the operators carries the functions for `π` to those for
`π * swap s t`. -/
theorem transported_sub (hD2 : ∀ s, D s * D s = 1) (hDD : ∀ s t, s ≠ t → D s * D t = -(D t * D s))
    (hDA : ∀ s t, D s * A t = -(A t * D s)) {π : Equiv.Perm T} {K : G → ℂ}
    (hK : ∀ s, D s K = A (π s) K) {s t : T} (hst : s ≠ t) (r : T) :
    D r ((D s - D t) K) = A ((π * Equiv.swap s t) r) ((D s - D t) K) := by
  have e2 : ∀ s (K : G → ℂ), D s (D s K) = K := fun s K => LinearMap.congr_fun (hD2 s) K
  have eD : ∀ {s t}, s ≠ t → ∀ K : G → ℂ, D s (D t K) = -D t (D s K) := fun h K =>
    LinearMap.congr_fun (hDD _ _ h) K
  have eA : ∀ s t (K : G → ℂ), A t (D s K) = -D s (A t K) := fun s t K => by
    have := LinearMap.congr_fun (hDA s t) K
    change D s (A t K) = -A t (D s K) at this
    rw [this, neg_neg]
  rw [Equiv.Perm.mul_apply, LinearMap.sub_apply, map_sub, map_sub, eA, eA]
  by_cases hrs : r = s
  · subst hrs
    rw [Equiv.swap_apply_left, ← hK, e2, e2, eD hst]
    abel
  · by_cases hrt : r = t
    · subst hrt
      rw [Equiv.swap_apply_right, ← hK, e2, e2, eD hst.symm]
      abel
    · rw [Equiv.swap_apply_of_ne_of_ne hrs hrt, ← hK, eD hrs, eD hrt]

/-- **The function for a permutation.** If the functions for the identity are the multiples of one
function of norm `N`, the functions for `π` are, too, and the sign under an operator which
anticommutes with all `D s` is multiplied by the sign of `π`. -/
theorem exists_transported [Fintype G] (hD2 : ∀ s, D s * D s = 1)
    (hDD : ∀ s t, s ≠ t → D s * D t = -(D t * D s)) (hDA : ∀ s t, D s * A t = -(A t * D s))
    (hB : ∀ s (K K' : G → ℂ), ∑ z, D s K z * D s K' z = ∑ z, K z * K' z)
    {P : Module.End ℂ (G → ℂ)} (hP : ∀ s, P * D s = -(D s * P)) {N ε : ℂ}
    (h1 : ∃ K : G → ℂ, (∀ s, D s K = A s K) ∧ ∑ z, K z * K z = N ∧ P K = ε • K ∧
      ∀ K' : G → ℂ, (∀ s, D s K' = A s K') → ∃ c : ℂ, K' = c • K) (π : Equiv.Perm T) :
    ∃ K : G → ℂ, (∀ s, D s K = A (π s) K) ∧ ∑ z, K z * K z = N ∧
      P K = (ε * (Equiv.Perm.sign π : ℤ)) • K ∧
      ∀ K' : G → ℂ, (∀ s, D s K' = A (π s) K') → ∃ c : ℂ, K' = c • K := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simpa using h1
  | mul_swap π s t hst ih =>
    obtain ⟨K, hK, hN, hPK, huniq⟩ := ih
    have e2 : ∀ s (K : G → ℂ), D s (D s K) = K := fun s K => LinearMap.congr_fun (hD2 s) K
    have eD : ∀ K : G → ℂ, D s (D t K) = -D t (D s K) := fun K =>
      LinearMap.congr_fun (hDD _ _ hst) K
    -- the square of the difference is two
    have hsq : ∀ K : G → ℂ, (D s - D t) ((D s - D t) K) = (2 : ℂ) • K := fun K => by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, e2, e2, eD, two_smul]
      abel
    obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = 2 := ⟨(Real.sqrt 2 : ℝ), by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      norm_num at hr
    have hsub := fun {ρ : Equiv.Perm T} {K : G → ℂ} (h : ∀ s, D s K = A (ρ s) K) r =>
      transported_sub hD2 hDD hDA h hst r
    refine ⟨r⁻¹ • (D s - D t) K, fun q => ?_, ?_, ?_, fun K' hK' => ?_⟩
    · rw [map_smul, map_smul, hsub hK]
    · -- the two terms are orthogonal
      have hort : ∑ z, D s K z * D t K z = 0 := by
        have h2 : ∑ z, D s K z * D t K z = -∑ z, D s K z * D t K z := by
          calc ∑ z, D s K z * D t K z = ∑ z, D s (D s K) z * D s (D t K) z := (hB _ _ _).symm
            _ = -∑ z, K z * D t (D s K) z := by
              rw [e2, eD, ← sum_neg_distrib]
              exact sum_congr rfl fun z _ => by rw [Pi.neg_apply, mul_neg]
            _ = -∑ z, D t K z * D t (D t (D s K)) z := by rw [hB]
            _ = -∑ z, D s K z * D t K z := by
              rw [e2]
              exact congrArg Neg.neg (sum_congr rfl fun z _ => mul_comm _ _)
        exact self_eq_neg.1 h2
      have h3 : ∀ z, (r⁻¹ • (D s - D t) K) z * (r⁻¹ • (D s - D t) K) z =
          (r * r)⁻¹ * (D s K z * D s K z + D t K z * D t K z - 2 * (D s K z * D t K z)) :=
        fun z => by
          rw [Pi.smul_apply, LinearMap.sub_apply, Pi.sub_apply, smul_eq_mul, mul_inv]
          ring
      rw [sum_congr rfl fun z _ => h3 z, ← mul_sum, sum_sub_distrib, sum_add_distrib, hB, hB, hN,
        ← mul_sum, hort, hr]
      ring
    · have hPD : ∀ q, P (D q K) = -D q (P K) := fun q => LinearMap.congr_fun (hP q) K
      rw [map_smul, LinearMap.sub_apply, map_sub, hPD, hPD, hPK, map_smul, map_smul,
        Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hst]
      push_cast
      rw [smul_comm _ r⁻¹]
      congr 1
      rw [mul_neg_one, mul_neg, neg_smul, smul_sub]
      abel
    · have h4 := huniq ((D s - D t) K') fun q => by
        rw [hsub hK' q, mul_assoc, Equiv.swap_mul_self, mul_one]
      obtain ⟨c, hc⟩ := h4
      refine ⟨2⁻¹ * c * r, ?_⟩
      have h5 := hsq K'
      rw [hc, map_smul] at h5
      rw [smul_smul, mul_assoc, mul_assoc, mul_inv_cancel₀ hr0, mul_one, mul_smul, h5, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]

end Swap

end ComplementaryLemmas.Clifford
