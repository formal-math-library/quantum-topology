import Canon.Lemmas.ComplementaryLemmas.SpinField.Binomial
import Canon.Lemmas.ComplementaryLemmas.SpinField.Combination

/-!
# Ramond modes seen from a branch point

Let `ψ_k` be the modes of a fermion with a branch cut from `0` to `∞`. With `t = z / w` the
expansions of `t ^ (-j) (1 - t) ^ (1 / 2) ψ(w)` around infinity are series of the `ψ_k`, whose
anticommutators and commutators with the Virasoro modes are computed here.
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open HahnSeries

variable {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]

/-- The constant term of `t ^ (-j) (1 - t) ^ (1 / 2) ψ`. -/
def twisted (ψ : ℤ → Module.End F V) (j : ℤ) : Module.End F (HahnSeries ℤ V) :=
  act (modes ψ (single (-j) 1 * oneSub F (1 / 2)))

variable {ψ : ℤ → Module.End F V}

/-- The anticommutators of the twisted modes. -/
theorem twisted_mul_add_swap
    (hψ : ∀ j k, ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0) (i j : ℤ) :
    twisted ψ i * twisted ψ j + twisted ψ j * twisted ψ i =
      algebraMap F _ ((if i + j = 0 then 1 else 0) - if i + j = 1 then 1 else 0) := by
  have h : single (-i) (1 : F) * oneSub F (1 / 2) * (single (-j) 1 * oneSub F (1 / 2)) =
      single (-i + -j) 1 * (1 - single 1 1) := by
    rw [← oneSub_one, show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, oneSub_add,
      mul_mul_mul_comm, single_mul_single, mul_one]
    norm_num
  have h1 : ∀ x : F, (single 0 (x • 1) : HahnSeries ℤ (Module.End F V)) = algebraMap F _ x :=
    fun x => by rw [algebraMap_apply, Algebra.algebraMap_eq_smul_one]; rfl
  have h2 := congrArg act (modes_mul_add_swap hψ (single (-i) 1 * oneSub F (1 / 2))
    (single (-j) 1 * oneSub F (1 / 2)))
  rw [map_add, map_mul act, map_mul act, h1, AlgHom.commutes, h] at h2
  refine h2.trans (congrArg _ ?_)
  rw [coeff_single_mul, one_mul, coeff_sub, coeff_one, coeff_single]
  split_ifs <;> first | rfl | omega

/-- The Virasoro mode `L_m` minus the vector field `z ^ (m + 1) ∂/∂z + h (m + 1) z ^ m`, divided by
`z ^ m`. -/
def vir (L : ℤ → Module.End F V) (h : F) (m : ℤ) : Module.End F (HahnSeries ℤ V) :=
  act (single (-m) (L m)) - euler F - algebraMap F _ (h * (m + 1))

variable {L : ℤ → Module.End F V} {h : F}

omit [CharZero F] in
/-- The coefficients of `vir`. -/
theorem coeff_vir (m : ℤ) (u : HahnSeries ℤ V) (k : ℤ) :
    (vir L h m u).coeff k = L m (u.coeff (k + m)) - ((k : F) + h * (m + 1)) • u.coeff k := by
  have h1 : vir L h m u = act (single (-m) (L m)) u - euler F u - (h * (m + 1)) • u := rfl
  rw [h1, coeff_sub, coeff_sub, coeff_act_single, sub_neg_eq_add, coeff_euler, coeff_smul]
  module

/-- The commutator with a series of modes. -/
theorem vir_act_modes (hL : ∀ m k, L m * ψ k - ψ k * L m = -((m : F) / 2 + k) • ψ (m + k)) (m : ℤ)
    (f : HahnSeries ℤ F) (u : HahnSeries ℤ V) :
    vir L h m (act (modes ψ f) u) = act (modes ψ f) (vir L h m u) +
      act (modes ψ (single (-m) 1 * (euler F f - ((m : F) / 2) • f) - euler F f)) u := by
  have h1 : ∀ u, vir L h m u = act (single (-m) (L m)) u - euler F u - (h * (m + 1)) • u :=
    fun _ => rfl
  have h2 : euler F (modes ψ f) = modes ψ (euler F f) := by
    ext1; funext j
    simp [mul_smul]
  have h3 : single (-m) (L m) * modes ψ f = modes ψ f * single (-m) (L m) +
      modes ψ (single (-m) 1 * (euler F f - ((m : F) / 2) • f)) := by
    ext1; funext j
    have h := hL m (-(j + m))
    rw [sub_eq_iff_eq_add, show m + -(j + m) = -j by ring] at h
    rw [coeff_single_mul, coeff_add, coeff_mul_single, coeff_modes, coeff_modes, sub_neg_eq_add,
      coeff_single_mul, sub_neg_eq_add, coeff_sub, coeff_euler, coeff_smul, mul_smul_comm, h,
      smul_mul_assoc, one_mul]
    push_cast
    simp only [smul_eq_mul]
    module
  rw [h1, h1, euler_act, h2, map_sub (modes ψ), map_sub act, ← Module.End.mul_apply, ← map_mul act,
    h3]
  simp only [map_add, map_sub, map_mul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply]
  abel

/-- The coefficients of the series of a twisted mode. -/
theorem coeff_single_mul_oneSub (j i : ℤ) (r : ℚ) :
    (single (-j) (1 : F) * oneSub F r).coeff i = (oneSub F r).coeff (i + j) := by
  rw [coeff_single_mul, one_mul, sub_neg_eq_add]

/-- The lowest coefficients of a twisted mode on a series. -/
theorem coeff_twisted_of_le {u : HahnSeries ℤ V} {l : ℤ} (hu : ∀ i < l, u.coeff i = 0) {j k : ℤ}
    (hk : k ≤ l - j) : (twisted ψ j u).coeff k = if k = l - j then ψ j (u.coeff l) else 0 := by
  have h : ∀ i, i ≠ -j →
      (modes ψ (single (-j) 1 * oneSub F (1 / 2))).coeff i (u.coeff (k - i)) = 0 := fun i hi => by
    rw [coeff_modes, coeff_single_mul_oneSub]
    rcases lt_or_ge (i + j) 0 with h | h
    · rw [coeff_oneSub_of_neg _ h, zero_smul, LinearMap.zero_apply]
    · rw [hu (k - i) (by omega), map_zero]
  rw [twisted, coeff_act, finsum_eq_single _ (-j) h, coeff_modes, coeff_single_mul_oneSub]
  have h0 : (oneSub F (1 / 2)).coeff 0 = 1 := by
    simpa using coeff_oneSub_natCast (F := F) (1 / 2) 0
  rw [neg_add_cancel, h0, one_smul, neg_neg, sub_neg_eq_add]
  split_ifs with h
  · rw [h, sub_add_cancel]
  · rw [hu _ (by omega), map_zero]

section Commutator

variable (hL : ∀ m k, L m * ψ k - ψ k * L m = -((m : F) / 2 + k) • ψ (m + k))

include hL in
/-- Commutators of the twisted modes with `vir`, from an identity between series. -/
theorem vir_twisted {α γ δ : F} {m p : ℤ}
    (H : ∀ j i : ℤ, ((i : F) + m / 2) * (oneSub F (1 / 2)).coeff (i + m + j) -
        i * (oneSub F (1 / 2)).coeff (i + j) = -(j + α) * (oneSub F (1 / 2)).coeff (i + (j + m)) +
          γ * (oneSub F (1 / 2)).coeff (i + (j + p)) + (j + δ) * (oneSub F (1 / 2)).coeff (i + j))
    (j : ℤ) (u : HahnSeries ℤ V) :
    vir L h m (twisted ψ j u) = twisted ψ j (vir L h m u) - ((j : F) + α) • twisted ψ (j + m) u +
      γ • twisted ψ (j + p) u + ((j : F) + δ) • twisted ψ j u := by
  have h1 : single (-m) 1 * (euler F (single (-j) 1 * oneSub F (1 / 2)) -
      ((m : F) / 2) • (single (-j) 1 * oneSub F (1 / 2))) -
        euler F (single (-j) 1 * oneSub F (1 / 2)) =
      -(((j : F) + α) • (single (-(j + m)) 1 * oneSub F (1 / 2))) +
        γ • (single (-(j + p)) 1 * oneSub F (1 / 2)) +
          ((j : F) + δ) • (single (-j) 1 * oneSub F (1 / 2)) := by
    ext1; funext i
    have := H j i
    rw [coeff_sub, coeff_single_mul, one_mul, sub_neg_eq_add, coeff_sub, coeff_euler, coeff_smul,
      coeff_euler, coeff_add, coeff_add, coeff_neg, coeff_smul, coeff_smul, coeff_smul]
    simp only [coeff_single_mul_oneSub, smul_eq_mul]
    push_cast
    linear_combination this
  rw [twisted, vir_act_modes hL, h1]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply]
  rw [twisted, twisted]
  abel

include hL in
/-- The commutator with translations. -/
theorem vir_neg_one_twisted (j : ℤ) (u : HahnSeries ℤ V) :
    vir L h (-1) (twisted ψ j u) = twisted ψ j (vir L h (-1) u) -
      ((j : F) + -1) • twisted ψ (j + -1) u + (0 : F) • twisted ψ (j + 0) u +
        ((j : F) + 0) • twisted ψ j u := by
  refine vir_twisted hL (fun j i => ?_) j u
  have h1 := coeff_oneSub (F := F) (1 / 2) (i + j)
  rw [show i + -1 + j = i + j - 1 by ring, show i + (j + -1) = i + j - 1 by ring]
  push_cast at h1 ⊢
  linear_combination -h1

include hL in
/-- The commutator with `L_2`. -/
theorem vir_two_twisted (j : ℤ) (u : HahnSeries ℤ V) :
    vir L h 2 (twisted ψ j u) = twisted ψ j (vir L h 2 u) -
      ((j : F) + 1) • twisted ψ (j + 2) u + (-1 / 2 : F) • twisted ψ (j + 1) u +
        ((j : F) + -1 / 2) • twisted ψ j u := by
  refine vir_twisted hL (fun j i => ?_) j u
  have h1 := coeff_oneSub (F := F) (1 / 2) (i + j + 2)
  have h2 := coeff_oneSub (F := F) (1 / 2) (i + j + 1)
  rw [show i + j + 2 - 1 = i + j + 1 by ring] at h1
  rw [show i + j + 1 - 1 = i + j by ring] at h2
  rw [show i + 2 + j = i + j + 2 by ring, show i + (j + 2) = i + j + 2 by ring,
    show i + (j + 1) = i + j + 1 by ring]
  push_cast at h1 h2 ⊢
  linear_combination h1 + h2

include hL in
/-- The commutator with `L_{-2}`. -/
theorem vir_neg_two_twisted (j : ℤ) (u : HahnSeries ℤ V) :
    vir L h (-2) (twisted ψ j u) = twisted ψ j (vir L h (-2) u) -
      ((j : F) + -3 / 2) • twisted ψ (j + -2) u + (1 / 2 : F) • twisted ψ (j + -1) u +
        ((j : F) + 0) • twisted ψ j u := by
  refine vir_twisted hL (fun j i => ?_) j u
  have h1 := coeff_oneSub (F := F) (1 / 2) (i + j)
  have h2 := coeff_oneSub (F := F) (1 / 2) (i + j - 1)
  rw [show i + j - 1 - 1 = i + j - 2 by ring] at h2
  rw [show i + -2 + j = i + j - 2 by ring, show i + (j + -2) = i + j - 2 by ring,
    show i + (j + -1) = i + j - 1 by ring]
  push_cast at h1 h2 ⊢
  linear_combination -h1 - h2

end Commutator

end ComplementaryLemmas.SpinField
