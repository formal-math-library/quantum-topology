import Canon.Lemmas.ComplementaryLemmas.SpinField.Twist

/-!
# The modes between the origin and the branch point

The expansions of `w ^ n (1 - w / z) ^ (-1 / 2) ((w - z) ^ (1 / 2) ψ(w))` around the origin are
infinite combinations of the twisted modes. Up to a factor they satisfy the relations of the modes
of a fermion without a branch cut at the origin.
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open HahnSeries

variable {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]

/-- The coefficients of `(1 - t) ^ (-1)`. -/
theorem coeff_oneSub_neg_one (j : ℤ) : (oneSub F (-1)).coeff j = if 0 ≤ j then 1 else 0 := by
  split_ifs with hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    induction n with
    | zero => simpa using coeff_oneSub_natCast (F := F) (-1) 0
    | succ n ih =>
      have h := coeff_oneSub (F := F) (-1) ((n + 1 : ℕ) : ℤ)
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, ih (by positivity)] at h
      have h0 : ((n : F) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast at h ⊢
      refine mul_left_cancel₀ h0 (h.trans ?_)
      ring
  · exact coeff_oneSub_of_neg _ (not_le.1 hj)

variable {ψ : ℤ → Module.End F V}
  (hψ : ∀ j k, ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0)

/-- The vectors on which the inner modes act. -/
abbrev Inner (ψ : ℤ → Module.End F V) : Submodule F (HahnSeries ℤ V) := smoothPart (twisted ψ)

/-- The inner mode with number `k`. -/
def inner (k : ℤ) : Inner ψ →ₗ[F] Inner ψ :=
  LinearMap.codRestrict _ (comb (twisted ψ) (single k 1 * oneSub F (-1 / 2)))
    (comb_mem_smoothPart (twisted_mul_add_swap hψ) _)

/-- The underlying series of an inner mode. -/
theorem coe_inner (k : ℤ) (u : Inner ψ) :
    (inner hψ k u : HahnSeries ℤ V) = comb (twisted ψ) (single k 1 * oneSub F (-1 / 2)) u := rfl

/-- The anticommutators of the inner modes. -/
theorem inner_inner_add (i j : ℤ) (u : Inner ψ) :
    inner hψ i (inner hψ j u) + inner hψ j (inner hψ i u) = if i + j = 1 then -u else 0 := by
  refine Subtype.ext ?_
  have h := comb_comb_add (twisted_mul_add_swap hψ) (single i 1 * oneSub F (-1 / 2))
    (single j 1 * oneSub F (-1 / 2)) u
  refine h.trans ?_
  have h1 : single i (1 : F) * oneSub F (-1 / 2) * (single j 1 * oneSub F (-1 / 2)) =
      single (i + j) 1 * oneSub F (-1) := by
    rw [mul_mul_mul_comm, single_mul_single, mul_one, ← oneSub_add]
    norm_num
  rw [h1, coeff_single_mul, coeff_single_mul, coeff_oneSub_neg_one, coeff_oneSub_neg_one]
  split_ifs <;> first | (exfalso; omega) | simp

section Commutator

variable {L : ℤ → Module.End F V} {h : F}

/-- Commutators of the inner modes, from the commutators of the twisted modes and an identity
between series. -/
theorem map_inner {D : HahnSeries ℤ V →ₗ[F] HahnSeries ℤ V} {α γ δ : F} {m p : ℤ}
    (hD : ∀ (j : ℤ) (u : HahnSeries ℤ V), D (twisted ψ j u) =
      twisted ψ j (D u) - ((j : F) + α) • twisted ψ (j + m) u + γ • twisted ψ (j + p) u +
        ((j : F) + δ) • twisted ψ j u)
    (H : ∀ k l : ℤ, -((l : F) + k - m + α) * (oneSub F (-1 / 2)).coeff (l - m) +
      γ * (oneSub F (-1 / 2)).coeff (l - p) + (l + k + δ) * (oneSub F (-1 / 2)).coeff l =
        (k - 1 / 2) * (oneSub F (-1 / 2)).coeff l -
          (k - 1 / 2 + m / 2) * (oneSub F (-1 / 2)).coeff (l - m)) (k : ℤ) (u : Inner ψ) :
    D (inner hψ k u) = inner hψ k ⟨D u, map_mem_smoothPart hD u.2⟩ +
      ((k : F) - 1 / 2) • inner hψ k u - ((k : F) - 1 / 2 + m / 2) • inner hψ (k + m) u := by
  have h1 : -(single m 1 * (euler F (single k 1 * oneSub F (-1 / 2)) +
      α • (single k 1 * oneSub F (-1 / 2)))) + γ • (single p 1 * (single k 1 * oneSub F (-1 / 2))) +
        (euler F (single k 1 * oneSub F (-1 / 2)) + δ • (single k 1 * oneSub F (-1 / 2))) =
      ((k : F) - 1 / 2) • (single k 1 * oneSub F (-1 / 2)) -
        ((k : F) - 1 / 2 + m / 2) • (single (k + m) 1 * oneSub F (-1 / 2)) := by
    ext1; funext i
    have := H k (i - k)
    simp only [coeff_add, coeff_sub, coeff_neg, coeff_smul, coeff_single_mul, coeff_euler, one_mul,
      smul_eq_mul]
    rw [show i - m - k = i - k - m by ring, show i - p - k = i - k - p by ring,
      show i - (k + m) = i - k - m by ring]
    push_cast at this ⊢
    linear_combination this
  rw [coe_inner, map_comb_eq hD, h1, coe_inner, coe_inner, map_sub, map_smul, map_smul,
    add_sub_assoc]
  rfl

variable (hL : ∀ m k, L m * ψ k - ψ k * L m = -((m : F) / 2 + k) • ψ (m + k))

include hL in
/-- The commutators of the inner modes with `vir`, for the generators of the Virasoro algebra. -/
theorem vir_inner {m : ℤ} (hm : m = -1 ∨ m = 2 ∨ m = -2) (k : ℤ) (u v : Inner ψ)
    (huv : vir L h m u = v) :
    vir L h m (inner hψ k u) = inner hψ k v + ((k : F) - 1 / 2) • inner hψ k u -
      ((k : F) - 1 / 2 + m / 2) • inner hψ (k + m) u := by
  rcases hm with rfl | rfl | rfl
  · obtain rfl : v = ⟨_, map_mem_smoothPart (vir_neg_one_twisted (h := h) hL) u.2⟩ :=
      Subtype.ext huv.symm
    refine map_inner hψ (vir_neg_one_twisted hL) (fun k l => ?_) k u
    have h1 := coeff_oneSub (F := F) (-1 / 2) (l + 1)
    rw [add_sub_cancel_right] at h1
    rw [sub_neg_eq_add]
    push_cast at h1 ⊢
    linear_combination -h1
  · obtain rfl : v = ⟨_, map_mem_smoothPart (vir_two_twisted (h := h) hL) u.2⟩ :=
      Subtype.ext huv.symm
    refine map_inner hψ (vir_two_twisted hL) (fun k l => ?_) k u
    have h1 := coeff_oneSub (F := F) (-1 / 2) l
    have h2 := coeff_oneSub (F := F) (-1 / 2) (l - 1)
    rw [show l - 1 - 1 = l - 2 by ring] at h2
    push_cast at h1 h2 ⊢
    linear_combination h1 + h2
  · obtain rfl : v = ⟨_, map_mem_smoothPart (vir_neg_two_twisted (h := h) hL) u.2⟩ :=
      Subtype.ext huv.symm
    refine map_inner hψ (vir_neg_two_twisted hL) (fun k l => ?_) k u
    have h1 := coeff_oneSub (F := F) (-1 / 2) (l + 1)
    have h2 := coeff_oneSub (F := F) (-1 / 2) (l + 2)
    rw [add_sub_cancel_right] at h1
    rw [show l + 2 - 1 = l + 1 by ring] at h2
    rw [sub_neg_eq_add, show l - -1 = l + 1 by ring]
    push_cast at h1 h2 ⊢
    linear_combination -h1 - h2

end Commutator

end ComplementaryLemmas.SpinField
