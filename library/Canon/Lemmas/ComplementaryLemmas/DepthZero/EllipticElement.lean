/-
Conjugates of an integral matrix without fixed lines modulo the maximal ideal.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.SignType

/-!
# Conjugates of an elliptic matrix

Let `F` be a local field whose residue field has two elements, and `η` in `GL(2, 𝒪_F)` a matrix
whose reduction has order three. If a conjugate of `η` by an element of `GL(2, F)` lies in a given
coset of `F^× GL(2, 𝒪_F)`, the elementary divisors of this element are close to each other.

## Main results

* `ComplementaryLemmas.DepthZero.orderOf_red_orderThree`: such a matrix exists.
* `ComplementaryLemmas.DepthZero.one_le_of_conj_mem`
* `ComplementaryLemmas.DepthZero.mem_of_conj_mem`
-/

open Matrix ValuativeRel GeneralLinearGroup

namespace ComplementaryLemmas.DepthZero

variable {F : Type*} [Field F] [ValuativeRel F]

theorem valuation_mul_apply_le {M N : Matrix (Fin 2) (Fin 2) F} {A B : ValueGroupWithZero F}
    (hM : ∀ i j, valuation F (M i j) ≤ A) (hN : ∀ i j, valuation F (N i j) ≤ B) (i j : Fin 2) :
    valuation F ((M * N) i j) ≤ A * B := by
  rw [mul_apply]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hM i k) (hN k j)

theorem exists_valuation_le (M : Matrix (Fin 2) (Fin 2) F) :
    ∃ A : ValueGroupWithZero F, 1 ≤ A ∧ ∀ i j, valuation F (M i j) ≤ A := by
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : Fin 2 × Fin 2 => valuation F (M p.1 p.2)).bddAbove
  exact ⟨max 1 A, le_max_left _ _, fun i j => le_max_of_le_right (hA ⟨(i, j), rfl⟩)⟩

/-- An element of order three of `GL(2)` over the field with two elements is not triangular. -/
theorem apply_ne_zero {k : Type*} [Field k] [Finite k] (hk : Nat.card k = 2) {g : GL (Fin 2) k}
    (hg : orderOf g = 3) : g 1 0 ≠ 0 := fun h => by
  have hd := g.det_ne_zero
  rw [det_fin_two, h, mul_zero, sub_zero] at hd
  have h₀ := (eq_zero_or_one hk (g 0 0)).resolve_left (left_ne_zero_of_mul hd)
  have h₁ := (eq_zero_or_one hk (g 1 1)).resolve_left (right_ne_zero_of_mul hd)
  have h2 : g ^ 2 = 1 := by
    ext i j
    have (x : k) : x + x = 0 := by rw [← two_mul, ← one_add_one_eq_two, one_add_one hk, zero_mul]
    fin_cases i <;> fin_cases j <;> simp [pow_two, mul_apply, h, h₀, h₁, this]
  have := orderOf_dvd_of_pow_eq_one h2
  rw [hg] at this
  norm_num at this

/-- An integral matrix of order three. -/
def orderThree (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem orderOf_orderThree (R : Type*) [CommRing R] [Nontrivial R] :
    orderOf (orderThree R) = 3 := by
  refine orderOf_eq_prime ?_ fun h => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [orderThree, pow_succ, mul_apply]
  · have := congrArg (fun g : GL (Fin 2) R => g 1 0) h
    simp [orderThree] at this

theorem map_orderThree {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GeneralLinearGroup.map f (orderThree R) = orderThree S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orderThree]

variable (F) in
theorem orderOf_red_orderThree : orderOf (red F (orderThree 𝒪[F])) = 3 := by
  rw [map_orderThree, orderOf_orderThree]

variable {η : GL (Fin 2) 𝒪[F]}

theorem valuation_conj [Finite 𝓀[F]] (hk : Nat.card 𝓀[F] = 2) (hη : orderOf (red F η) = 3)
    (k : GL (Fin 2) 𝒪[F]) : valuation F (incl (k⁻¹ * η * k) 1 0) = 1 := by
  have h : SemiconjBy (red F k) (red F (k⁻¹ * η * k)) (red F η) := by
    rw [SemiconjBy, ← map_mul, ← map_mul]
    group
  refine le_antisymm ((k⁻¹ * η * k) 1 0).2 (not_lt.1 fun h' =>
    apply_ne_zero hk ((SemiconjBy.orderOf_eq _ h).trans hη) ?_)
  exact (residue_eq_zero_iff F).2 h'

theorem valuation_det_incl (k : GL (Fin 2) 𝒪[F]) : valuation F (incl k).det = 1 := by
  have h : ((incl k).det : F) = (k.det : 𝒪[F]) := ((𝒪[F]).subtype.map_det k.val).symm
  rw [h, ← isUnit_iff]
  exact k.det.isUnit

/-- If a conjugate of `η` lies in a given coset of `F^× GL(2, 𝒪_F)`, the elementary divisors of the
conjugating matrix are bounded. -/
theorem one_le_of_conj_mem (hη : ∀ k, valuation F (incl (k⁻¹ * η * k) 1 0) = 1)
    {a b g : GL (Fin 2) F} {A B : ValueGroupWithZero F} (hA : ∀ i j, valuation F (a⁻¹ i j) ≤ A)
    (hB : ∀ i j, valuation F (b⁻¹ i j) ≤ B) {c t : Fˣ} {k₁ k₂ : GL (Fin 2) 𝒪[F]}
    (hg : g = GeneralLinearGroup.scalar (Fin 2) c * (incl k₁ * diag t * incl k₂))
    (h : a * (g⁻¹ * incl η * g) * b ∈ latticeGroup F) :
    1 ≤ A * max 1 (valuation F (a.det * b.det : Fˣ)) * B * valuation F t := by
  obtain ⟨⟨k, s⟩, h⟩ := h
  rw [prodHom_apply] at h
  have hs : valuation F s ^ 2 = valuation F (a.det * b.det : Fˣ) := by
    have hd : (incl k).det * s ^ 2 = a.det * b.det * (incl η).det := by
      have h₁ : (GeneralLinearGroup.scalar (Fin 2) s).det = s ^ 2 := Units.ext (by simp)
      rw [← h₁, ← map_mul, h]
      simp only [map_mul, map_inv, inv_mul_cancel_comm]
      exact mul_right_comm _ _ _
    have h' := congrArg (fun x : Fˣ => valuation F x) hd
    simp only [Units.val_mul, map_mul, valuation_det_incl, one_mul, mul_one,
      Units.val_pow_eq_pow_val, map_pow] at h'
    rw [h', Units.val_mul, map_mul]
  have e : diag t⁻¹ * incl (k₁⁻¹ * η * k₁) * diag t =
      incl k₂ * (a⁻¹ * (incl k * GeneralLinearGroup.scalar (Fin 2) s) * b⁻¹) * incl k₂⁻¹ := by
    have hc := (commute_scalar F (incl η) c).symm.eq
    have h₁ : (GeneralLinearGroup.scalar (Fin 2) c)⁻¹ * incl η *
        GeneralLinearGroup.scalar (Fin 2) c = incl η := by
      rw [mul_assoc, ← hc, inv_mul_cancel_left]
    rw [h, hg]
    simp only [map_mul, map_inv, _root_.mul_inv_rev]
    nth_rw 1 [← h₁]
    group
  have hk (k : GL (Fin 2) 𝒪[F]) (i j : Fin 2) : valuation F (incl k i j) ≤ 1 := (k i j).2
  have hsc (i j : Fin 2) :
      valuation F (GeneralLinearGroup.scalar (Fin 2) s i j) ≤ valuation F s := by
    fin_cases i <;> fin_cases j <;> simp
  have h₁ := valuation_mul_apply_le (valuation_mul_apply_le (hk k₂) (valuation_mul_apply_le
    (valuation_mul_apply_le hA (valuation_mul_apply_le (hk k) hsc)) hB)) (hk k₂⁻¹) 1 0
  have h₂ : (diag t⁻¹ * incl (k₁⁻¹ * η * k₁) * diag t) 1 0 =
      (t : F)⁻¹ * incl (k₁⁻¹ * η * k₁) 1 0 := by
    rw [Units.val_mul, Units.val_mul, val_diag, val_diag, mul_diagonal, diagonal_mul]
    simp
  have h₃ : (valuation F t)⁻¹ ≤ A * valuation F s * B := by
    have := congrArg (valuation F) ((congrArg (fun x : GL (Fin 2) F => x 1 0) e).symm.trans h₂)
    rw [map_mul, map_inv₀, hη, mul_one] at this
    rw [← this]
    simpa only [one_mul, mul_one, Units.val_mul] using h₁
  have ht : valuation F t ≠ 0 := (valuation F).ne_zero_iff.2 t.ne_zero
  have h₄ : valuation F s ≤ max 1 (valuation F s ^ 2) := by
    rcases le_total (valuation F s) 1 with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (le_self_pow₀ h two_ne_zero)
  rw [← hs]
  refine (inv_mul_cancel₀ ht).symm.le.trans ?_
  gcongr
  exact h₃.trans (by gcongr)

theorem mem_of_conj_mem [Finite 𝓀[F]] (hk : Nat.card 𝓀[F] = 2) (hη : orderOf (red F η) = 3)
    (g : GL (Fin 2) F) (hg : g⁻¹ * incl η * g ∈ latticeGroup F) : g ∈ latticeGroup F := by
  by_contra h
  obtain ⟨c, t, k₁, k₂, ht, h'⟩ := exists_cartan g
  have h1 (i j : Fin 2) : valuation F ((1⁻¹ : GL (Fin 2) F) i j) ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  have := one_le_of_conj_mem (valuation_conj hk hη) h1 h1 h' (by rwa [one_mul, mul_one])
  simp only [map_one, mul_one, Units.val_one, max_self, one_mul] at this
  exact not_le_of_gt (valuation_lt_one ht h' h) this

theorem sgn_of_orderOf [Finite 𝓀[F]] (hη : orderOf (red F η) = 3) :
    sgn 𝓀[F] (red F η) = 1 := by
  have h : sgn 𝓀[F] (red F η) ^ 3 = 1 := by rw [← map_pow, ← hη, pow_orderOf_eq_one, map_one]
  rcases sgn_eq_one_or (red F η) with h' | h'
  · exact h'
  · rw [h', Odd.neg_one_pow (by decide)] at h
    exact absurd h neg_one_ne_one

end ComplementaryLemmas.DepthZero
