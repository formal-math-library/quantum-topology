/-
The spectral flow that couples the multiples of an elliptic orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopModes
import Canon.Lemmas.SpectralFlow.FiniteModes
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The flow of an elliptic orbit with multiplicity

For an elliptic orbit of rotation number `θ` the operators `-i d/dt - 2 π k θ` with `1 ≤ k ≤ d` are
coupled in pairs by a conjugate-linear term that comes to dominate.  The spectral flow is the
index of the orbit with multiplicity `d`.

## Main results

* `EmbeddedContact.Ends.exists_isSpectralFlow_elliptic`: the flow.
-/

open Complex Module Set SpectralFlow
open scoped ComplexConjugate

noncomputable section

namespace EmbeddedContact.Ends

variable {d : ℕ}

/-- The Fourier coefficients of degree at most `N` of a tuple of loops. -/
def lowCoef (d N : ℕ) : (PiLp 2 fun _ : Fin d => loops) →ₗ[ℝ]
    PiLp 2 fun _ : Fin d × Finset.Icc (-(N : ℤ)) N => ℂ where
  toFun b := WithLp.toLp 2 fun p => loopCoef p.2 (b p.1)
  map_add' _ _ := PiLp.ext fun p => map_add (loopCoef p.2) _ _
  map_smul' _ _ := PiLp.ext fun p => map_smul (loopCoef p.2) _ _

/-- The tuple of loops with given Fourier coefficients of degree at most `N`. -/
def lowSum (d N : ℕ) : (PiLp 2 fun _ : Fin d × Finset.Icc (-(N : ℤ)) N => ℂ) →ₗ[ℝ]
    PiLp 2 fun _ : Fin d => loops where
  toFun c := WithLp.toLp 2 fun j => ∑ k : Finset.Icc (-(N : ℤ)) N, loopWave k (c (j, k))
  map_add' x y := PiLp.ext fun j => by
    simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r x := PiLp.ext fun j => by
    simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem loopCoef_lowSum {N : ℕ} (c : PiLp 2 fun _ : Fin d × Finset.Icc (-(N : ℤ)) N => ℂ)
    (j : Fin d) (l : ℤ) : loopCoef l (lowSum d N c j) =
      if h : l ∈ Finset.Icc (-(N : ℤ)) N then c (j, ⟨l, h⟩) else 0 := by
  change loopCoef l (∑ k : Finset.Icc (-(N : ℤ)) N, loopWave k (c (j, k))) = _
  rw [map_sum]
  simp only [loopCoef_loopWave]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l, h⟩ (fun k _ hk => if_neg fun e => hk (Subtype.ext e.symm))
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  · exact Finset.sum_eq_zero fun k _ => if_neg fun e : l = k => h (e ▸ k.2)

/-- The Fourier coefficients of the coupled operator. -/
theorem loopCoef_elliptic {α s : Fin d → ℝ} {T : End ℝ (PiLp 2 fun _ : Fin d => loops)}
    (hT : ∀ b j t, (T b j : ℝ → ℂ) t = -I * deriv (b j : ℝ → ℂ) t - (α j : ℝ) * (b j : ℝ → ℂ) t -
      (s j : ℝ) * conj ((b j.rev : ℝ → ℂ) t)) (b : PiLp 2 fun _ : Fin d => loops) (j : Fin d)
    (k : ℤ) : loopCoef k (T b j) =
      (2 * Real.pi * k - α j : ℝ) * loopCoef k (b j) - s j * conj (loopCoef (-k) (b j.rev)) := by
  have h : T b j = -loopI (loopDeriv (b j)) - α j • b j - s j • loopConj (b j.rev) :=
    Subtype.ext <| funext fun t => by
      rw [hT, neg_mul]
      rfl
  rw [h, map_sub, map_sub, map_neg, map_smul, map_smul, loopCoef_loopI, loopCoef_loopDeriv,
    loopCoef_loopConj, real_smul, real_smul]
  push_cast
  linear_combination -(2 * Real.pi * k * loopCoef k (b j)) * I_mul_I

/-- **The flow of an elliptic orbit with multiplicity.** -/
theorem exists_isSpectralFlow_elliptic {d : ℕ} {θ : ℝ}
    (hθ : ∀ k ∈ Finset.Icc 1 d, ∀ n : ℤ, k * θ ≠ n) {r : Fin d → ℝ}
    (hr : ∀ j, 0 < r j ∧ r j.rev = r j) : ∃ C₀ : ℝ, ∀ C, C₀ ≤ C →
      ∀ T : ℝ → End ℝ (PiLp 2 fun _ : Fin d => loops), (∀ u b j t, (T u b j : ℝ → ℂ) t =
        -I * deriv (b j : ℝ → ℂ) t - (2 * Real.pi * ((d : ℝ) - j) * θ : ℝ) * (b j : ℝ → ℂ) t -
          (u * C * r j : ℝ) * conj ((b j.rev : ℝ → ℂ) t)) →
        IsSpectralFlow (fun u => (T u).toPMap ⊤) 0 1 (∑ k ∈ Finset.Icc 1 d, (2 * ⌊k * θ⌋ + 1)) := by
  set α : Fin d → ℝ := fun j => 2 * Real.pi * ((d : ℝ) - j) * θ with hα
  set σ := 2 * Real.pi * (d + 1) * |θ| with hσ
  have hσ0 : 0 ≤ σ := by positivity
  refine ⟨∑ j, (σ + 1) / r j, fun C hC T hT => ?_⟩
  have hCr : ∀ j, σ + 1 ≤ C * r j := fun j => by
    rw [← div_le_iff₀ (hr j).1]
    exact (Finset.single_le_sum (f := fun j => (σ + 1) / r j)
      (fun i _ => div_nonneg (add_nonneg hσ0 zero_le_one) (hr i).1.le) (Finset.mem_univ j)).trans hC
  have hrev : ∀ j : Fin d, ((j.rev : ℕ) : ℝ) = d - 1 - j := fun j => by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hαr : ∀ j, α j + α j.rev = 2 * Real.pi * (d + 1) * θ := fun j => by
    simp only [hα, hrev]
    ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, |α j| + 1 ≤ N := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ j, |α j| + 1)
    exact ⟨N, fun j => (add_le_add_left (Finset.single_le_sum (f := fun j => |α j|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)) 1).trans hN⟩
  let τ : Fin d × Finset.Icc (-(N : ℤ)) N → Fin d × Finset.Icc (-(N : ℤ)) N := fun p =>
    (p.1.rev, ⟨-p.2, by
      have := Finset.mem_Icc.1 p.2.2
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩)
  let κ : Fin d × Finset.Icc (-(N : ℤ)) N → ℝ := fun p => 2 * Real.pi * (p.2 : ℤ) - α p.1
  let M : ℝ → End ℝ (PiLp 2 fun _ : Fin d × Finset.Icc (-(N : ℤ)) N => ℂ) := fun u =>
    { toFun c := WithLp.toLp 2 fun p => κ p * c p - (u * (C * r p.1) : ℝ) * conj (c (τ p))
      map_add' x y := PiLp.ext fun p => by
        simp only [PiLp.add_apply, map_add]
        ring
      map_smul' a x := PiLp.ext fun p => by
        simp only [PiLp.smul_apply, RingHom.id_apply, real_smul, map_mul, conj_ofReal]
        ring }
  have hτ : Function.Involutive τ := fun p => Prod.ext (Fin.rev_rev _) (Subtype.ext (neg_neg _))
  have hcoef : ∀ u b j k, loopCoef k (T u b j) = (2 * Real.pi * k - α j : ℝ) * loopCoef k (b j) -
      (u * C * r j : ℝ) * conj (loopCoef (-k) (b j.rev)) := fun u =>
    loopCoef_elliptic (s := fun j => u * C * r j) (hT u)
  have key := isSpectralFlow_coupledModes (τ := τ) (κ := κ) (ρ := fun p => C * r p.1) (M := M) hτ
    (fun p => ?_) (fun p => congrArg (C * ·) (hr p.1).2) (fun p => ?_) fun u c p => rfl
  · have h := key.of_reduction (F := lowCoef d N) (s := lowSum d N) (T := T) (fun c => ?_)
      (fun u c => ?_) (fun u b => ?_) one_pos fun u hu μ hμ b hb hbμ => ?_
    · have hx : ∀ j : Fin d, |((d : ℝ) - j) * θ| ≤ N := fun j => by
        have h1 : |α j| = 2 * Real.pi * |((d : ℝ) - j) * θ| := by
          simp only [hα]
          rw [mul_assoc, abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [hN j, Real.two_le_pi, abs_nonneg (((d : ℝ) - j) * θ)]
      have hc : (ncard {p | 0 < κ p} : ℤ) = ∑ j : Fin d, (N - ⌊((d : ℝ) - j) * θ⌋) := by
        classical
        rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 (k : Finset.Icc (-(N : ℤ)) N) : 0 < κ (j, k) ↔ ⌊((d : ℝ) - j) * θ⌋ < k := by
          have h2 : κ (j, k) = 2 * Real.pi * ((k : ℤ) - ((d : ℝ) - j) * θ) := by
            simp only [κ, hα]
            ring
          rw [h2, mul_pos_iff_of_pos_left Real.two_pi_pos, sub_pos, Int.floor_lt]
        simp only [h1]
        rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
          fun k => if ⌊((d : ℝ) - j) * θ⌋ < k then (1 : ℤ) else 0, Finset.sum_boole]
        have h2 := abs_le.1 (hx j)
        have h3 : -(N : ℤ) ≤ ⌊((d : ℝ) - j) * θ⌋ := Int.le_floor.2 (by push_cast; exact h2.1)
        have h4 : ⌊((d : ℝ) - j) * θ⌋ ≤ (N : ℤ) := by
          exact_mod_cast (Int.floor_le _).trans h2.2
        have h5 : (Finset.Icc (-(N : ℤ)) N).filter (⌊((d : ℝ) - j) * θ⌋ < ·) =
            Finset.Icc (⌊((d : ℝ) - j) * θ⌋ + 1) N := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [h5, Int.card_Icc]
        omega
      have hd : ∑ k ∈ Finset.Icc 1 d, (2 * ⌊k * θ⌋ + 1) =
          ∑ j : Fin d, (2 * ⌊((d : ℝ) - j) * θ⌋ + 1) := by
        refine (Finset.sum_bij (fun (j : Fin d) _ => d - (j : ℕ)) (fun j _ =>
          Finset.mem_Icc.2 (by omega)) (fun i _ j _ hij => Fin.ext (by omega))
          (fun k hk => ?_) fun j _ => ?_).symm
        · have hk' := Finset.mem_Icc.1 hk
          exact ⟨⟨d - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · rw [Nat.cast_sub j.2.le]
      rw [hd]
      convert h using 1
      have h1 : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℤ) = 2 * N + 1 := by omega
      rw [hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Int.card_Icc, Nat.cast_mul, h1,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · exact PiLp.ext fun p => (loopCoef_lowSum c p.1 p.2).trans (dif_pos p.2.2)
    · refine PiLp.ext fun j => sub_eq_zero.1 (eq_zero_of_loopCoef fun k => ?_)
      rw [map_sub, sub_eq_zero, hcoef, loopCoef_lowSum, loopCoef_lowSum, loopCoef_lowSum]
      by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
      · have hk' : -k ∈ Finset.Icc (-(N : ℤ)) N := by
          rw [Finset.mem_Icc] at hk ⊢
          omega
        rw [dif_pos hk, dif_pos hk', dif_pos hk, mul_assoc u]
        rfl
      · have hk' : -k ∉ Finset.Icc (-(N : ℤ)) N := by
          rw [Finset.mem_Icc] at hk ⊢
          omega
        rw [dif_neg hk, dif_neg hk', dif_neg hk, map_zero, mul_zero, mul_zero, sub_zero]
    · refine PiLp.ext fun p => (hcoef u b p.1 p.2).trans ?_
      rw [mul_assoc u]
      rfl
    · refine PiLp.ext fun j => eq_zero_of_loopCoef fun k => ?_
      by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
      · exact congrArg (fun c : PiLp 2 fun _ : Fin d × Finset.Icc (-(N : ℤ)) N => ℂ =>
          c (j, ⟨k, hk⟩)) hb
      · have h1 := hcoef u b j k
        have h2 := congrArg conj (hcoef u b j.rev (-k))
        rw [hbμ, PiLp.smul_apply, map_smul, real_smul] at h1 h2
        rw [neg_neg, Fin.rev_rev, (hr j).2, map_sub, map_mul, map_mul, map_mul, conj_conj,
          conj_ofReal, conj_ofReal, conj_ofReal] at h2
        have h3 : (((u * C * r j) ^ 2 - (2 * Real.pi * k - α j - μ) *
            (2 * Real.pi * (-k : ℤ) - α j.rev - μ) : ℝ) : ℂ) * loopCoef k (b j) = 0 := by
          push_cast at h1 h2 ⊢
          linear_combination (2 * Real.pi * (-k : ℂ) - α j.rev - μ) * h1 + (u * C * r j) * h2
        refine (mul_eq_zero.1 h3).resolve_left (ofReal_ne_zero.2 (ne_of_gt ?_))
        have h4 : (2 * Real.pi * k - α j - μ) * (2 * Real.pi * (-k : ℤ) - α j.rev - μ) < 0 := by
          have hp := Real.two_le_pi
          have ha := abs_le.1 (le_sub_iff_add_le.2 (hN j))
          have ha' := abs_le.1 (le_sub_iff_add_le.2 (hN j.rev))
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          push_cast
          rcases hk with hk | hk
          · have hk' : (k : ℝ) < -N := by exact_mod_cast hk
            exact mul_neg_of_neg_of_pos (by nlinarith [hμ.1, hμ.2]) (by nlinarith [hμ.1, hμ.2])
          · have hk' : (N : ℝ) < k := by exact_mod_cast hk
            exact mul_neg_of_pos_of_neg (by nlinarith [hμ.1, hμ.2]) (by nlinarith [hμ.1, hμ.2])
        exact sub_pos.2 (h4.trans_le (sq_nonneg (u * C * r j)))
  · have hj : d - (p.1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.2 (by omega)
    have h1 := hθ _ hj p.2
    rw [Nat.cast_sub p.1.2.le] at h1
    have h2 : κ p = 2 * Real.pi * ((p.2 : ℤ) - ((d : ℝ) - (p.1 : ℕ)) * θ) := by
      simp only [κ, hα]
      ring
    rw [h2]
    exact mul_ne_zero Real.two_pi_pos.ne' (sub_ne_zero.2 h1.symm)
  · have h1 : κ p + κ (τ p) = -(2 * Real.pi * (d + 1) * θ) := by
      rw [← hαr p.1]
      simp only [κ, τ]
      push_cast
      ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    linarith [hCr p.1]

end EmbeddedContact.Ends
