/-
The fixed-point sum of a function carried over by `p_k ↦ p_k / (1 - t^(-k))` as its principal
specialisation at `t` and `u⁻¹`.
-/
import Canon.Lemmas.EllipticHall.FixedPoint.Modified

/-!
# Fixed-point sums and principal specialisations

The representation of the elliptic Hall algebra that is diagonal on `P_μ(q, t)` becomes, under
`Θ : p_k ↦ p_k / (1 - t^(-k))`, the one diagonal on the modified functions `H_μ(Q, T)` with
`Q = q⁻¹` and `T = t`.  The fixed-point sum of `Θ g` is then the value of `g` at `a = u⁻¹`.

## Main results

* `EllipticHall.FixedPoint.fixedPointSum_eq`: that equality.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation

variable {K : Type*} [Field K] [CharZero K]

/-- **The fixed-point sum is a principal specialisation**: if `Θ g` is `∑ c_μ H_μ(q⁻¹, t)`, then
`∑ c_μ ∏ (1 - u q^(-j) t^i)` is `(u t)^D` times the value of `g` at `1, t, t², …` with `a = u⁻¹`,
where `D` is the degree of `g`. -/
theorem fixedPointSum_eq {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v) {q t u : K}
    (hq : q = (r : K) ^ 2) (ht : t = (v : K) ^ 2) (hu : u ≠ 0)
    {P : YoungDiagram → MvPolynomial ℕ K} (hP : ∀ μ, IsMacdonaldFunction q t μ (P μ))
    (Θ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K)
    (hΘ : ∀ k, 0 < k → Θ (powerSum K k) = (1 - t⁻¹ ^ k)⁻¹ • powerSum K k)
    {g : MvPolynomial ℕ K} {D : ℕ} (hg : MvPolynomial.IsWeightedHomogeneous partWeight g D)
    (s : Finset YoungDiagram) (c : YoungDiagram → K)
    (hc : Θ g = ∑ μ ∈ s, c μ • t ^ (∑ b ∈ μ.cells, b.1) • Θ ((∏ b ∈ μ.cells,
      (1 - q⁻¹ ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (μ.colLen b.2 - b.1))) • P μ)) :
    ∑ μ ∈ s, c μ * ∏ b ∈ μ.cells, (1 - u * (q⁻¹ ^ b.2 * t ^ b.1)) =
      (u * t) ^ D * principalSpecialization t u⁻¹ g := by
  have hq0 : q ≠ 0 := hq ▸ pow_ne_zero 2 r.ne_zero
  have ht0 : t ≠ 0 := ht ▸ pow_ne_zero 2 v.ne_zero
  have hv : ∀ k : ℕ, t ^ (k + 1) ≠ 1 := fun k =>
    ht ▸ (Macdonald.pow_ne_one_of_independent hgen (k + 1) k.succ_pos).2
  have hgen' : IndependentParameters (r⁻¹ ^ 2) v⁻¹ := by
    unfold IndependentParameters at hgen ⊢
    convert hgen.comp (fun p : ℤ × ℤ => (-p.1, -p.2))
      (fun a b h => by simpa [Prod.ext_iff] using h) using 1
    funext p
    simp [inv_pow, zpow_neg, mul_comm]
  have hv' : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1 := fun k h =>
    hv k (by rwa [inv_pow, inv_eq_one] at h)
  obtain ⟨σ, hσ⟩ := exists_algHom_powerSum (K := K) fun k => 1 - u ^ k
  rw [show u * t = u * algebraMap K K t from rfl, ← principalSpecialization_inv ht0 hu hv hg,
    ← AlgHom.congr_fun (comp_eq_principalSpecialization hv' u σ hσ Θ hΘ) g, AlgHom.comp_apply, hc]
  have h := apply_sum_modifiedMacdonald hgen' (Q := q⁻¹) (T := t)
    (by rw [hq, Units.val_inv_eq_inv_val, inv_pow]) (by rw [ht, Units.val_inv_eq_inv_val, inv_pow])
    (fun μ => Macdonald.isMacdonaldFunction_inv hq0 ht0 (hP μ)) u σ hσ Θ hΘ s c
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h.symm

end EllipticHall.FixedPoint

end
