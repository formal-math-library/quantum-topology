import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.ClosedSymbol

/-!
# The lattice of periods and integral closed symbols

The periods of the cusp forms of weight two of `Γ₀(N)` are the functionals `f ↦ 1/6 ⟨m, P_f⟩`, where
`m` is an integral closed symbol, `P_f(s)` is the integral of `2πi f ∣[2] s` from `0` to `i∞` and
`⟨m, P_f⟩` is the pairing of symbols.

## Main results

* `ComplementaryLemmas.Haberland.exists_isClosedSymbol_eichlerPeriod`
* `ComplementaryLemmas.Haberland.exists_mem_jacobianPeriodLattice`
-/

open Complex ModularGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Real MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- The map `R = S T` has a fixed point in the upper half plane. -/
theorem exists_S_mul_T_smul_eq : ∃ ρ : ℍ, (S * T) • ρ = ρ := by
  refine ⟨⟨_, IsPrimitiveFamily.arcPoint_neg_half_im_pos⟩, ?_⟩
  ext
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, ofReal_one, inv_neg]
  rw [add_comm, ← arcPoint_half, neg_inv_arcPoint_zero (by norm_num)]

section

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2)

/-- The primitive of `s` at `g τ` is the primitive of `s g` at `τ`, up to a constant. -/
theorem exists_primitive_smul_eq (g s : SL(2, ℤ)) :
    ∃ k, ∀ τ, primitive f s (g • τ) = primitive f (s * g) τ + k := by
  induction (show g ∈ Subgroup.closure {S, T} by simp [SpecialLinearGroup.SL2Z_generators])
    using Subgroup.closure_induction generalizing s with
  | mem x hx =>
    obtain rfl | rfl := hx
    · exact ⟨_, fun τ ↦ (primitive_S_smul f s τ).trans (sub_eq_add_neg _ _)⟩
    · exact ⟨0, fun τ ↦ (primitive_T_smul f s τ).trans (add_zero _).symm⟩
  | one => exact ⟨0, fun τ ↦ by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx s
    obtain ⟨l, hl⟩ := hy (s * x)
    exact ⟨l + k, fun τ ↦ by rw [mul_smul, hk, hl, mul_assoc, add_assoc]⟩
  | inv x _ hx =>
    obtain ⟨k, hk⟩ := hx (s * x⁻¹)
    refine ⟨-k, fun τ ↦ ?_⟩
    have h := hk (x⁻¹ • τ)
    rw [smul_inv_smul, inv_mul_cancel_right] at h
    rw [h, add_neg_cancel_right]

/-- The primitive at `Tⁿ τ`. -/
theorem primitive_T_zpow_smul (s : SL(2, ℤ)) (n : ℤ) (τ : ℍ) :
    primitive f s (T ^ n • τ) = primitive f (s * T ^ n) τ := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa only [zpow_natCast] using primitive_T_pow_smul f s k τ
  · have h := primitive_T_pow_smul f (s * T ^ (-(k : ℤ))) k (T ^ (-(k : ℤ)) • τ)
    rw [← mul_smul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_smul, mul_assoc,
      ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h
    exact h.symm

variable {ρ : ℍ} (hρ : (S * T) • ρ = ρ)
include hρ

/-- The period `P_f(s)` in terms of the primitives at the fixed point of `R`. -/
theorem cuspPeriod_eq_primitive_sub (s : SL(2, ℤ)) :
    cuspPeriod f s = primitive f (s * (S * T)) ρ - primitive f s ρ := by
  have h := primitive_S_smul f s (T • ρ)
  rw [← mul_smul, hρ, primitive_T_smul, mul_assoc] at h
  rw [h]
  ring

/-- The integral between the images under `s` of the fixed points of `R` and of `S R S⁻¹`. -/
theorem primitive_smul_sub (s : SL(2, ℤ)) :
    primitive f 1 ((s * S) • ρ) - primitive f 1 (s • ρ) =
      primitive f (s * S) ρ - primitive f (s * (S * T)) ρ := by
  obtain ⟨k, hk⟩ := exists_primitive_smul_eq f s 1
  rw [mul_smul, hk, hk, one_mul, primitive_S_smul, cuspPeriod_eq_primitive_sub f hρ]
  ring

/-- The pairing of an integral closed symbol with the periods `P_f(s)`, in terms of the integrals
between the images of the fixed point of `R`. -/
theorem IsClosedSymbol.symbolPairing_cuspPeriod {H : Subgroup SL(2, ℤ)} [Fintype (SL(2, ℤ) ⧸ H)]
    (hH : H ≤ Γ.comap (mapGL ℝ)) {m : SL(2, ℤ) → ℤ} (hm : IsClosedSymbol H m) :
    symbolPairing H m (cuspPeriod f) = 3 • ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ •
      (primitive f 1 ((q.out⁻¹ * S) • ρ) - primitive f 1 (q.out⁻¹ • ρ)) := by
  simp only [primitive_smul_sub f hρ]
  exact hm.symbolPairing_eq (A := fun s ↦ primitive f s ρ)
    (fun h hh s ↦ by rw [primitive_mul_left f (hH hh)])
    (fun s ↦ by simp only [primitive, slash_neg]) (cuspPeriod_eq_primitive_sub f hρ)

end

variable {N : ℕ} [NeZero N]

/-- The difference of the primitive at the images of a point under `γ s` and `s` is the period of
`γ`. -/
theorem primitive_mul_smul_sub (f : CuspForm (Gamma0 N) 2) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (s : SL(2, ℤ)) (τ : ℍ) :
    primitive f 1 ((γ * s) • τ) - primitive f 1 (s • τ) = f.eichlerPeriod ⟨γ, hγ⟩ := by
  rw [eichlerPeriod_eq_primitive_sub f _ (s • τ), mul_smul]

/-- The period of an element that fixes a cusp vanishes. -/
theorem eichlerPeriod_eq_zero_of_mul_eq (f : CuspForm (Gamma0 N) 2) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (s : SL(2, ℤ)) (n : ℤ) (h : γ * s = s * T ^ n) :
    f.eichlerPeriod ⟨γ, hγ⟩ = 0 := by
  obtain ⟨k, hk⟩ := exists_primitive_smul_eq f s 1
  rw [← primitive_mul_smul_sub f hγ s UpperHalfPlane.I, h, mul_smul, hk, hk, one_mul,
    primitive_T_zpow_smul, ← h, primitive_mul_left f ((comap_gamma0 N).ge hγ), sub_self]

/-- Every `γ` in `Γ₀(N)` has an integral closed symbol `m`, such that the period of `γ` is the
pairing of `m` with the periods `P_f(s)`, and likewise for functions on the cusps. -/
theorem exists_isClosedSymbol_eichlerPeriod (γ : Gamma0 N) :
    ∃ m : SL(2, ℤ) → ℤ, IsClosedSymbol (Gamma0 N) m ∧
      (∀ f : CuspForm (Gamma0 N) 2,
        symbolPairing (Gamma0 N) m (cuspPeriod f) = 6 * f.eichlerPeriod γ) ∧
      ∀ B : SL(2, ℤ) → ℤ, (∀ h ∈ Gamma0 N, ∀ s t, B (h * s) - B (h * t) = B s - B t) →
        (∀ s, B (s * T) = B s) → (∀ s, B (-s) = B s) →
        symbolPairing (Gamma0 N) m (fun s ↦ B s - B (s * S)) = 6 * (B γ - B 1) := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma0 N)
  obtain ⟨ρ, hρ⟩ := exists_S_mul_T_smul_eq
  obtain ⟨m, hm, h⟩ := exists_isClosedSymbol (by simp : (-1 : SL(2, ℤ)) ∈ Gamma0 N) γ.2
  refine ⟨m, hm, fun f ↦ ?_, fun B hB hT hneg ↦ ?_⟩
  · rw [hm.symbolPairing_cuspPeriod f hρ (comap_gamma0 N).ge,
      h (B := fun s ↦ primitive f 1 (s • ρ)) (fun s ↦ by rw [mul_smul, hρ]) fun g hg s ↦ by
        rw [sub_eq_sub_iff_sub_eq_sub, mul_assoc, primitive_mul_smul_sub f hg,
          primitive_mul_smul_sub f hg]]
    have h2 := primitive_mul_smul_sub f γ.2 1 ρ
    rw [mul_one] at h2
    simp only [h2, nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨C, hC⟩ : ∃ C : SL(2, ℤ) → ℤ,
      ∀ s, C s = B s + B (s * (S * T)) + B (s * (S * T) ^ 2) := ⟨_, fun s ↦ rfl⟩
    have h3 (s : SL(2, ℤ)) : s * (S * T) * (S * T) ^ 2 = -s := by
      rw [mul_assoc, ← pow_succ', S_mul_T_pow_three, mul_neg, mul_one]
    have h5 (s : SL(2, ℤ)) : s * (S * T) * (S * T) = s * (S * T) ^ 2 := by rw [mul_assoc, ← sq]
    rw [hm.symbolPairing_sub hB hT hneg hC, h (B := C) (fun s ↦ by
      rw [hC, hC, h3, h5, hneg]
      ring) fun g hg s ↦ ?_]
    · have h6 := hB γ γ.2 (S * T) 1
      have h7 := hB γ γ.2 ((S * T) ^ 2) 1
      rw [mul_one] at h6 h7
      rw [hC, hC, one_mul, one_mul, nsmul_eq_mul]
      push_cast
      linear_combination 2 * h6 + 2 * h7
    · have h8 := hB g hg
      simp only [hC, mul_assoc]
      linear_combination h8 (s * S) s + h8 (s * (S * (S * T))) (s * (S * T)) +
        h8 (s * (S * (S * T) ^ 2)) (s * (S * T) ^ 2)

/-- The pairing with an integral closed symbol is an element of the lattice of periods of `Γ₀(N)`.
-/
theorem exists_mem_jacobianPeriodLattice {m : SL(2, ℤ) → ℤ} (hm : IsClosedSymbol (Gamma0 N) m) :
    ∃ φ ∈ ModularCurve.jacobianPeriodLattice N, ∀ f : CuspForm (Gamma0 N) 2,
      symbolPairing (Gamma0 N) m (cuspPeriod f) = 6 * φ f := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma0 N)
  obtain ⟨ρ, hρ⟩ := exists_S_mul_T_smul_eq
  obtain ⟨B, hB⟩ : ∃ B : SL(2, ℤ) → CuspForm (Gamma0 N) 2 → ℂ,
    ∀ s f, B s f = primitive f 1 (s • ρ) := ⟨_, fun s f ↦ rfl⟩
  have hB1 {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) (s : SL(2, ℤ)) :
      B (g * s) - B s = fun f ↦ f.eichlerPeriod ⟨g, hg⟩ := by
    ext f
    rw [Pi.sub_apply, hB, hB, primitive_mul_smul_sub f hg]
  obtain ⟨b, ⟨φ, hφ, rfl⟩, hb⟩ := hm.exists_sum_smul_eq
    ((ModularCurve.jacobianPeriodLattice N).map
      (LinearMap.ltoFun ℂ (CuspForm (Gamma0 N) 2) ℂ ℂ).toAddMonoidHom)
    (B := B) (fun s ↦ by
      ext f
      rw [hB, hB, mul_smul, hρ])
    (fun g hg s ↦ ⟨_, WeightTwoPeriods.mem_jacobianPeriodLattice_iff.2 ⟨⟨g, hg⟩, rfl⟩,
      (hB1 hg s).symm⟩)
    (fun g hg s ↦ by rw [sub_eq_sub_iff_sub_eq_sub, mul_assoc, hB1 hg, hB1 hg])
  refine ⟨φ, hφ, fun f ↦ ?_⟩
  have h2 := congrFun hb f
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, hB] at h2
  rw [hm.symbolPairing_cuspPeriod f hρ (comap_gamma0 N).ge, h2]
  simp only [nsmul_eq_mul]
  change ((3 : ℕ) * ((2 : ℕ) * φ f)) = 6 * φ f
  push_cast
  ring

end ComplementaryLemmas.Haberland
