/-
The quantum dimension evaluated at a number.
-/
import Canon.Lemmas.Export.Invariant.QuantumDimensionTrace
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval

/-!
# Values of the quantum dimension

The quantum dimension in `ℚ(v)` is a Laurent polynomial with integral coefficients, so its value at
`v = ζ ^ D` is the value at `ζ` of the trace of `K_{-2ρ}` on the block.

## Main statements

* `Export.eval_quantumDim_eq_eval_quantumDimension`
-/

noncomputable section

open QuantumGroup QuantumInvariant WRT.Lie

namespace Export

/-- A substitution `X ↦ X ^ d` carries values of Laurent polynomials to values at powers. -/
theorem eval_map_of_mem_laurentRing {φ : RatFunc ℚ →+* RatFunc ℂ} {d : ℤ}
    (hφ : φ RatFunc.X = RatFunc.X ^ d) {ζ : ℂ} (hζ : ζ ≠ 0) {x : RatFunc ℚ}
    (hx : x ∈ laurentRing ℚ) :
    φ x ∈ laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) ζ (φ x) = RatFunc.eval (algebraMap ℚ ℂ) (ζ ^ d) x := by
  have hne : ∀ {y : RatFunc ℂ}, y ∈ laurentRing ℂ →
      Polynomial.eval₂ (RingHom.id ℂ) ζ (RatFunc.denom y) ≠ 0 :=
    fun hy => eval₂_denom_ne_zero_of_mem_laurentRing hy hζ
  have hne' : ∀ {y : RatFunc ℚ}, y ∈ laurentRing ℚ →
      Polynomial.eval₂ (algebraMap ℚ ℂ) (ζ ^ d) (RatFunc.denom y) ≠ 0 := by
    intro y hy h
    obtain ⟨m, q, hq⟩ := exists_denom_dvd_X_pow hy
    have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) (ζ ^ d)) hq
    rw [Polynomial.eval₂_mul, h, zero_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h1
    exact pow_ne_zero m (zpow_ne_zero d hζ) h1
  have hmon : ∀ n : ℤ,
      φ (RatFunc.X ^ n) ∈ laurentRing ℂ ∧ RatFunc.eval (RingHom.id ℂ) ζ (φ (RatFunc.X ^ n)) =
        RatFunc.eval (algebraMap ℚ ℂ) (ζ ^ d) (RatFunc.X ^ n) := by
    have hpos : ∀ n : ℕ, RatFunc.eval (algebraMap ℚ ℂ) (ζ ^ d) ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) =
        (ζ ^ d) ^ n := fun n => by
      rw [zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]
      simp
    have hC : ∀ n : ℕ, RatFunc.eval (RingHom.id ℂ) ζ ((RatFunc.X : RatFunc ℂ) ^ (n : ℤ)) =
        ζ ^ n := fun n => by
      rw [zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]
      simp
    have hQ : ∀ n : ℤ, RatFunc.eval (algebraMap ℚ ℂ) (ζ ^ d) ((RatFunc.X : RatFunc ℚ) ^ n) =
        (ζ ^ d) ^ n := by
      intro n
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [hpos, zpow_natCast]
      · have h := RatFunc.eval_mul (f := algebraMap ℚ ℂ) (a := ζ ^ d)
          (hne' (zpow_mem_laurentRing (F := ℚ) (-(m : ℤ))))
          (hne' (zpow_mem_laurentRing (F := ℚ) (m : ℤ)))
        rw [← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, RatFunc.eval_one, hpos] at h
        rw [eq_inv_of_mul_eq_one_left h.symm, ← zpow_natCast, ← zpow_neg]
    have hI : ∀ n : ℤ, RatFunc.eval (RingHom.id ℂ) ζ ((RatFunc.X : RatFunc ℂ) ^ n) = ζ ^ n := by
      intro n
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [hC, zpow_natCast]
      · have h := RatFunc.eval_mul (f := RingHom.id ℂ) (a := ζ)
          (hne (zpow_mem_laurentRing (F := ℂ) (-(m : ℤ))))
          (hne (zpow_mem_laurentRing (F := ℂ) (m : ℤ)))
        rw [← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, RatFunc.eval_one, hC] at h
        rw [eq_inv_of_mul_eq_one_left h.symm, ← zpow_natCast, ← zpow_neg]
    intro n
    rw [map_zpow₀, hφ, ← zpow_mul, hI, hQ, ← zpow_mul]
    exact ⟨zpow_mem_laurentRing _, rfl⟩
  induction hx using Subring.closure_induction with
  | mem y hy =>
    obtain ⟨n, -, rfl⟩ := hy
    exact hmon n
  | zero => simp [zero_mem]
  | one => simp [one_mem]
  | add x y hx hy ihx ihy =>
    rw [map_add, RatFunc.eval_add (f := RingHom.id ℂ) (a := ζ) (hne ihx.1) (hne ihy.1),
      RatFunc.eval_add (f := algebraMap ℚ ℂ) (a := ζ ^ d) (hne' hx) (hne' hy),
      ihx.2, ihy.2]
    exact ⟨add_mem ihx.1 ihy.1, rfl⟩
  | neg x hx ihx =>
    have hneg : ∀ {F L : Type} [Field F] [Field L] (f : F →+* L) (a : L) (z : RatFunc F),
        Polynomial.eval₂ f a (RatFunc.denom z) ≠ 0 →
        Polynomial.eval₂ f a (RatFunc.denom (-z)) ≠ 0 →
          RatFunc.eval f a (-z) = -RatFunc.eval f a z := by
      intro F L _ _ f a z h1 h2
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← RatFunc.eval_add (f := f) (a := a) h2 h1, neg_add_cancel, RatFunc.eval_zero]
    rw [map_neg, hneg _ _ _ (hne ihx.1) (hne (neg_mem ihx.1)),
      hneg _ _ _ (hne' hx) (hne' (neg_mem hx)), ihx.2]
    exact ⟨neg_mem ihx.1, rfl⟩
  | mul x y hx hy ihx ihy =>
    rw [map_mul, RatFunc.eval_mul (f := RingHom.id ℂ) (a := ζ) (hne ihx.1) (hne ihy.1),
      RatFunc.eval_mul (f := algebraMap ℚ ℂ) (a := ζ ^ d) (hne' hx) (hne' hy),
      ihx.2, ihy.2]
    exact ⟨mul_mem ihx.1 ihy.1, rfl⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}

/-- A substitution `v ↦ X ^ D` of `ℚ(v)` exists. -/
theorem exists_ringHom_X_zpow {d : ℕ} (hd : 0 < d) :
    ∃ φ : RatFunc ℚ →+* RatFunc ℂ, φ RatFunc.X = RatFunc.X ^ (d : ℤ) := by
  let g : Polynomial ℚ →+* RatFunc ℂ := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp
    ((Polynomial.expand ℂ d).toRingHom.comp (Polynomial.mapRingHom (algebraMap ℚ ℂ)))
  have hg : Function.Injective g :=
    (FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)).comp
      ((Polynomial.expand_injective hd).comp
        (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))
  refine ⟨IsFractionRing.lift hg, ?_⟩
  rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
  simp [g, RatFunc.algebraMap_X]

/-- **Values of quantum dimensions.** The trace on the block, at `ζ`, is the value of the quantum
dimension at `v = ζ ^ D`. -/
theorem eval_quantumDim_eq_eval_quantumDimension (hC : C.IsSimple)
    (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col) {μ : I → ℤ} (hμ : μ ∈ Set.range col)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) ζ (IsStrongKirbyLevel.quantumDim C ratParam ρ col μ) =
      RatFunc.eval (algebraMap ℚ ℂ) (ζ ^ C.index) (C.quantumDimension μ) := by
  classical
  have hs := not_isOfFinOrder_ratFuncX (F := ℂ)
  have hq := pow_index_pow_ne_one C ratParam hC.1 hs
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = C.index := ⟨_, Int.toNat_of_nonneg (C.index_pos hC.1).le⟩
  have hD0 : 0 < D := by
    have := C.index_pos hC.1
    omega
  obtain ⟨φ, hφ⟩ := exists_ringHom_X_zpow hD0
  have hv : φ RatFunc.X = ((ratParam ^ C.index : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    rw [hφ, ← hD, Units.val_zpow_eq_zpow_val]
    rfl
  rw [quantumDim_eq_map_quantumDimension C ratParam ρ hC hs hρ hμ hv, ← hD]
  refine (eval_map_of_mem_laurentRing hφ hζ ?_).2
  obtain ⟨a, rfl⟩ := hμ
  have hdom : C.IsDominant (col a) := hρ.nonneg hq a
  obtain ⟨N₁, ρ₁, hN, hρ₁⟩ := exists_isHighestWeightSum_const C ratParam hC.1 hq hdom
  have : Nonempty (Fin N₁) := ⟨⟨0, hN⟩⟩
  have key := quantumDim_eq_map_quantumDimension C ratParam ρ₁ hC hs hρ₁ ⟨⟨0, hN⟩, rfl⟩ hv
  rw [show IsStrongKirbyLevel.quantumDim C ratParam ρ₁ (fun _ => col a) (col a) =
    Matrix.trace (ρ₁ (Uq.K (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C)
      (-C.twoRho))) by simp [IsStrongKirbyLevel.quantumDim, Matrix.trace],
    trace_K_eq_finsum hq (hρ₁.iSup_weightVectors_eq_top hq)] at key
  have hfin : (Function.support fun η : I → ℤ =>
      (Module.finrank (RatFunc ℂ) (weightVectors C ratParam ρ₁ η) : RatFunc ℂ) *
        (((ratParam ^ C.index) ^ C.form (-C.twoRho) η : (RatFunc ℂ)ˣ) : RatFunc ℂ)).Finite := by
    refine (finite_setOf_weightVectors_ne_bot (C := C) (s := ratParam) (ρ := ρ₁) hq).subset
      fun η hη hbot => hη ?_
    beta_reduce
    rw [hbot, finrank_bot, Nat.cast_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)] at key
  rw [show C.quantumDimension (col a) = ∑ η ∈ hfin.toFinset,
      (Module.finrank (RatFunc ℂ) (weightVectors C ratParam ρ₁ η) : RatFunc ℚ) *
        RatFunc.X ^ C.form (-C.twoRho) η from φ.injective (key.symm.trans (by
      simp only [map_sum, map_mul, map_natCast, map_zpow₀, hv, Units.val_zpow_eq_zpow_val,
        Finsupp.coe_neg]))]
  exact sum_mem fun η _ => mul_mem (natCast_mem _ _) (zpow_mem_laurentRing _)

end Export

end
