/-
The quasi-R-matrix on the square of the vector representation of SL₂.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionRankOne
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho

/-!
# The vector representation of `SL₂` at `q = 4`

* `ChainFactorization.SLTwoVector.V`: the vector representation over `ℚ` at `q = 2 ^ 2`.
* `ChainFactorization.SLTwoVector.finsum_flipAction_low`: for a quasi-R-matrix the sum of the
  components sends `e₁ ⊗ w` to `e₁ ⊗ w - (q - q⁻¹) e₀ ⊗ F w`, and so
  (`ChainFactorization.SLTwoVector.finsum_flipAction`) `e₁ ⊗ e₀` to
  `e₁ ⊗ e₀ - (q - q⁻¹) e₀ ⊗ e₁`.
-/

open TensorProduct QuantumGroup QuantumGroup.LusztigRep QuantumGroup.ReductiveDatum

noncomputable section

namespace ChainFactorization.SLTwoVector

/-- The root `2` of `q = 4`. -/
def root : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The form `x y / 2` and the root `2` of `q = 4`. -/
abbrev datum : RibbonDatum sl2 ℚ (root ^ 2) :=
  sl2RibbonDatum ℚ root

/-- The vector representation as an object of finite rank. -/
def V : FreeLusztigRep sl2 ℚ (root ^ 2) :=
  ⟨sl2Vector ℚ (root ^ 2), inferInstanceAs (Module.Finite ℚ (Fin 2 → ℚ)),
    inferInstanceAs (Module.Free ℚ (Fin 2 → ℚ))⟩

/-- The vector `e₀` of degree `1`. -/
def high : V.obj.V :=
  (Pi.single 0 1 : Fin 2 → ℚ)

/-- The vector `e₁` of degree `-1`. -/
def low : V.obj.V :=
  (Pi.single 1 1 : Fin 2 → ℚ)

theorem high_mem : high ∈ V.obj.weight (1 : ℤ) :=
  sl2Vector_single_zero_mem ℚ (root ^ 2) 1

theorem low_mem : low ∈ V.obj.weight (-1 : ℤ) :=
  sl2Vector_single_one_mem ℚ (root ^ 2) 1

theorem E_high (i : Fin 1) (n : ℕ) (hn : n ≠ 0) :
    V.obj.ρ (RestrictedUq.E sl2.latticeDatum ℚ (root ^ 2) i n) high = 0 :=
  sl2Vector_E_single_zero ℚ (root ^ 2) i hn

/-- The coefficient of `e₀ ⊗ e₁`. -/
def highLow : V.obj.V ⊗[ℚ] V.obj.V →ₗ[ℚ] ℚ :=
  tmulCoord (0 : Fin 2) (1 : Fin 2)

theorem highLow_low_high : highLow (low ⊗ₜ high) = 0 := by
  refine (tmulCoord_tmul (0 : Fin 2) (1 : Fin 2) (Pi.single 1 1 : Fin 2 → ℚ)
    (Pi.single 0 1 : Fin 2 → ℚ)).trans ?_
  simp

theorem highLow_high_low : highLow (high ⊗ₜ low) = 1 := by
  refine (tmulCoord_tmul (0 : Fin 2) (1 : Fin 2) (Pi.single 0 1 : Fin 2 → ℚ)
    (Pi.single 1 1 : Fin 2 → ℚ)).trans ?_
  simp

/-- The coefficient of `e₀`. -/
def highCoord : V.obj.V →ₗ[ℚ] ℚ :=
  (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)

theorem highCoord_high : highCoord high = 1 := by
  change (Pi.single 0 1 : Fin 2 → ℚ) 0 = 1
  simp

/-- The sum of the components of a quasi-R-matrix at `e₁ ⊗ w`, for a vector `w` of any object
of finite rank. -/
theorem finsum_flipAction_low
    {Θ : (Fin 1 →₀ ℤ) → RestrictedUq (RootDatum.rootLattice sl2.cartan) ℚ (root ^ 2) ⊗[ℚ]
      RestrictedUq (RootDatum.rootLattice sl2.cartan) ℚ (root ^ 2)}
    (hΘ : RestrictedUq.IsQuasiRMatrix sl2.cartan ℚ (root ^ 2) Θ)
    (W : FreeLusztigRep sl2 ℚ (root ^ 2)) (w : W.obj.V) :
    (∑ᶠ ν, flipAction V.obj W.obj (Θ ν)) (low ⊗ₜ w) =
      low ⊗ₜ w - (15 / 4 : ℚ) •
        (high ⊗ₜ[ℚ] W.obj.ρ (RestrictedUq.F sl2.latticeDatum ℚ (root ^ 2) 0 1) w) := by
  have : Module.Finite ℚ W.obj.V := W.property.1
  rw [FreeLusztigRep.finsum_flipAction_eq_comm_quasiR V W hΘ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  have h : quasiR W.obj V.obj [default] (w ⊗ₜ low) =
      w ⊗ₜ[ℚ] low - (15 / 4 : ℚ) •
        (W.obj.ρ (RestrictedUq.F sl2.latticeDatum ℚ (root ^ 2) 0 1) w ⊗ₜ[ℚ] high) := by
    refine (quasiR_sl2Vector_right_apply_tmul ℚ (root ^ 2) W.obj w
      (Pi.single 1 1 : Fin 2 → ℚ)).trans ?_
    rw [sl2Vector_E_single_one ℚ (root ^ 2) 0]
    refine congrArg (fun c : ℚ => w ⊗ₜ[ℚ] low - c •
      (W.obj.ρ (RestrictedUq.F sl2.latticeDatum ℚ (root ^ 2) 0 1) w ⊗ₜ[ℚ] high)) ?_
    simp [root]
    norm_num
  rw [h, map_sub, map_smul]
  rfl

/-- The sum of the components of a quasi-R-matrix at `e₁ ⊗ e₀`. -/
theorem finsum_flipAction
    {Θ : (Fin 1 →₀ ℤ) → RestrictedUq (RootDatum.rootLattice sl2.cartan) ℚ (root ^ 2) ⊗[ℚ]
      RestrictedUq (RootDatum.rootLattice sl2.cartan) ℚ (root ^ 2)}
    (hΘ : RestrictedUq.IsQuasiRMatrix sl2.cartan ℚ (root ^ 2) Θ) :
    (∑ᶠ ν, flipAction V.obj V.obj (Θ ν)) (low ⊗ₜ high) =
      low ⊗ₜ high - (15 / 4 : ℚ) • (high ⊗ₜ[ℚ] low) :=
  (finsum_flipAction_low hΘ V high).trans
    (congrArg (fun u => low ⊗ₜ[ℚ] high - (15 / 4 : ℚ) • (high ⊗ₜ[ℚ] u))
      (sl2Vector_F_single_zero ℚ (root ^ 2) 0))

/-- Only the degrees `1` and `-1` occur. -/
theorem weight_eq_bot {z : ℤ} (h : z ≠ 1) (h' : z ≠ -1) : V.obj.weight z = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have hc := (sl2Vector_mem_weight_iff.1 hv)
  exact funext fun j => by fin_cases j <;> [exact hc.1 h; exact hc.2 h']

/-- The components of positive degree kill the tensors whose factor in `V` is `e₁`, the legs
exchanged: `U⁻` has nothing to lower it to. -/
theorem flipAction_low
    {Θ : (Fin 1 →₀ ℤ) → RestrictedUq (RootDatum.rootLattice sl2.cartan) ℚ (root ^ 2) ⊗[ℚ]
      RestrictedUq (RootDatum.rootLattice sl2.cartan) ℚ (root ^ 2)}
    (hΘ : RestrictedUq.IsQuasiRMatrix sl2.cartan ℚ (root ^ 2) Θ) (W : LusztigRep sl2 ℚ (root ^ 2))
    (f : W.V) {ν : Fin 1 →₀ ℤ} (hν : ν ≠ 0) :
    flipAction W V.obj (Θ ν) (f ⊗ₜ[ℚ] low) = 0 := by
  classical
  by_cases hpos : 0 ≤ ν
  · obtain ⟨Θ₀, -, hd⟩ := hΘ.exists_isSpecialization sl2.isFiniteType
    obtain ⟨n, a, b, hab, -, h2⟩ := hd ν
    have h2' : Θ ν = ∑ s, RestrictedUq.ofLusztigForm _ ℚ (root ^ 2) (a s) ⊗ₜ[ℚ]
        RestrictedUq.ofLusztigForm _ ℚ (root ^ 2) (b s) := h2
    have hbot : V.obj.weight (-1 - Finsupp.linearCombination ℤ sl2.root ν) = ⊥ := by
      have h0 : 0 < ν 0 := lt_of_le_of_ne (hpos 0) fun h => hν (Finsupp.ext fun i => by
        fin_cases i; exact h.symm)
      have hr : Finsupp.linearCombination ℤ sl2.root ν = 2 * ν 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype ν (fun i a => a • sl2.root i)
          fun i => zero_smul ℤ (sl2.root i)]
        simp [sl2, mul_comm]
      exact weight_eq_bot (by omega) (by omega)
    rw [h2', map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    have ha := V.obj.ofRootLattice_neg_apply low_mem (a s) (hab s).1 (hab s).2.1
    rw [hbot, Submodule.mem_bot] at ha
    exact (congrArg (_ ⊗ₜ[ℚ] ·) ha).trans (TensorProduct.tmul_zero _ _)
  · rw [hΘ.eq_zero hpos, map_zero, LinearMap.zero_apply]

theorem twoRho : sl2.twoRho = 2 :=
  sl2_sum_twoRho_smul_root

theorem bicharacter_val (x y : ℤ) :
    ((datum.bicharacter x y : ℚˣ) : ℚ) = (2 : ℚ) ^ (x * y) := by
  rw [sl2RibbonDatum_bicharacter, Units.val_zpow_eq_zpow_val]
  rfl

end ChainFactorization.SLTwoVector

end
