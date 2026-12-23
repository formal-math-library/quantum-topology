/-
Continuity of the bracket and of the cocycles of a loop algebra.
-/
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center

/-!
# Continuity of the bracket of a loop algebra

The subspaces `t^n 𝔤[[t]]` are the neighbourhoods of zero of a topology on `𝔤((t))`.  The bracket with
a loop is continuous at zero, and the cocycles `Res Φ(du, w)` vanish near zero.

## Main results

* `ComplementaryLemmas.exists_lie_mem_congruence`: both statements.
-/

universe u v

open LieAlgebra LaurentSeries
open scoped TensorProduct

namespace ComplementaryLemmas

variable (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]

theorem congruence_antitone [CharZero k] : Antitone (FormalLoopAlgebra.congruence k g) := by
  rintro m n h _ ⟨v, rfl⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(LinearMap.mulLeft k (PowerSeries.X ^ l : PowerSeries k)).rTensor g v, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  congr 2
  refine LinearMap.ext fun p => ?_
  have h1 : (algebraMap (PowerSeries k) (LaurentSeries k)) (PowerSeries.X ^ l) =
      HahnSeries.single (l : ℤ) 1 := by
    rw [map_pow, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]
    simp
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    IsScalarTower.coe_toAlgHom', map_mul, h1, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
    Nat.cast_add]

/-- The residue of `f da` is zero if `a` has a zero of higher order than the pole of `f`. -/
theorem residuePairing_eq_zero {m N : ℤ} {a f : LaurentSeries k} (ha : ∀ i < m, a.coeff i = 0)
    (hf : ∀ j < -N, f.coeff j = 0) (h : N < m) : residuePairing k a f = 0 := by
  change (eulerDerivation k a * f).coeff 0 = 0
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hij' := (Finset.mem_antidiagonal.1 hij).2.2
  rcases lt_or_ge ij.1 m with h1 | h1
  · refine mul_eq_zero_of_left ?_ _
    change (ij.1 : k) * a.coeff ij.1 = 0
    rw [ha _ h1, mul_zero]
  · exact mul_eq_zero_of_right _ (hf _ (by omega))

variable [CharZero k]

/-- The bracket with a loop is continuous at zero, and so are the cocycles. -/
theorem exists_lie_mem_congruence (w : formalLoopAlgebra k g) (n : ℕ) :
    ∃ m, ∀ u ∈ FormalLoopAlgebra.congruence k g m, ⁅u, w⁆ ∈ FormalLoopAlgebra.congruence k g n ∧
      ∀ Φ : LinearMap.BilinForm k g, (residuePairing k).tmul Φ u w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun u _ => ⟨by rw [loop_lie_zero]; exact zero_mem _, fun Φ => map_zero _⟩⟩
  | add w w' hw hw' =>
    obtain ⟨m, hm⟩ := hw
    obtain ⟨m', hm'⟩ := hw'
    refine ⟨max m m', fun u hu => ?_⟩
    have h := hm u (congruence_antitone k g (le_max_left m m') hu)
    have h' := hm' u (congruence_antitone k g (le_max_right m m') hu)
    exact ⟨by rw [loop_lie_add]; exact add_mem h.1 h'.1,
      fun Φ => by rw [map_add, h.2, h'.2, add_zero]⟩
  | tmul f y =>
    obtain ⟨⟨q, _, N, rfl⟩, hq⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries k)) f
    have hX (l : ℕ) : algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X ^ l) =
        HahnSeries.single (l : ℤ) 1 := by
      rw [map_pow, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]
      simp
    rw [hX] at hq
    refine ⟨n + N + 1, ?_⟩
    rintro _ ⟨v, rfl⟩
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, loop_zero_lie]
      exact ⟨zero_mem _, fun Φ => by rw [map_zero, LinearMap.zero_apply]⟩
    | add v v' hv hv' =>
      rw [map_add, loop_add_lie]
      exact ⟨add_mem hv.1 hv'.1, fun Φ => by
        rw [map_add, LinearMap.add_apply, hv.2, hv'.2, add_zero]⟩
    | tmul p x =>
      refine ⟨⟨(PowerSeries.X * p * q) ⊗ₜ ⁅x, y⁆, ?_⟩, fun Φ => ?_⟩
      · rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ExtendScalars.bracket_tmul]
        congr 1
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
          IsScalarTower.coe_toAlgHom', map_mul, ← hq]
        have h1 := hX 1
        rw [pow_one] at h1
        have h2 : HahnSeries.single ((n + N + 1 : ℕ) : ℤ) (1 : k) = HahnSeries.single (n : ℤ) 1 *
            HahnSeries.single (1 : ℤ) 1 * HahnSeries.single (N : ℤ) 1 := by
          rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
            show ((n + N + 1 : ℕ) : ℤ) = n + 1 + N by push_cast; ring]
        rw [h1, h2, Nat.cast_one]
        ring
      · rw [LinearMap.rTensor_tmul, LinearMap.BilinForm.tmul, LinearMap.BilinForm.tensorDistrib_tmul]
        refine mul_eq_zero_of_right _ (residuePairing_eq_zero k (m := n + N + 1) (N := N)
          (fun i hi => ?_) (fun j hj => ?_) (by omega))
        · change (HahnSeries.single ((n + N + 1 : ℕ) : ℤ) 1 * (p : LaurentSeries k)).coeff i = 0
          rw [← sub_add_cancel i ((n + N + 1 : ℕ) : ℤ), HahnSeries.coeff_single_mul_add,
            PowerSeries.coeff_coe, if_pos (by push_cast; omega), mul_zero]
        · have h := congrArg (fun s => HahnSeries.coeff s (j + N)) hq
          dsimp only at h
          rw [HahnSeries.coeff_mul_single_add, mul_one] at h
          exact h.trans ((PowerSeries.coeff_coe q _).trans (if_pos (by omega)))

/-- The critical form is invariant. -/
theorem kacMoodyForm_lieInvariant [FiniteDimensional k g] : (kacMoodyForm k g).lieInvariant g :=
  fun x y z => by
    simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg]

/-- The critical form is symmetric. -/
theorem kacMoodyForm_isSymm [FiniteDimensional k g] : (kacMoodyForm k g).IsSymm :=
  ⟨fun x y => by
    simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

end ComplementaryLemmas
