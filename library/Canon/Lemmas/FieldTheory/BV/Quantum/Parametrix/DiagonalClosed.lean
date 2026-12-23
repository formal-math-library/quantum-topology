/-
The kernel of the identity under the differential and a gauge fixing operator.
-/
import Canon.Lemmas.FieldTheory.BV.Coevaluation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Pairs
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose

/-!
# The kernel of the identity under operators of odd degree

The inverse of the pairing on the diagonal sees an operator of odd degree that is adjoint to itself
for the pairing up to a factor in the same way in both places, up to the factor.  As the
differential of a classical theory is skew, it is killed by `Q ⊗ 1 + 1 ⊗ Q`; as a gauge fixing
operator is self adjoint, `Q^GF ⊗ 1` and `1 ⊗ Q^GF` agree on it.

## Main results

* `BVTheory.ClassicalTheory.diagonalIntegral_applyAt_one`: the general statement.
* `BVTheory.ClassicalTheory.sum_diagonalIntegral_applyAt`: the differential.
* `BVTheory.GaugeFixing.diagonalIntegral_applyAt_one`: a gauge fixing operator.
-/

open scoped Manifold ContDiff
open MeasureTheory Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : ClassicalTheory n M)

/-- The coevaluation followed by the pairing is the sign times the projection. -/
theorem ClassicalTheory.coevaluation_mul_pairing (x : M) (a c : Fin T.bundle.size) :
    ∑ b, T.coevaluation x a b * T.pairing x b c =
      (-1 : ℝ) ^ T.bundle.degree a * T.bundle.proj x a c := by
  rw [← T.coevaluation_pairing x a c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul,
    (even_two_mul _).neg_one_zpow, one_mul]

/-- The pairing followed by the coevaluation is minus the sign times the projection. -/
theorem ClassicalTheory.pairing_mul_coevaluation (x : M) (a c : Fin T.bundle.size) :
    ∑ b, T.pairing x a b * T.coevaluation x b c =
      -((-1 : ℝ) ^ T.bundle.degree c * T.bundle.proj x a c) := by
  have hω : ∀ b, T.pairing x a b = -T.pairing x b a := fun b =>
    congrFun (congrFun (T.toPairedBundle.pairing_transpose x) b) a
  simp only [hω, T.toPairedBundle.coevaluation_swap x c, neg_mul, Finset.sum_neg_distrib,
    mul_comm (T.pairing x _ a)]
  rw [T.coevaluation_mul_pairing, show T.bundle.proj x c a = T.bundle.proj x a c from
    congrFun (congrFun (T.bundle.proj_transpose x) a) c]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

/-- **The kernel of the identity under an operator of odd degree** that is adjoint to itself for the
pairing up to a factor `ε`: its transpose has the same effect in both places up to `ε`. -/
theorem ClassicalTheory.diagonalIntegral_applyAt_one {d : ℤ} (hd : Odd d) {A : FieldOp T.bundle}
    (hA : IsFieldOperator d A) (ε : ℝ)
    (hadj : ∀ (p : ℤ) (u v : M → Fin T.bundle.size → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v → HasCompactSupport v →
      (∀ x a, T.bundle.degree a ≠ p → u x a = 0) →
        pairingIntegral T.density T.pairing (A u) v =
          ε * (-1 : ℝ) ^ p * pairingIntegral T.density T.pairing u (A v))
    {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    diagonalIntegral T.density T.coevaluation (applyAt 1 (BVTheory.transpose T.density A) 1 t) =
      ε * diagonalIntegral T.density T.coevaluation
        (applyAt 1 (BVTheory.transpose T.density A) 0 t) := by
  classical
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have hB := hA.isFieldOperator_transpose hμ
  have hBt := hA.isTranspose_transpose hμ
  obtain ⟨r, hr⟩ := hA.isDiffOp
  obtain ⟨r', hr'⟩ := hB.isDiffOp
  set B := BVTheory.transpose T.density A
  have hD := isTestFunctional_diagonalIntegral hμ (E := T.bundle) T.contMDiff_coevaluation
    T.coevaluation_eq
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul]
  refine ((hD.comp_applyAt hB 1 1).add ((hD.comp_applyAt hB 1 0).const_smul
    (-ε))).eq_zero_of_forall_pairKernel (fun u v hu huc hv hvc => ?_) ht
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, applyAt_zero_pairKernel hr' 1 hu,
    applyAt_one_pairKernel hr' u hv]
  let C : (M → Fin T.bundle.size → ℝ) → M → Fin T.bundle.size → ℝ :=
    fun w x a => ∑ b, T.coevaluation x a b * w x b
  have hCs : ∀ {w}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (C w) := fun hw =>
    contMDiff_pi_space.2 fun a => contMDiff_finsetSum fun b _ =>
      (T.contMDiff_coevaluation a b).mul (contMDiff_pi_space.1 hw b)
  have hCc : ∀ {w}, HasCompactSupport w → HasCompactSupport (C w) := fun hw =>
    hw.mono fun x hx h0 => hx (funext fun a => by simp [C, h0])
  have hdiag : ∀ p q : M → Fin T.bundle.size → ℝ,
      diagonalIntegral T.density T.coevaluation (pairKernel p q : Kernel T.bundle 2) =
        ∫ x, ∑ a, p x a * C q x a ∂T.density := fun p q => by
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
    simp [C, pairKernel, Finset.mul_sum, mul_left_comm]
  have hswap : ∀ (p q : M → Fin T.bundle.size → ℝ) x,
      ∑ a, p x a * C q x a = ∑ a, C p x a * q x a := fun p q x => by
    simp only [C, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [T.toPairedBundle.coevaluation_swap x a b]
    ring
  let J : (M → Fin T.bundle.size → ℝ) → M → Fin T.bundle.size → ℝ :=
    fun w x a => (-1 : ℝ) ^ T.bundle.degree a * w x a
  have hJs : ∀ {w}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (J w) := fun hw =>
    contMDiff_pi_space.2 fun a => contMDiff_const.mul (contMDiff_pi_space.1 hw a)
  have hJc : ∀ {w}, HasCompactSupport w → HasCompactSupport (J w) := fun hw =>
    hw.mono fun x hx h0 => hx (funext fun a => by simp [J, h0])
  show diagonalIntegral _ _ (pairKernel (J u) (B v) : Kernel T.bundle 2) +
    -ε * diagonalIntegral _ _ (pairKernel (B u) v : Kernel T.bundle 2) = 0
  rw [hdiag, hdiag]
  have e0 : ∫ x, ∑ a, B u x a * C v x a ∂T.density =
      ∫ x, ∑ a, u x a * A (C v) x a ∂T.density := by
    rw [integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => mul_comm _ _),
      ← hBt.2 (C v) u (hCs hv) (hCc hvc) hu huc]
    exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => mul_comm _ _)
  have e1 : ∫ x, ∑ a, J u x a * C (B v) x a ∂T.density =
      ∫ x, ∑ a, A (C (J u)) x a * v x a ∂T.density := by
    simp only [hswap]
    exact (hBt.2 (C (J u)) v (hCs (hJs hu)) (hCc (hJc huc)) hv hvc).symm
  rw [e0, e1]
  -- one component at a time
  let w : Fin T.bundle.size → M → Fin T.bundle.size → ℝ :=
    fun c x a => if a = c then u x a else 0
  have hw : ∀ c, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (w c) := fun c =>
    contMDiff_pi_space.2 fun a => by
      by_cases ha : a = c
      · simp only [w, if_pos ha]
        exact contMDiff_pi_space.1 hu a
      · simp only [w, if_neg ha]
        exact contMDiff_const
  have hwc : ∀ c, HasCompactSupport (w c) := fun c =>
    huc.mono fun x hx h0 => hx (funext fun a => by simp [w, h0])
  have hQs := hr.contMDiff_apply
  have hint : ∀ {p q : M → Fin T.bundle.size → ℝ}, Continuous p → HasCompactSupport p →
      Continuous q → Integrable (fun x => ∑ a, p x a * q x a) T.density := fun hp hpc hq =>
    integrable_sum_mul hp hpc hq
  have hterm : ∀ c, ∫ x, ∑ a, A (C (J (w c))) x a * v x a ∂T.density +
      -ε * ∫ x, ∑ a, w c x a * A (C v) x a ∂T.density = 0 := fun c => by
    set p := 1 - T.bundle.degree c
    have hhom : ∀ x a, T.bundle.degree a ≠ p → C (w c) x a = 0 := fun x a ha => by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = c
      · rw [T.toPairedBundle.coevaluation_eq_zero x (by rw [hb]; omega), zero_mul]
      · simp [w, hb]
    have h := hadj p (C (w c)) (C v) (hCs (hw c)) (hCc (hwc c)) (hCs hv) (hCc hvc) hhom
    have hZ : ∀ x a, (-1 : ℝ) ^ T.bundle.degree a * A (C (w c)) x a =
        (-1 : ℝ) ^ T.bundle.degree c * A (C (w c)) x a := fun x a => by
      by_cases ha : T.bundle.degree a = p + d
      · obtain ⟨k, hk⟩ := hd
        rw [ha, show p + d = T.bundle.degree c + 2 * (1 - T.bundle.degree c + k) by omega,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), (even_two_mul _).neg_one_zpow, mul_one]
      · rw [hA.apply_eq_zero _ (hCs (hw c)) a x fun y b hb => hhom y b (by omega)]
        simp
    have hL : pairingIntegral T.density T.pairing (A (C (w c))) (C v) =
        -((-1 : ℝ) ^ T.bundle.degree c *
          ∫ x, ∑ a, A (C (w c)) x a * v x a ∂T.density) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (.of_forall fun x => ?_)
      set Z := A (C (w c)) x with hZdef
      calc ∑ a, ∑ b, Z a * T.pairing x a b * C v x b
          = ∑ a, Z a * ∑ e, (∑ b, T.pairing x a b * T.coevaluation x b e) * v x e := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [C, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring
        _ = -∑ e, ((-1 : ℝ) ^ T.bundle.degree e *
              ∑ a, T.bundle.proj x e a * Z a) * v x e := by
            simp only [T.pairing_mul_coevaluation, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_neg_distrib]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
            rw [show T.bundle.proj x e a = T.bundle.proj x a e from
              congrFun (congrFun (T.bundle.proj_transpose x) a) e]
            ring
        _ = -((-1 : ℝ) ^ T.bundle.degree c * ∑ a, Z a * v x a) := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [show ∑ a, T.bundle.proj x e a * Z a = Z e from
              congrFun (congrFun (hA.projectField_apply _ (hCs (hw c))) x) e, hZdef, hZ]
            ring
    have hR : pairingIntegral T.density T.pairing (C (w c)) (A (C v)) =
        (-1 : ℝ) ^ T.bundle.degree c * ∫ x, ∑ a, w c x a * A (C v) x a ∂T.density := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      set Y := A (C v) x with hYdef
      calc ∑ a, ∑ b, C (w c) x a * T.pairing x a b * Y b
          = ∑ e, w c x e * ∑ b, (∑ a, T.coevaluation x e a * T.pairing x a b) * Y b := by
            simp only [C, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [T.toPairedBundle.coevaluation_swap x e a]
            ring
        _ = ∑ e, w c x e * ((-1 : ℝ) ^ T.bundle.degree e * Y e) := by
            simp only [T.coevaluation_mul_pairing, mul_assoc, ← Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [show ∑ b, T.bundle.proj x e b * Y b = Y e from
              congrFun (congrFun (hA.projectField_apply _ (hCs hv)) x) e]
        _ = (-1 : ℝ) ^ T.bundle.degree c * ∑ a, w c x a * Y a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : e = c
            · rw [he]; ring
            · simp [w, he]
    have hJw : J (w c) = (-1 : ℝ) ^ T.bundle.degree c • w c := by
      funext x a
      by_cases ha : a = c
      · subst ha; simp [J]
      · simp [J, w, ha]
    have hC : C (J (w c)) = (-1 : ℝ) ^ T.bundle.degree c • C (w c) := by
      rw [hJw]
      funext x a
      simp [C, Finset.mul_sum, mul_left_comm]
    rw [hL, hR, show (-1 : ℝ) ^ p = -(-1 : ℝ) ^ T.bundle.degree c by
      rw [show p = -T.bundle.degree c + 1 by omega, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        zpow_neg, ← inv_zpow]; norm_num] at h
    simp only [hC, hr.map_smul _ _ (hCs (hw c)), Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, integral_const_mul]
    have h1 : (-1 : ℝ) ^ T.bundle.degree c * (-1 : ℝ) ^ T.bundle.degree c = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, (even_two_mul _).neg_one_zpow]
    linear_combination -h +
      ε * (∫ x, ∑ a, w c x a * A (C v) x a ∂T.density) * h1
  have hu1 : ∀ x a, ∑ c, w c x a = u x a := fun x a => by simp [w]
  have hu2 : A (C (J u)) = ∑ c, A (C (J (w c))) := by
    rw [← hr.map_sum _ fun c _ => hCs (hJs (hw c))]
    congr 1
    funext x a
    simp only [Finset.sum_apply, C, J]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hu1]
  calc _ = (∑ c, ∫ x, ∑ a, A (C (J (w c))) x a * v x a ∂T.density) +
        -ε * ∑ c, ∫ x, ∑ a, w c x a * A (C v) x a ∂T.density := by
        rw [← integral_finsetSum _ fun c _ => hint (hw c).continuous (hwc c)
            (hQs _ (hCs hv)).continuous,
          ← integral_finsetSum _ fun c _ => hint (hQs _ (hCs (hJs (hw c)))).continuous
            ((hCc (hJc (hwc c))).of_isClosed_subset (isClosed_tsupport _)
              (hr.tsupport_apply_subset (hCs (hJs (hw c))))) hv.continuous]
        refine congrArg₂ (· + ·) (integral_congr_ae (.of_forall fun x => ?_))
          (congrArg (-ε * ·) (integral_congr_ae (.of_forall fun x => ?_)))
        · simp only [hu2, Finset.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
        · simp only [← hu1, Finset.sum_mul]
          exact Finset.sum_comm
    _ = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun c _ => hterm c

/-- **The kernel of the identity is closed.** -/
theorem ClassicalTheory.sum_diagonalIntegral_applyAt {t : Kernel T.bundle 2}
    (ht : IsTestKernel t) :
    ∑ i, diagonalIntegral T.density T.coevaluation
      (applyAt 1 (BVTheory.transpose T.density T.differential) i t) = 0 := by
  rw [Fin.sum_univ_two, T.diagonalIntegral_applyAt_one odd_one T.isEllipticComplex.isFieldOperator
    (-1) (fun p u v hu huc hv hvc h => by rw [T.pairing_differential p u v hu huc hv hvc h]; ring)
    ht]
  ring

/-- **A gauge fixing operator has the same effect on the kernel of the identity in both places.** -/
theorem GaugeFixing.diagonalIntegral_applyAt_one {T : ClassicalTheory n M} (G : GaugeFixing T)
    {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    diagonalIntegral T.density T.coevaluation (applyAt 1 (BVTheory.transpose T.density G.op) 1 t) =
      diagonalIntegral T.density T.coevaluation
        (applyAt 1 (BVTheory.transpose T.density G.op) 0 t) := by
  rw [T.diagonalIntegral_applyAt_one (by decide) G.isFieldOperator 1
    (fun p u v hu huc hv hvc h => by
      rw [G.pairing_op p u v hu huc hv hvc h, one_mul]) ht, one_mul]

end BVTheory
