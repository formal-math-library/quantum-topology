/-
The fibre map given by the pairing of a classical theory.
-/
import Canon.Lemmas.FieldTheory.BV.Coevaluation
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap

/-!
# The fibre map of the pairing

The pairing of a classical theory, with a sign depending on the degree, is a symmetric proper map
of fields that the coevaluation inverts.

## Main definitions and results

* `BVTheory.pairingMap`: the map.
* `BVTheory.sum_coevaluation_pairingMap`: the coevaluation inverts it.
* `BVTheory.isProperFieldMap_pairingMap`: it is proper.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M}

/-- The map of the fibres given by the pairing, with the sign that makes the coevaluation its
inverse. -/
def pairingMap (T : ClassicalTheory n M) : FieldOp T.bundle :=
  fun w x a => -(-1 : ℝ) ^ T.bundle.degree a * (T.pairing x).mulVec (w x) a

/-- The fibre map is symmetric. -/
theorem sum_pairingMap_mul (u v : M → Fin T.bundle.size → ℝ) (x : M) :
    ∑ a, pairingMap T u x a * v x a = ∑ a, u x a * pairingMap T v x a := by
  simp only [pairingMap, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun (T.toPairedBundle.pairing_transpose x) a) b
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h]
  by_cases hab : T.bundle.degree a + T.bundle.degree b = 1
  · rw [show T.bundle.degree b = -T.bundle.degree a + 1 by omega,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg, ← inv_zpow, zpow_one]
    norm_num
    ring
  · simp [T.pairing_eq_zero x a b hab]

/-- The coevaluation inverts the fibre map. -/
theorem sum_coevaluation_pairingMap (w : M → Fin T.bundle.size → ℝ) (x : M)
    (a : Fin T.bundle.size) :
    ∑ b, T.coevaluation x a b * pairingMap T w x b = T.bundle.projectField w x a := by
  have key : ∀ b c, T.coevaluation x a b * (-(-1 : ℝ) ^ T.bundle.degree b * T.pairing x b c) =
      (-1 : ℝ) ^ T.bundle.degree a * T.coevaluation x a b * T.pairing x b c := fun b c => by
    by_cases hab : T.bundle.degree a + T.bundle.degree b = 1
    · rw [show T.bundle.degree b = -T.bundle.degree a + 1 by omega,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg, ← inv_zpow, zpow_one]
      norm_num
      ring
    · simp [T.toPairedBundle.coevaluation_eq_zero x hab]
  simp only [pairingMap, FieldBundle.projectField, Matrix.mulVec, dotProduct,
    ← T.coevaluation_pairing x a, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  linear_combination w x c * key b c

/-- The fibre map is proper. -/
theorem isProperFieldMap_pairingMap : IsProperFieldMap (pairingMap T) := by
  refine ⟨fun u v _ _ => ?_, fun c u _ => ?_, fun m V hV => ?_, fun u _ => ?_, fun u _ => ?_,
    fun C hC => ⟨C, hC, fun u _ h0 x hx => ?_⟩, fun C hC => ⟨C, hC, fun u _ hsub x hx => ?_⟩⟩
  · funext x a
    simp [pairingMap, Matrix.mulVec_add, mul_add, -neg_mul]
  · funext x a
    simp [pairingMap, Matrix.mulVec_smul, mul_left_comm]
  · refine contMDiff_pi_space.2 fun a => contMDiff_const.mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun b _ =>
      ((T.contMDiff_pairing a b).comp contMDiff_snd).mul (contMDiff_pi_space.1 hV b)
  · have h : ∀ x, T.pairing x * T.bundle.proj x = T.pairing x := fun x => by
      conv_lhs => rw [← T.pairing_eq x, Matrix.mul_assoc, T.bundle.proj_mul_proj, T.pairing_eq x]
    funext x a
    simp [pairingMap, FieldBundle.projectField, Matrix.mulVec_mulVec, h]
  · have h : ∀ x, T.bundle.proj x * T.pairing x = T.pairing x := fun x => by
      conv_lhs => rw [← T.pairing_eq x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        T.bundle.proj_mul_proj, T.pairing_eq x]
    funext x a
    show ∑ b, T.bundle.proj x a b * (-(-1 : ℝ) ^ T.bundle.degree b *
      (T.pairing x).mulVec (u x) b) = _
    have e : ∀ b, T.bundle.proj x a b * (-(-1 : ℝ) ^ T.bundle.degree b *
        (T.pairing x).mulVec (u x) b) = -(-1 : ℝ) ^ T.bundle.degree a *
          (T.bundle.proj x a b * (T.pairing x).mulVec (u x) b) := fun b => by
      by_cases hb : T.bundle.degree a = T.bundle.degree b
      · rw [hb]; ring
      · simp [T.bundle.proj_eq_zero x a b hb]
    simp only [e, ← Finset.mul_sum, pairingMap]
    refine congrArg (-(-1 : ℝ) ^ T.bundle.degree a * ·) ?_
    show (T.bundle.proj x).mulVec ((T.pairing x).mulVec (u x)) a = _
    rw [Matrix.mulVec_mulVec, h]
  · funext a
    simp [pairingMap, (h0 x hx).eq_of_nhds]
  · funext a
    simp [pairingMap, image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)]

end BVTheory
