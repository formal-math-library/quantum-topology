/-
Regularity of a pair that is small in all powers of the twisted operator.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.PairIdentity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetProduct

/-!
# Regularity of the pair

With `B` fixed, the twisted operator of `A` and `B` is that of `B` and `B` plus a product with the
difference `A - B`.  So a field on which all powers of the twisted operator are bounded in square
mean has, with all these powers, one order more than the difference.

* `FarTopology.InstantonClosed.exists_jetNorm_pow_twistedEnd_le`: the gain of one order.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- The product of a coefficient on the left with one operator of the symbol. -/
def symbolBilin (i : Fin 3) : ℍ[ℝ] →L[ℝ] PairValue →L[ℝ] PairValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (valueMul q).comp (hessianSymbol i)
      map_add' := fun q q' => by ext p : 1; simp
      map_smul' := fun c q => by ext p : 1; simp }

/-- The product, applied. -/
theorem symbolBilin_apply (i : Fin 3) (q : ℍ[ℝ]) (p : PairValue) :
    symbolBilin i q p = valueMul q (hessianSymbol i p) := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A B : Form M}

/-- The system of `B` and `B` is the twisted operator less the products with the difference. -/
theorem systemApply_eq_twistedEnd_sub (hA : IsConnection A) (hB : IsConnection B)
    (u : QuatPairs e) :
    systemApply hessianSymbol (twistedOrder e B B) e.toFun ⇑u =
      ⇑(twistedEnd hA hB u) - ∑ i, fun x => symbolBilin i ((A i - B i) x) (u x) := by
  funext x
  rw [Pi.sub_apply, Finset.sum_apply, twistedEnd_apply hA hB u x, ← coe_twistedEnd hB hB u,
    twistedEnd_apply hB hB u x]
  simp [symbolMul_apply, symbolBilin_apply]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- A jet norm of the system of `B` and `B`, by the twisted operator and the products. -/
theorem jetNorm_systemApply_le (hA : IsConnection A) (hB : IsConnection B) (u : QuatPairs e)
    (k : ℕ) :
    jetNorm e.toFun k (systemApply hessianSymbol (twistedOrder e B B) e.toFun ⇑u) ≤
      jetNorm e.toFun k ⇑(twistedEnd hA hB u) +
        ∑ i, jetNorm e.toFun k (fun x => symbolBilin i ((A i - B i) x) (u x)) := by
  have hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
      fun x => symbolBilin i ((A i - B i) x) (u x) := fun i =>
    Manifold.contMDiff_bilin (symbolBilin i) ((hA i).1.sub (hB i).1) u.contMDiff
  rw [systemApply_eq_twistedEnd_sub hA hB u]
  refine (jetNorm_sub_le e.isFrame k (twistedEnd hA hB u).contMDiff ?_).trans
    (add_le_add le_rfl (jetNorm_sum_le e.isFrame k _ hs))
  simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ => hs i

/-- **A gain of one order**: if all powers of the twisted operator are bounded in square mean on a
field and the difference of the connections is bounded in the order `max k 1`, then all these
powers are bounded in the order `k + 1`. -/
theorem exists_jetNorm_pow_twistedEnd_le [ConnectedSpace M] (e : OrientedFrame o)
    (hB : IsConnection B) : ∀ (k : ℕ) (R : ℝ), ∃ Φ : ℕ → ℝ,
      ∀ {A : Form M} (hA : IsConnection A) (v : QuatPairs e),
        (∀ n : ℕ, ‖(twistedEnd hA hB ^ n) v‖ ≤ R) →
        (∀ i, jetNorm e.toFun (max k 1) (A i - B i) ≤ R) →
        ∀ n : ℕ, jetNorm e.toFun (k + 1) ⇑((twistedEnd hA hB ^ n) v) ≤ Φ n
  | 0, R => by
    obtain ⟨c, hc0, hc⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
      hessianSymbol_clifford (contMDiff_twistedOrder e hB hB) 0
    choose P hP0 hP using fun i : Fin 3 => exists_meanNorm_bilin_le_interp
      (V := ℍ[ℝ]) (V' := PairValue) e.isFrame finrank_euclideanSpace_fin (symbolBilin i)
    set b : ℝ := c * ((∑ i, P i) * (|R| * |R| ^ (1 / 4 : ℝ)))
    refine ⟨fun _ => 4 * (c * (|R| + |R|)) + b ^ 4, fun {A} hA v hv ha n => ?_⟩
    have hb0 : 0 ≤ b := mul_nonneg hc0 (mul_nonneg (Finset.sum_nonneg fun i _ => hP0 i)
      (by positivity))
    set u := (twistedEnd hA hB ^ n) v with hu
    set X := jetNorm e.toFun 1 ⇑u with hX
    refine le_of_le_add_mul_rpow (jetNorm_nonneg _ _) hb0 ((hc ⇑u u.contMDiff).trans ?_)
    have hu0 : meanNorm e.toFun ⇑u ≤ |R| := by
      rw [← FrameFields.norm_eq]
      exact (hv n).trans (le_abs_self R)
    have hu1 : meanNorm e.toFun ⇑(twistedEnd hA hB u) ≤ |R| := by
      rw [← FrameFields.norm_eq, hu, ← Module.End.mul_apply, ← pow_succ']
      exact (hv _).trans (le_abs_self R)
    have hi : ∀ i, jetNorm e.toFun 0 (fun x => symbolBilin i ((A i - B i) x) (u x)) ≤
        P i * (|R| * |R| ^ (1 / 4 : ℝ)) * X ^ (3 / 4 : ℝ) := fun i => by
      refine (hP i _ ((hA i).1.sub (hB i).1) _ u.contMDiff).trans ?_
      rw [mul_assoc (P i), mul_assoc |R|]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ((ha i).trans (le_abs_self R))
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg hu0 (by norm_num))
          (Real.rpow_nonneg (jetNorm_nonneg _ _) _)) ?_ (abs_nonneg R)) (hP0 i)
      exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (jetNorm_nonneg _ _) _)
    have h := (jetNorm_systemApply_le hA hB u 0).trans
      (add_le_add hu1 (Finset.sum_le_sum fun i _ => hi i))
    rw [← Finset.sum_mul, ← Finset.sum_mul] at h
    refine (mul_le_mul_of_nonneg_left (add_le_add h hu0) hc0).trans_eq ?_
    simp only [b]
    ring
  | k + 1, R => by
    obtain ⟨Φ, hΦ⟩ := exists_jetNorm_pow_twistedEnd_le e hB k R
    obtain ⟨c, hc0, hc⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
      hessianSymbol_clifford (contMDiff_twistedOrder e hB hB) (k + 1)
    choose P hP0 hP using fun i : Fin 3 => exists_jetNorm_bilin_le_interp
      (V := ℍ[ℝ]) (V' := PairValue) e.isFrame finrank_euclideanSpace_fin (symbolBilin i)
        (Nat.le_add_left 1 k)
    refine ⟨fun n => 4 * (c * (|Φ (n + 1)| + (∑ i, P i) * |R| * |Φ n| + |Φ n|)) +
      (c * ((∑ i, P i) * |R| * |Φ n| ^ (1 / 4 : ℝ))) ^ 4, fun {A} hA v hv ha n => ?_⟩
    have hP' : 0 ≤ ∑ i, P i := Finset.sum_nonneg fun i _ => hP0 i
    have hih := hΦ hA v hv fun i => (jetNorm_mono (by omega) _).trans (ha i)
    set u := (twistedEnd hA hB ^ n) v with hu
    set X := jetNorm e.toFun (k + 2) ⇑u with hX
    refine le_of_le_add_mul_rpow (jetNorm_nonneg _ _) (by positivity)
      ((hc ⇑u u.contMDiff).trans ?_)
    have hu0 : jetNorm e.toFun (k + 1) ⇑u ≤ |Φ n| := (hih n).trans (le_abs_self _)
    have hu1 : jetNorm e.toFun (k + 1) ⇑(twistedEnd hA hB u) ≤ |Φ (n + 1)| := by
      rw [hu, ← Module.End.mul_apply, ← pow_succ']
      exact (hih _).trans (le_abs_self _)
    have hi : ∀ i, jetNorm e.toFun (k + 1) (fun x => symbolBilin i ((A i - B i) x) (u x)) ≤
        P i * (|R| * (|Φ n| + |Φ n| ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ))) := fun i => by
      refine (hP i _ ((hA i).1.sub (hB i).1) _ u.contMDiff).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (add_le_add hu0 (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (jetNorm_nonneg _ _) hu0 (by norm_num))
          (Real.rpow_nonneg (jetNorm_nonneg _ _) _))) ?_ (abs_nonneg R)) (hP0 i))
      · exact ((jetNorm_mono (by omega) _).trans (ha i)).trans (le_abs_self R)
      · exact add_nonneg (jetNorm_nonneg _ _) (mul_nonneg
          (Real.rpow_nonneg (jetNorm_nonneg _ _) _) (Real.rpow_nonneg (jetNorm_nonneg _ _) _))
    have h := (jetNorm_systemApply_le hA hB u (k + 1)).trans
      (add_le_add hu1 (Finset.sum_le_sum fun i _ => hi i))
    rw [← Finset.sum_mul] at h
    refine (mul_le_mul_of_nonneg_left (add_le_add h hu0) hc0).trans_eq ?_
    ring

end FarTopology.InstantonClosed
