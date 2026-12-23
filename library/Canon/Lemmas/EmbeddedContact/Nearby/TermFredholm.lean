/-
The operator of a linear equation on a punctured surface is Fredholm.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermOperator
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIndex
import Canon.Lemmas.FloerAnalysis.CR.RelativeBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut

/-!
# Linear equations on punctured surfaces

The operator `k ↦ dk(Y) + i dk(i Y) - B (k, dk)` from the functions of class `L²_1` to the square
integrable ones is Fredholm, if the terms of order one in `B` are small and tend to zero at the
punctures, where the terms of order zero tend to nondegenerate potentials.  The derivative of a
function has the norm of `dk(Y) + i dk(i Y)`, so on compact sets the terms of order one are small
relative to the operator without them.

## Main results

* `EmbeddedContact.isFredholm_surfaceMap_sub`: small terms of order one.
* `EmbeddedContact.isFredholm_termOperator`: the operator is Fredholm.
-/

universe u

open Complex FarFloer.Taubes Filter Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (coeFn_lpSmul lpSmul)
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hY : IsSurfaceField v σ l Y) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- **Small terms of order one** that tend to zero at the punctures. -/
theorem isFredholm_surfaceMap_sub {T : v.Domain → ℂ →L[ℝ] ℂ}
    {hT : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hY).volume}
    (hP : IsFredholm (surfaceMap hY hT)) {D : SobolevField hY →L[ℝ] SquareField hY}
    (hD : ∀ K, ∀ᵐ z ∂(surfaceMetric hY).volume, D K z = B z (0, (weakJet hY K z).2))
    (h1 : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ 1 / 2 * ‖P‖)
    (h0 : ∀ p ∈ v.punctures, ∀ ε > 0, ∀ᶠ z in 𝓝[≠] p, ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ ε * ‖P‖) :
    IsFredholm (surfaceMap hY hT - D) := by
  refine FloerAnalysis.isFredholm_sub_of_norm_le (Z := SquareField hY) hP one_half_lt_one
    fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hτ := hN.isExhaustion hY
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, 7 * δ = ε := ⟨ε / 7, by positivity, by ring⟩
  obtain ⟨R, hR⟩ := hN.exists_forall_lt fun p hp => h0 p hp δ hδ
  obtain ⟨ψ, C, hC, -, -, hc, hb, hs, hψ⟩ := hτ.exists_cutoffs
  obtain ⟨n, hn⟩ := exists_nat_ge (max R (C / δ))
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set μ := (surfaceMetric hY).volume
  set φ : surface v → ℝ := fun z => ψ n (N z)
  have hφ : IsBoundedCutoff (surfaceMetric hY).frame φ := hc n
  have hφ1 (z : surface v) (i : Fin 2) : |frameDeriv (surfaceFrame Y) i φ z| ≤ δ := by
    refine ((hb n z).2 i).trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h2 := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hn)
    nlinarith
  refine ⟨fieldMulL _ _ hT ∘L F.jetValue ∘L F.jetSmul hφ,
    (F.isCompactOperator_jetValue_jetSmul hφ (hτ.hasCompactSupport_comp (hs n))).clm_comp
      (fieldMulL _ _ hT), fun K => ?_⟩
  set J := F.jetSmul hφ K
  set j := (memLp_weakJet K).toLp
  have hj : ‖j‖ ≤ 2 * ‖K‖ := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((eLpNorm_weakJet_le_two_mul K).trans_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_norm]
  have hj' : ∀ᵐ z ∂μ, j z = weakJet hY K z := (memLp_weakJet K).coeFn_toLp
  have hJ := ae_weakJet_jetSmul hY hφ K
  have e1 : ‖D K - D J‖ ≤ 5 / 2 * δ * ‖j‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hJ, hj', hD K, hD J, Lp.coeFn_sub (D K) (D J)] with z k1 k2 k3 k4 k5
    rw [k5, Pi.sub_apply, k3, k4, k1, k2]
    set q := weakJet hY K z
    set a := frameDeriv (surfaceFrame Y) 0 φ z
    set b := frameDeriv (surfaceFrame Y) 1 φ z
    have m1 : B z (0, q.2) - B z (0, (φ z • q + (0, a • q.1, b • q.1)).2) =
        (1 - φ z) • B z (0, q.2) - B z (0, a • q.1, b • q.1) := by
      rw [← map_smul, ← map_sub, ← map_sub]
      congr 1
      ext <;> simp <;> ring
    have m2 : ‖(1 - φ z) • B z (0, q.2)‖ ≤ 2 * (δ * ‖q‖) := by
      by_cases hz : R < N z
      · have m3 : |1 - φ z| ≤ 2 := (abs_sub _ _).trans (by linarith [abs_one (α := ℝ), (hb n z).1])
        rw [norm_smul]
        exact mul_le_mul m3 ((hR z z.2 hz q.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le q)
          hδ.le)) (norm_nonneg _) zero_le_two
      · have m3 : φ z = 1 := hψ n _ ((not_lt.1 hz).trans (((le_max_left _ _).trans hn).trans
          (le_add_of_nonneg_right zero_le_one)))
        rw [m3, sub_self, zero_smul, norm_zero]
        positivity
    have m4 : ‖((a • q.1, b • q.1) : ℂ × ℂ)‖ ≤ δ * ‖q‖ := by
      refine max_le ?_ ?_ <;>
        exact (norm_smul_le _ _).trans (mul_le_mul (hφ1 z _) (norm_fst_le q) (norm_nonneg _) hδ.le)
    rw [m1]
    linarith [norm_sub_le ((1 - φ z) • B z (0, q.2)) (B z (0, a • q.1, b • q.1)),
      h1 z z.2 (a • q.1, b • q.1)]
  have e2 : ‖D J‖ ≤ 1 / 2 * ‖F.jetGradient J‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hD J] with z k1
    rw [k1]
    refine (h1 z z.2 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact max_le (PiLp.norm_apply_le (F.jetGradient J z) 0) (PiLp.norm_apply_le _ 1)
  have e3 : ‖surfaceMap hY hT J - lpSmul ℂ hφ (surfaceMap hY hT K)‖ ≤ 2 * δ * ‖j‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hJ, hj', surfaceMap_weakJet_ae hT K, surfaceMap_weakJet_ae hT J,
      Lp.coeFn_sub (surfaceMap hY hT J) (lpSmul ℂ hφ (surfaceMap hY hT K)),
      coeFn_lpSmul hφ (surfaceMap hY hT K)] with z k1 k2 k3 k4 k5 k6
    rw [k5, Pi.sub_apply, k6, k4, k3, k1, k2]
    set q := weakJet hY K z
    set a := frameDeriv (surfaceFrame Y) 0 φ z
    set b := frameDeriv (surfaceFrame Y) 1 φ z
    have m1 : (φ z • q + (0, a • q.1, b • q.1)).2.1 + I * (φ z • q + (0, a • q.1, b • q.1)).2.2 +
        T z (φ z • q + (0, a • q.1, b • q.1)).1 - φ z • (q.2.1 + I * q.2.2 + T z q.1) =
          a • q.1 + I * b • q.1 := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_zero, map_smul]
      simp only [real_smul]
      ring
    have m2 (i : Fin 2) : ‖frameDeriv (surfaceFrame Y) i φ z • q.1‖ ≤ δ * ‖q‖ :=
      (norm_smul_le _ _).trans (mul_le_mul (hφ1 z i) (norm_fst_le q) (norm_nonneg _) hδ.le)
    have m3 : ‖I * b • q.1‖ = ‖b • q.1‖ := by rw [norm_mul, norm_I, one_mul]
    rw [m1]
    linarith [norm_add_le (a • q.1) (I * b • q.1), m2 0, m2 1]
  have e4 : ‖lpSmul ℂ hφ (surfaceMap hY hT K)‖ ≤ ‖surfaceMap hY hT K‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_lpSmul hφ (surfaceMap hY hT K)] with z k1
    rw [k1, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n z).1
  have e5 : surfaceMap hY hT J = _ := F.diracOperator_eq_add J
  have e6 := norm_sub_le (surfaceMap hY hT J) (fieldMulL _ _ hT (F.jetValue J))
  rw [e5, add_sub_cancel_right, ← norm_jetGradient, ← e5] at e6
  have e7 := norm_le_norm_add_norm_sub' (D K) (D J)
  have e8 := norm_le_norm_add_norm_sub' (surfaceMap hY hT J) (lpSmul ℂ hφ (surfaceMap hY hT K))
  have e9 := mul_le_mul_of_nonneg_left hj hδ.le
  have e10 := norm_nonneg (fieldMulL _ _ hT (F.jetValue J))
  change _ ≤ _ + _ + ‖fieldMulL _ _ hT (F.jetValue J)‖
  rw [← hδε]
  linarith

/-- **The operator is Fredholm.** -/
theorem isFredholm_termOperator (hB : IsBoundedTerm v B)
    (h1 : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ 1 / 2 * ‖P‖)
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hA : ∀ p ∈ v.punctures, Ends.IsSymmetricLoop (A p) ∧
      IsNondegeneratePotential (A p) ∧ ∀ ε > 0, ∀ᶠ z in 𝓝[≠] p, ∀ q,
        ‖endTurn v p (σ p) (l p) z * B z q + A p (endCoordinate v p (σ p) z).im q.1‖ ≤ ε * ‖q‖) :
    (termOperator hY hB).IsFredholm := by
  obtain ⟨T, hT, hTA⟩ := exists_isSurfacePotential σ l fun p hp => (hA p hp).1
  have h0 (p : v.Domain) (hp : p ∈ v.punctures) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in 𝓝[≠] p, ∀ q : ℂ × ℂ × ℂ, ‖T z q.1 + B z q‖ ≤ ε * ‖q‖ := by
    filter_upwards [hTA p hp, (hA p hp).2.2 ε hε] with z h2 h3 q
    have h4 : endTurn v p (σ p) (l p) z * (T z q.1 + B z q) =
        endTurn v p (σ p) (l p) z * B z q + A p (endCoordinate v p (σ p) z).im q.1 := by
      rw [← h2, mul_add, add_comm]
      rfl
    rw [← one_mul ‖T z q.1 + B z q‖, ← norm_endTurn (l p) z, ← norm_mul, h4]
    exact h3 q
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hτ := hN.isExhaustion hY
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set μ := (surfaceMetric hY).volume
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have hc {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : W →L[ℝ] ℂ × ℂ × ℂ) :
      ContinuousOn (fun z => (B z).comp P) v.interior ∧
        ∀ z ∈ v.interior, ‖(B z).comp P‖ ≤ C * ‖P‖ :=
    ⟨hB.continuousOn.clm_comp continuousOn_const, fun z hz => ((B z).opNorm_comp_le P).trans
      (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _))⟩
  obtain ⟨D, hD⟩ := exists_termMap hY
    (hc ((ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp (.snd ℝ ℂ (ℂ × ℂ)))).1 ⟨_, (hc _).2⟩
  obtain ⟨h5, h6⟩ := hc (.inl ℝ ℂ (ℂ × ℂ))
  obtain ⟨C', hC'⟩ := hT.exists_norm_le
  have hM : MemLp (fun z : surface v => T z + (B z).comp (.inl ℝ ℂ (ℂ × ℂ))) ∞ μ :=
    memLp_top_of_bound ((hT.contMDiffOn.continuousOn.add h5).comp_continuous continuous_subtype_val
      fun z : surface v => z.2).aestronglyMeasurable _ (ae_of_all _ fun z =>
        (norm_add_le _ _).trans (add_le_add (hC' z) (h6 z z.2)))
  have h2 := isFredholm_surfaceMap_sub hY (hT.isFredholm_surfaceMap hY fun p hp => (hA p hp).2.1)
    hD h1 fun p hp ε hε => (h0 p hp ε hε).mono fun z hz P => by simpa using hz (0, P)
  have h3 : IsCompactOperator (fieldMulL μ _ hM ∘L F.jetValue) := by
    refine F.isCompactOperator_comp_jetValue hτ.contMDiff hτ.isCompact_le fun ε hε => ?_
    obtain ⟨R, hR⟩ := hN.exists_forall_lt fun p hp => h0 p hp ε hε
    refine ⟨R, fun f hf => norm_fieldMulL_apply_le hM f ?_⟩
    filter_upwards [hf] with z hz hfz
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_
    simpa using hR z z.2 (not_le.1 fun h => hfz (hz h)) (w, 0)
  have h4 : termOperator hY hB =
      surfaceMap hY (hT.memLp hY) - D + -(fieldMulL μ _ hM ∘L F.jetValue) := by
    refine ContinuousLinearMap.ext fun K => Lp.ext ?_
    have k0 := (exists_termMap hY hB.continuousOn hB.exists_norm_le).choose_spec K
    set D' := (exists_termMap hY hB.continuousOn hB.exists_norm_le).choose
    set D₀ := F.diracOperator ![.id ℝ ℂ, mulI] 0
    filter_upwards [k0, ae_diracOperator_eq hY K, hD K, surfaceMap_weakJet_ae (hT.memLp hY) K,
      coeFn_fieldMulL hM (F.jetValue K), Lp.coeFn_sub (D₀ K) (D' K),
      Lp.coeFn_sub (surfaceMap hY (hT.memLp hY) K) (D K),
      Lp.coeFn_sub (surfaceMap hY (hT.memLp hY) K - D K) (fieldMulL μ _ hM (F.jetValue K))]
      with z k1 k2 k3 k4 k5 k6 k7 k8
    have k9 : B z (weakJet hY K z) = B z ((weakJet hY K z).1, 0) + B z (0, (weakJet hY K z).2) := by
      simp [← map_add]
    have k10 : (surfaceMap hY (hT.memLp hY) - D + -(fieldMulL μ _ hM ∘L F.jetValue)) K =
      surfaceMap hY (hT.memLp hY) K - D K - fieldMulL μ _ hM (F.jetValue K) :=
        (sub_eq_add_neg _ _).symm
    have k11 : F.jetValue K z = (weakJet hY K z).1 := rfl
    rw [k10, k8, Pi.sub_apply, k7, Pi.sub_apply, k4, k3, k5, k11]
    refine k6.trans ?_
    rw [Pi.sub_apply, k2, k1, k9]
    simp
    ring
  exact h4 ▸ (FloerAnalysis.isFredholm_add_compact h2 h3.neg).1

end EmbeddedContact
