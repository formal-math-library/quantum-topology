/-
Nearly vertical planes in the coordinates near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ReebLimit
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.FloerApplications.Taubes.Frames.MetricLength
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed

/-!
# Nearly vertical planes near a closed orbit

Near a closed orbit there are coordinates for all structures of a sequence that tends to that of a
symplectisation.  There the graphs of linear maps with small slopes are nearly tangent to cylinders
over trajectories of the Reeb field, uniformly.

## Main results

* `EmbeddedContact.Ends.TendstoChart.exists_forall_metricLength_lt`
-/

open Filter FarFloer.Taubes Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

/-- The structure of a fibred tube takes the height nearly to the direction of the orbit. -/
theorem IsTubeStructure.norm_apply_height_sub_le {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : IsTubeStructure K) {B : ℝ} (hB : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → ‖fderiv ℝ K p‖ ≤ B) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < 1) : ‖K p (1, 0, 0) - (0, 1, 0)‖ ≤ B * ‖p.2‖ := by
  have h1 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun w => K (p.1, w)) (f' := fun w => (fderiv ℝ K (p.1, w)).comp (.inr ℝ ℝ ℂ)) (C := B)
    (fun w _ => ((hK.contDiff.differentiable (by simp) (p.1, w)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right p.1 w)).hasFDerivWithinAt)
    (fun w hw => ((fderiv ℝ K (p.1, w)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ)).trans
        (hB _ (mem_ball_zero_iff.1 hw)))) (mem_ball_self one_pos) (mem_ball_zero_iff.2 hp)
  rw [sub_zero] at h1
  rw [← hK.apply_height p.1]
  refine ((K p - K (p.1, 0)).le_of_opNorm_le h1 (1, 0, 0)).trans_eq ?_
  simp [Prod.norm_def]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C U : Set M} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M} {o : Manifold.Orientation (𝓡 3) M}

/-- The height in a fibred chart. -/
theorem IsFibredChart.map_add_height (hΦ : IsFibredChart α X σ C K Φ) :
    0 < (σ : ℤ) * (Φ (1, 0, 0)).1 ∧
      ∀ (a : ℝ) p, Φ (p + (a, 0, 0)) = raise ((Φ (1, 0, 0)).1 * a) (Φ p) := by
  obtain ⟨γ, T, hγ, -, h1, h2⟩ := hΦ.exists_isReebOrbit
  have h3 : (Φ (1, 0, 0)).1 = (σ : ℤ) * T := by rw [h1, mul_one]
  have h4 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  rw [h3, ← mul_assoc, h4, one_mul]
  exact ⟨hγ.1, h2⟩

/-- The direction of the line in a fibred chart. -/
theorem IsFibredChart.chartDeriv_height (hΦ : IsFibredChart α X σ C K Φ) (p : ℝ × ℝ × ℂ) :
    chartDeriv Φ p (1, 0, 0) = ((Φ (1, 0, 0)).1, 0) := by
  have h1 : HasFDerivAt (fun a : ℝ => p + (a, 0, 0)) (.inl ℝ ℝ (ℝ × ℂ)) 0 :=
    (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℂ)).hasFDerivAt.const_add p
  have h2 : p + ((0 : ℝ), (0 : ℝ × ℂ)) = p := add_zero p
  have h3 (a : ℝ) := hΦ.map_add_height.2 a p
  refine Prod.ext ?_ ?_
  · have h4 := (hΦ.contMDiff.fst.contDiff.differentiable (by simp) (p + (0, 0))).hasFDerivAt.comp
      (0 : ℝ) h1
    have h5 : HasFDerivAt (fun a : ℝ => (Φ (p + (a, 0, 0))).1)
        ((Φ (1, 0, 0)).1 • ContinuousLinearMap.id ℝ ℝ) 0 := by
      simp only [h3, raise]
      exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_smul (Φ (1, 0, 0)).1).const_add (Φ p).1
    have h6 := DFunLike.congr_fun (h4.unique h5) 1
    rw [h2] at h6
    exact h6.trans (mul_one _)
  · have h4 := (hΦ.contMDiff.snd.mdifferentiable (by simp) (p + (0, 0))).hasMFDerivAt.comp
      (0 : ℝ) h1.hasMFDerivAt
    have h5 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (Φ p).2 (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun a : ℝ => (Φ (p + (a, 0, 0))).2) (.of_forall fun a => by simp only [h3, raise])
    have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h4 h5) 1
    rw [h2] at h6
    exact h6

/-- **Graphs with small slopes** near a closed orbit are nearly vertical. -/
theorem TendstoChart.exists_forall_metricLength_lt [CompactSpace M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hs : TendstoStructure α (complexStructure α J) α' X')
    (h : TendstoChart α J σ C θ U K Φ α' X' K' Φ') {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < δ → ∀ L : ℝ × ℝ →L[ℝ] ℂ, ‖L‖ ≤ δ → ∀ a ≠ 0,
        let x := (Φ' n p).2
        let w := chartDeriv (Φ' n) p (a.1, a.2, L a)
        metricLength α J x (0, w.2 - contactCovector α x w.2 • reebVector α x) <
          η * metricLength α J x w := by
  obtain ⟨B, hB⟩ := h.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ (K' 0) (0 : ℝ × ℂ))).trans (hB 0 0 (by simp)).1
  have hc0 : (Φ (1, 0, 0)).1 ≠ 0 := fun h0 => by
    have h1 := h.toIsFibredChart.map_add_height.1
    rw [h0, mul_zero] at h1
    exact h1.false
  set c := |(Φ (1, 0, 0)).1|
  have hc : 0 < c := abs_pos.2 hc0
  set κ := η * c / (2 * (1 + η))
  have hκ : 0 < κ := by positivity
  have hκc : κ * (1 + η) = η * (c / 2) := by
    simp only [κ]
    field_simp
  obtain ⟨δ, hδ, hδ1, hδB, hδB2⟩ : ∃ δ > 0, δ < 1 ∧ B * δ < κ / 4 ∧ B * (B * δ) < κ / 4 := by
    have h1 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
        ∀ᶠ δ in 𝓝[>] 0, f δ < ε := eventually_nhdsWithin_of_eventually_nhds
      ((hf.tendsto' 0 0 h0).eventually_lt_const hε)
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and ((h1 continuous_id rfl one_pos).and
      ((h1 (continuous_const_mul B) (mul_zero B) (by positivity)).and
        (h1 (by fun_prop : Continuous fun δ => B * (B * δ)) (by simp) (by positivity))))).exists
  have h1 : Tendsto (fun n => |(Φ' n (1, 0, 0)).1|) atTop (𝓝 c) := by
    have h1 := (h.tendsto (1, 0, 0) (by simp)).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact ((continuous_fst.tendsto _).comp h1).abs
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1.eventually_const_lt (half_lt_self hc), h1.eventually_lt_const
    (lt_two_mul_self hc), hs.eventually_metricLength_lt hα hJ (ε := κ / (8 * c)) (by positivity)]
    with n hn1 hn2 hn3 p hp L hL a ha
  intro x w
  set R := reebVector α x
  set D := chartDeriv (Φ' n) p
  set c' := (Φ' n (1, 0, 0)).1
  set k := K' n p.2 (1, 0, 0) - (0, 1, 0)
  have hp1 : ‖p.2.2‖ < 1 := hp.trans hδ1
  have hk : ‖k‖ ≤ B * δ := ((h.forall_isFibredChart n).norm_apply_height_sub_le (fun q hq =>
    (hB n (0, q) hq).1) hp1).trans (mul_le_mul_of_nonneg_left hp.le hB0)
  have hD1 : D (1, 0, 0) = c' • ((1 : ℝ), (0 : Space)) :=
    ((h.forall_isFibredChart n).chartDeriv_height p).trans (by simp [c'])
  have hD2 : D (K' n p.2 (1, 0, 0)) = c' • X' n x (1, 0) := by
    rw [← map_smul, ← hD1]
    exact DFunLike.congr_fun ((h.forall_isFibredChart n).chartDeriv_comp p hp1) (1, 0, 0)
  set E := (a.2 * c') • (X' n x (1, 0) - (0, R)) + D ((0, 0, L a) - a.2 • k)
  have hw : w = (c' * a.1, (c' * a.2) • R) + E := by
    have h2 : (a.1, a.2, L a) = a.1 • (1, 0, 0) + a.2 • K' n p.2 (1, 0, 0) +
        ((0, 0, L a) - a.2 • k) := by
      simp only [k, smul_sub]
      ext <;> simp
    have h3 : ((c' * a.1, (c' * a.2) • R) : ℝ × Space) =
        a.1 • c' • ((1 : ℝ), (0 : Space)) + (a.2 * c') • ((0 : ℝ), R) := by
      rw [mul_comm c', mul_comm c']
      simp
    have h4 : w = D (a.1, a.2, L a) := rfl
    rw [h4, h2, map_add, map_add, map_smul, map_smul, hD1, hD2, h3, smul_smul a.2]
    simp only [E, smul_sub]
    abel
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have ha1 : |a.1| ≤ ‖a‖ := norm_fst_le a
  have ha2 : |a.2| ≤ ‖a‖ := norm_snd_le a
  have hE : metricLength α J x E ≤ 3 / 4 * κ * ‖a‖ := by
    have h2 : metricLength α J x ((a.2 * c') • (X' n x (1, 0) - (0, R))) ≤ κ / 4 * ‖a‖ := by
      rw [metricLength_smul hα hJ, abs_mul]
      calc _ ≤ ‖a‖ * (2 * c) * (κ / (8 * c)) := by
            gcongr
            · exact Real.sqrt_nonneg _
            · exact (hn3 x).le
        _ = _ := by
            field_simp
            ring
    have h3 : ‖((0, 0, L a) : ℝ × ℝ × ℂ) - a.2 • k‖ ≤ δ * ‖a‖ + ‖a‖ * (B * δ) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine le_trans (le_of_eq ?_) (L.le_of_opNorm_le hL a)
        simp [Prod.norm_def]
      · rw [norm_smul]
        exact mul_le_mul ha2 hk (norm_nonneg k) ha0.le
    have h4 := ((hB n p hp1).2 ((0, 0, L a) - a.2 • k)).trans (mul_le_mul_of_nonneg_left h3 hB0)
    refine (metricLength_add_le hα hJ x _ _).trans ((add_le_add h2 h4).trans ?_)
    nlinarith
  have hR : contactCovector α x R = 1 := (isComplexPlane hα hJ x).apply_reeb
  have hw1 : w.1 = c' * a.1 + E.1 := by rw [hw]; rfl
  have hw2 : w.2 = (c' * a.2) • R + E.2 := by rw [hw]; rfl
  have hA : contactCovector α x w.2 = c' * a.2 + contactCovector α x E.2 := by
    rw [hw2, map_add, map_smul, hR, smul_eq_mul, mul_one]
  have h2 : metricLength α J x (0, w.2 - contactCovector α x w.2 • R) ≤ 3 / 4 * κ * ‖a‖ := by
    have h2 : w.2 - contactCovector α x w.2 • R = E.2 - contactCovector α x E.2 • R := by
      rw [hA, hw2, add_smul]
      abel
    rw [h2]
    exact (metricLength_contactPart_le hα hJ x E).trans hE
  have h3 : c / 2 * ‖a‖ ≤ metricLength α J x w + 3 / 4 * κ * ‖a‖ := by
    have h3 {r s t : ℝ} (h4 : r = c' * s + t) (h5 : |t| ≤ metricLength α J x E)
        (h6 : |r| ≤ metricLength α J x w) :
        c / 2 * |s| ≤ metricLength α J x w + 3 / 4 * κ * ‖a‖ := by
      have h7 : |c' * s| ≤ |r| + |t| := by
        rw [← add_sub_cancel_right (c' * s) t, ← h4]
        exact abs_sub r t
      rw [abs_mul] at h7
      have h8 := mul_le_mul_of_nonneg_right hn1.le (abs_nonneg s)
      linarith
    rcases le_total |a.1| |a.2| with h4 | h4
    · rw [show ‖a‖ = |a.2| from max_eq_right h4] at h3 ⊢
      exact h3 hA (abs_contactCovector_le_metricLength hα hJ x E)
        (abs_contactCovector_le_metricLength hα hJ x w)
    · rw [show ‖a‖ = |a.1| from max_eq_left h4] at h3 ⊢
      exact h3 hw1 (abs_fst_le_metricLength hα hJ x E) (abs_fst_le_metricLength hα hJ x w)
  have h4 := mul_pos hκ ha0
  have h5 : η * (c / 2 * ‖a‖) = κ * ‖a‖ + η * (κ * ‖a‖) := by
    linear_combination (-‖a‖) * hκc
  nlinarith

end EmbeddedContact.Ends
