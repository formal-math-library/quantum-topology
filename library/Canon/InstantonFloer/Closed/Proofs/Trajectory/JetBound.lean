/-
A priori bounds of all derivatives of a solution with bounded velocity.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.BootstrapBase
import Canon.InstantonFloer.Closed.Proofs.Trajectory.TimeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit

/-!
# A priori bounds from a bound of the velocity

A solution of the flow equation on an interval with velocity bounded in the supremum is, in one
gauge and away from the ends, bounded in all derivatives in time and point by constants that do
not depend on it.  In the gauge of the bounded slice each order of the connection bounds the same
order of the defect of the velocity, so the interior estimate gains one order of the velocity, and
the gauge and the integral in time one of the connection.

* `FarTopology.InstantonClosed.exists_bound_order_succ`: one order more.
* `FarTopology.InstantonClosed.exists_jet_bound`: the bounds.
* `FarTopology.InstantonClosed.hasJetBounds`: the interior bound of a single perturbation.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (N : ℝ)

/-- **One order more.**  A bound of the order `k ≥ 2` of the connection and in square mean of the
velocity gives one of the order `k + 1` over a shorter interval, if one slice gains an order from
its curvature. -/
theorem exists_bound_order_succ {k : ℕ} (hk : 2 ≤ k) (R : ℝ) (Φ : ℝ → ℝ) {r r' δ L : ℝ}
    (hδ : 0 < δ) (hrr : r < r') (hr' : r' ≤ δ / 2) :
    ∃ C : ℝ, ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L → 0 ≤ r →
      (∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t)) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2),
      (∀ S, (∀ i, jetNorm e.toFun k (B s i) ≤ S) → ∀ i, jetNorm e.toFun (k + 1) (B s i) ≤
        Φ S * (1 + ∑ j, jetNorm e.toFun k (starCurvature e (B s) j))) →
      (∀ t ∈ Icc (a + r) (b - r), formJet e k (B t) ≤ R) →
      ∫ t in (a + r)..(b - r), formJet e k (formVelocity B t) ^ 2 ≤ R →
        (∀ t ∈ Icc (a + r') (b - r'), formJet e (k + 1) (B t) ≤ C) ∧
          ∫ t in (a + r')..(b - r'), formJet e (k + 1) (formVelocity B t) ^ 2 ≤ C := by
  obtain ⟨Q, hQ0, hQ⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin bracketMul k hk
  obtain ⟨D, hD0, hD⟩ := exists_formJet_gradientDeriv_le P hk
  obtain ⟨G, hG0, hG⟩ := exists_formJet_gradient_le P hk
  obtain ⟨K, hK0, hK⟩ := exists_integral_formJet_le (e := e) k (L := L) (δ := r' - r)
    (sub_pos.2 hrr)
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_formJet_sq_le_integral (e := e) k (L := L) hδ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_formJet_growth (e := e) (k + 1) L
  have hN0 : 0 ≤ max N 0 := le_max_right N 0
  set m := (3 * (Q * |R|)) ^ 2 + (6 * (Q * |R|) + D * max N 0 * (1 + |R|) ^ k) ^ 2 + 1
  set W := K * (m * |R|)
  set Y := 3 * |Φ R| * (1 + (√(C₀ * W) + G * max N 0 * (1 + |R|) ^ k))
  refine ⟨√(C₁ * (Y ^ 2 + W)) + W, fun π hπ B hB hB' a b hab hbL hr hflow s hs hgain hRB hRv =>
    ?_⟩
  have hπ' : P.norm π ≤ max N 0 := hπ.trans (le_max_left N 0)
  set v := formVelocity B
  have hv : IsSmoothPath v := isSmoothPath_formVelocity hB
  have hv' : ∀ t, IsConnection (v t) := isConnection_formVelocity hB hB'
  have hI : Icc (a + r) (b - r) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hI' : Icc (a + r') (b - r') ⊆ Icc (a + r) (b - r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hc₁ : Continuous fun t => formJet e (k + 1) (v t) ^ 2 :=
    (continuous_formJet hv _).pow 2
  have hcz : Continuous fun t => formJet e k (formVelocity v t) ^ 2 :=
    (continuous_formJet (isSmoothPath_formVelocity hv) k).pow 2
  have hBk : ∀ t ∈ Icc (a + r) (b - r), formJet e k (B t) ≤ |R| := fun t ht =>
    (hRB t ht).trans (le_abs_self R)
  have hint : ∫ t in (a + r')..(b - r'),
      (formJet e (k + 1) (v t) ^ 2 + formJet e k (formVelocity v t) ^ 2) ≤ W := by
    have h := hK v hv (a + r) (b - r) (by linarith) (by linarith)
    rw [show a + r + (r' - r) = a + r' by ring, show b - r - (r' - r) = b - r' by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    refine (intervalIntegral.integral_mono_on (g := fun t => m * formJet e k (v t) ^ 2)
      (by linarith) ?_ ((((continuous_formJet hv k).pow 2).const_mul m).intervalIntegrable _ _)
      fun t ht => ?_).trans ?_
    · exact ((((continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).1 k).pow
        2).add ((continuous_formJet (fun i => (isSmoothPath_formVelocity hv i).sub
          ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).2 i)) k).pow 2)).add
            ((continuous_formJet hv k).pow 2)).intervalIntegrable _ _
    · have hX : 0 ≤ formJet e k (v t) := formJet_nonneg _ _
      have hq : ∀ i j, jetNorm e.toFun k (fun x => ⁅B t i x, v t j x⁆) ≤
          Q * |R| * formJet e k (v t) := fun i j => by
        have h := hQ (B t i) (hB' t i).1 (v t j) (hv' t j).1
        simp only [bracketMul_apply] at h
        refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul
          ((jetNorm_le_formJet k (B t) i).trans (hBk t ht)) (jetNorm_le_formJet k (v t) j)
          (jetNorm_nonneg _ _) (abs_nonneg R)) hQ0).trans_eq (mul_assoc _ _ _).symm)
      have h1 := pow_le_pow_left₀ (jetNorm_nonneg _ _)
        (jetNorm_covAdjoint_velocity_le P π hB hB' hflow (hI ht) hq) 2
      have h2 := pow_le_pow_left₀ (formJet_nonneg _ _)
        ((formJet_velocityDefect_le P π hB hB' hflow (by linarith) (hI ht) hq).trans
          (add_le_add le_rfl ((hD π _ _ (hB' t) (hv' t)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hπ' hD0) (pow_le_pow_left₀
              (add_nonneg zero_le_one (formJet_nonneg _ _)) (add_le_add le_rfl (hBk t ht)) k)
              (pow_nonneg (add_nonneg zero_le_one (formJet_nonneg _ _)) k)
              (mul_nonneg hD0 hN0)) hX)))) 2
      refine (add_le_add (add_le_add h1 h2) le_rfl).trans_eq ?_
      simp only [m]
      ring
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hRv.trans (le_abs_self R)) (by positivity)
  have hint₁ : ∫ t in (a + r')..(b - r'), formJet e (k + 1) (v t) ^ 2 ≤ W :=
    (intervalIntegral.integral_mono_on (by linarith) (hc₁.intervalIntegrable _ _)
      ((hc₁.add hcz).intervalIntegrable _ _) fun t _ =>
        le_add_of_nonneg_right (sq_nonneg _)).trans hint
  have hs' : s ∈ Icc (a + r') (b - r') := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hvs : formJet e k (v s) ≤ √(C₀ * W) := by
    refine Real.le_sqrt_of_sq_le ((hC₀ v hv _ _ (by linarith) (by linarith) s hs').trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ hint) hC₀0))
    exact intervalIntegral.integral_mono_on (by linarith)
      ((((continuous_formJet hv k).pow 2).add hcz).intervalIntegrable _ _)
      ((hc₁.add hcz).intervalIntegrable _ _) fun t _ => add_le_add
        (pow_le_pow_left₀ (formJet_nonneg _ _) (formJet_mono k.le_succ _) 2) le_rfl
  have hF : formJet e k (starCurvature e (B s)) ≤ √(C₀ * W) + G * max N 0 * (1 + |R|) ^ k := by
    rw [show starCurvature e (B s) = v s - P.gradient π (B s) from
      eq_sub_of_add_eq (hflow s (hI (hI' hs'))).symm]
    exact (formJet_sub_le k (fun i => (hv' s i).1)
      fun i => (P.isConnection_gradient π (hB' s) i).1).trans (add_le_add hvs
        ((hG π _ (hB' s)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hπ' hG0) (pow_le_pow_left₀
          (add_nonneg zero_le_one (formJet_nonneg _ _))
            (add_le_add le_rfl (hBk s (hI' hs'))) k)
            (pow_nonneg (add_nonneg zero_le_one (formJet_nonneg _ _)) k) (mul_nonneg hG0 hN0))))
  have hY : formJet e (k + 1) (B s) ≤ Y := by
    refine (Finset.sum_le_sum fun i _ =>
      (hgain R (fun j => (jetNorm_le_formJet k (B s) j).trans (hRB s (hI' hs'))) i).trans
        (mul_le_mul (le_abs_self (Φ R)) (add_le_add le_rfl hF)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => jetNorm_nonneg _ _))
          (abs_nonneg _))).trans_eq ?_
    simp [Y]
    ring
  refine ⟨fun t ht => le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le ?_) (by positivity),
    le_add_of_nonneg_of_le (Real.sqrt_nonneg _) hint₁⟩
  refine (hC₁ B hB s t (abs_le.2 ⟨by linarith [hs'.2, ht.1], by linarith [hs'.1, ht.2]⟩)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) hY 2) ?_) hC₁0)
  exact (abs_integral_le_of_mem_Icc hc₁ (fun t => sq_nonneg _) hs' ht).trans hint₁

/-- **A priori bounds.**  A solution of the flow equation with velocity bounded on an interval is
in one gauge, away from the ends by `δ`, bounded in all derivatives in time and along the frame,
uniformly in the solution, the perturbations of norm at most `N` and the intervals of length at
most `L`. -/
theorem exists_jet_bound (V L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ π : P.Element, P.norm π ≤ N → ∀ A : ℝ → Form M,
      IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ a b : ℝ, b - a ≤ L →
      (∀ t ∈ Icc a b, formVelocity A t = vectorField P π (A t) ∧
        ∀ i x, ‖formVelocity A t i x‖ ≤ V) →
      ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ j w i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (fun t => gaugeTransform e g (A t)) t i) x‖ ≤
          C j w := by
  obtain ⟨S, Φ, hS⟩ := exists_gauge_formJet_two_le P N |V| (abs_nonneg V) (L := L) hδ
  obtain ⟨C₂, -, hC₂⟩ := exists_bound_order_two P N |V| S (abs_nonneg V) (L := L) hδ
  have H : ∀ k : ℕ, ∃ r C : ℝ, 0 ≤ r ∧ r < δ / 2 ∧ ∀ π : P.Element, P.norm π ≤ N →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b →
      b ≤ a + L →
      (∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t) ∧
        ∀ i x, ‖formVelocity B t i x‖ ≤ |V|) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2), formJet e 2 (B s) ≤ S →
      (∀ k, 1 ≤ k → ∀ R, (∀ i, jetNorm e.toFun k (B s i) ≤ R) →
        ∀ i, jetNorm e.toFun (k + 1) (B s i) ≤
          Φ k R * (1 + ∑ j, jetNorm e.toFun k (starCurvature e (B s) j))) →
        (∀ t ∈ Icc (a + r) (b - r), formJet e (k + 2) (B t) ≤ C) ∧
          ∫ t in (a + r)..(b - r), formJet e (k + 2) (formVelocity B t) ^ 2 ≤ C := by
    intro k
    induction k with
    | zero =>
      exact ⟨δ / 4, C₂, by linarith, by linarith,
        fun π hπ B hB hB' a b hab hbL hsol s hs hS _ =>
          hC₂ π hπ B hB hB' a b hab hbL hsol s hs hS⟩
    | succ k ih =>
      obtain ⟨r, C, hr, hrδ, hC⟩ := ih
      obtain ⟨C', hC'⟩ := exists_bound_order_succ P N (k := k + 2) (by omega) C (Φ (k + 2))
        (r := r) (r' := (r + δ / 2) / 2) (L := L) hδ (by linarith) (by linarith)
      refine ⟨(r + δ / 2) / 2, C', by linarith, by linarith,
        fun π hπ B hB hB' a b hab hbL hsol s hs hsS hgain => ?_⟩
      obtain ⟨h1, h2⟩ := hC π hπ B hB hB' a b hab hbL hsol s hs hsS hgain
      exact hC' π hπ B hB hB' a b hab hbL hr (fun t ht => (hsol t ht).1) s hs
        (hgain (k + 2) (by omega)) h1 h2
  choose r C hr hrδ hC using H
  choose D hD using fun j w => exists_norm_velocityIterate_le P N C j w
  refine ⟨D, fun π hπ A hA hA' a b hbL hsol => ?_⟩
  by_cases hab : a + 2 * δ ≤ b
  · have hsol' : ∀ t ∈ Icc a b, formVelocity A t = vectorField P π (A t) ∧
        ∀ i x, ‖formVelocity A t i x‖ ≤ |V| := fun t ht =>
      ⟨(hsol t ht).1, fun i x => ((hsol t ht).2 i x).trans (le_abs_self V)⟩
    obtain ⟨g, hg, s, hs, hsS, hgain⟩ := hS π hπ A hA hA' a b hab (by linarith) hsol'
    obtain ⟨hB, hv⟩ := isSmoothPath_gaugeTransform (e := e) hA hg
    have hB' : ∀ t, IsConnection (gaugeTransform e g (A t)) := fun t =>
      isConnection_gaugeTransform e hg (hA' t)
    have hflow : ∀ t ∈ Icc a b, formVelocity (fun t => gaugeTransform e g (A t)) t =
        vectorField P π (gaugeTransform e g (A t)) ∧
          ∀ i x, ‖formVelocity (fun t => gaugeTransform e g (A t)) t i x‖ ≤ |V| := fun t ht =>
      ⟨formVelocity_gaugeTransform_of_mem P π hA hA' hg (hsol' t ht).1, fun i x => by
        rw [hv, norm_star_mul_mul hg]; exact (hsol' t ht).2 i x⟩
    refine ⟨g, hg, fun t ht j w i x => ?_⟩
    refine hD j w π hπ _ hB hB' t ?_ (fun m => ?_) i x
    · filter_upwards [Icc_mem_nhds (show a < t by linarith [ht.1]) (show t < b by linarith [ht.2])]
        with u hu
      exact (hflow u hu).1
    · refine (formJet_mono (by omega : m ≤ m + 2) _).trans
        ((hC m π hπ _ hB hB' a b hab (by linarith) hflow s hs hsS hgain).1 t ⟨?_, ?_⟩)
      · linarith [ht.1, hrδ m]
      · linarith [ht.2, hrδ m]
  · exact ⟨1, one_mem _, fun t ht => absurd (by linarith [ht.1, ht.2]) hab⟩

/-- **The interior bound**: a bound of the velocity of a solution for one perturbation bounds all
derivatives in a gauge. -/
theorem hasJetBounds (π : P.Element) : HasJetBounds P π := fun V L δ hδ => by
  obtain ⟨C, hC⟩ := exists_jet_bound P (P.norm π) V L hδ
  exact ⟨C, fun A hA hA' a b hab hflow hV =>
    hC π le_rfl A hA hA' a b hab fun t ht => ⟨hflow t ht, hV t ht⟩⟩

end FarTopology.InstantonClosed
