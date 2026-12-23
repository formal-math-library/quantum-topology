/-
A priori bounds of all derivatives of solutions of interpolating data with bounded velocity.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationSecondOrder
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationTimeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit

/-!
# A priori bounds along a path of frames and gradients

In the gauge of a bounded slice each order of the connection bounds the same order of the defect
of `W`, so the interior estimate along the path of frames gains one order of `W`, and the gauge
and the integral in time one of the connection.  So the slices of a solution with bounded velocity
are bounded in all orders, and with them, for moving gradients, all derivatives in time, uniformly
in the gradients with the same bounds.

* `FarTopology.InstantonClosed.exists_continuation_bound_succ`: one order more.
* `FarTopology.InstantonClosed.exists_continuation_slice_bound`: the slices in all orders.
* `FarTopology.InstantonClosed.exists_components_jet_bound`: moving gradients, uniformly.
* `FarTopology.InstantonClosed.hasUniformJetBounds_componentsField`: the same for a family.
* `FarTopology.InstantonClosed.hasFieldJetBounds_continuationField`: interpolating data.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Path

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {J : Set ℝ} (hJ : IsCompact J) {R : ℝ} (hR : 0 ≤ R)
  (hFR : ∀ s ∈ J, ∀ t, F s t = F s (max (-R) (min R t))) (K : ℕ → ℝ)

include hF hJ hR hFR

/-- **One order more.**  A bound `S` of the order `k ≥ 2` of the connection and in square mean of
`W` gives one of the order `k + 1` over a shorter interval, if one slice gains an order from its
curvature. -/
theorem exists_continuation_bound_succ {k : ℕ} (hk : 2 ≤ k) (S : ℝ) (Φ : ℝ → ℝ) {r r' δ L : ℝ}
    (hδ : 0 < δ) (hrr : r < r') (hr' : r' ≤ δ / 2) :
    ∃ C : ℝ, ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L → 0 ≤ r →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2),
      (∀ T, (∀ i, jetNorm e.toFun k (B s i) ≤ T) → ∀ i, jetNorm e.toFun (k + 1) (B s i) ≤
        Φ T * (1 + ∑ j, jetNorm e.toFun k (starCurvature e (B s) j))) →
      (∀ t ∈ Icc (a + r) (b - r), formJet e k (B t) ≤ S) →
      ∫ t in (a + r)..(b - r), formJet e k (unmovedVelocity e (F σ) B t) ^ 2 ≤ S →
        (∀ t ∈ Icc (a + r') (b - r'), formJet e (k + 1) (B t) ≤ C) ∧
          ∫ t in (a + r')..(b - r'), formJet e (k + 1) (unmovedVelocity e (F σ) B t) ^ 2 ≤ C := by
  obtain ⟨Q, hQ0, hQ⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin bracketMul k hk
  obtain ⟨c, hc0, hc⟩ := exists_formJet_velocity_le_unmoved hF hJ hR hFR k
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_formJet_velocity_le_unmoved hF hJ hR hFR (k + 1)
  obtain ⟨Γ, hΓ0, hΓ⟩ :=
    exists_integral_formJet_frameStar_le e hF hJ hR hFR k L (sub_pos.2 hrr)
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_formJet_sq_le_integral (e := e) k (L := L) hδ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_formJet_growth (e := e) (k + 1) L
  set γ := |K k| * (1 + |S|) ^ k
  set α := 6 * (Q * |S| * c) + γ * c
  set E := Γ * (((3 * (Q * |S|)) ^ 2 + 2 * α ^ 2 + 1) * |S| + 2 * γ ^ 2 * |L|)
  set Y := 3 * |Φ S| * (1 + (√(C₀ * E) + γ))
  refine ⟨√(C₁ * (Y ^ 2 + c₁ ^ 2 * E)) + E,
    fun σ hσ G G' D hG B hB hB' a b hab hbL hr hflow s hs hgain hSB hSW => ?_⟩
  have hFσ := isSmoothFramePath_member hF σ
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity hFσ hB hB'
  set W := unmovedVelocity e (F σ) B
  have hv := isSmoothPath_formVelocity hB
  have hI : Icc (a + r) (b - r) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hI' : Icc (a + r') (b - r') ⊆ Icc (a + r) (b - r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hcv : Continuous fun t => formJet e (k + 1) (formVelocity B t) ^ 2 :=
    (continuous_formJet hv _).pow 2
  have hcW : Continuous fun t => formJet e (k + 1) (W t) ^ 2 := (continuous_formJet hW _).pow 2
  have hck : Continuous fun t => formJet e k (W t) ^ 2 := (continuous_formJet hW _).pow 2
  have hcz : Continuous fun t => formJet e k (formVelocity W t) ^ 2 :=
    (continuous_formJet (isSmoothPath_formVelocity hW) k).pow 2
  have hBk : ∀ t ∈ Icc (a + r) (b - r), formJet e k (B t) ≤ |S| := fun t ht =>
    (hSB t ht).trans (le_abs_self S)
  have hγ : ∀ t ∈ Icc (a + r) (b - r),
      K k * (1 + formJet e k (B t)) ^ k ≤ γ := fun t ht =>
    mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (add_nonneg zero_le_one (formJet_nonneg _ _))
      (add_le_add le_rfl (hBk t ht)) k) (pow_nonneg (add_nonneg zero_le_one (formJet_nonneg _ _)) k)
      (abs_nonneg _)
  have hint : ∫ t in (a + r')..(b - r'),
      (formJet e (k + 1) (W t) ^ 2 + formJet e k (formVelocity W t) ^ 2) ≤ E := by
    have h := hΓ σ hσ W hW hW' (a + r) (b - r) (by linarith) (by linarith)
    rw [show a + r + (r' - r) = a + r' by ring, show b - r - (r' - r) = b - r' by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hΓ0)
    refine (intervalIntegral.integral_mono_on
      (g := fun t => ((3 * (Q * |S|)) ^ 2 + 2 * α ^ 2 + 1) * formJet e k (W t) ^ 2 + 2 * γ ^ 2)
      (by linarith) ?_ (((hck.const_mul _).add continuous_const).intervalIntegrable _ _)
      fun t ht => ?_).trans ?_
    · exact ((((continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hW).1 k).pow
        2).add ((continuous_formJet (fun i => (isSmoothPath_formVelocity hW i).sub
          ((isSmoothFamily_covAdjoint_starCovCurl (e := e)
            (isSmoothPath_matForm_frameStar e hFσ.smooth hW)).2 i)) k).pow 2)).add
              ((continuous_formJet hW k).pow 2)).intervalIntegrable _ _
    · have hv' := isConnection_formVelocity hB hB' t
      set j := formJet e k (W t)
      have hj : 0 ≤ j := formJet_nonneg _ _
      have hvj : formJet e k (formVelocity B t) ≤ c * j := hc σ hσ B hB hB' t
      have hbr : ∀ {u : Form M} {x : ℝ}, IsConnection u → formJet e k u ≤ x → ∀ i l,
          jetNorm e.toFun k (fun y => ⁅B t i y, u l y⁆) ≤ Q * |S| * x := fun hu hux i l => by
        have h := hQ (B t i) (hB' t i).1 _ (hu l).1
        simp only [bracketMul_apply] at h
        exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul
          ((jetNorm_le_formJet k (B t) i).trans (hBk t ht))
          ((jetNorm_le_formJet k _ l).trans hux)
          (jetNorm_nonneg _ _) (abs_nonneg S)) hQ0).trans_eq (mul_assoc _ _ _).symm)
      have h1 := pow_le_pow_left₀ (jetNorm_nonneg _ _)
        (jetNorm_covAdjoint_unmoved_le hFσ hG hB hB' hflow (hI ht) (hbr (hW' t) le_rfl)) 2
      have h2 : formJet e k (formVelocity W t -
          starCovCurl e 0 (matForm (frameStar e (F σ t)) (W t))) ≤ α * j + γ := by
        refine (formJet_unmovedDefect_le hFσ hG hB hB' hflow (by linarith) (hI ht)
          (hbr hv' hvj)).trans ((add_le_add le_rfl (add_le_add
            ((hG.jet k hk t _ (hB' t)).2.trans (hγ t ht))
            ((hG.deriv_jet k hk t _ _ (hB' t) hv').trans (mul_le_mul (hγ t ht) hvj
              (formJet_nonneg _ _) (by positivity))))).trans_eq ?_)
        simp only [α]
        ring
      refine (add_le_add (add_le_add h1
        ((pow_le_pow_left₀ (formJet_nonneg _ _) h2 2).trans add_sq_le)) le_rfl).trans_eq ?_
      ring
    · rw [intervalIntegral.integral_add ((hck.const_mul _).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - r - (a + r))]
      exact add_le_add (mul_le_mul_of_nonneg_left (hSW.trans (le_abs_self S)) (by positivity))
        (mul_le_mul_of_nonneg_left ((by linarith : b - r - (a + r) ≤ L).trans (le_abs_self L))
          (by positivity))
  have hint₁ : ∫ t in (a + r')..(b - r'), formJet e (k + 1) (W t) ^ 2 ≤ E :=
    (intervalIntegral.integral_mono_on (by linarith) (hcW.intervalIntegrable _ _)
      ((hcW.add hcz).intervalIntegrable _ _) fun t _ =>
        le_add_of_nonneg_right (sq_nonneg _)).trans hint
  have hs' : s ∈ Icc (a + r') (b - r') := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hWs : formJet e k (W s) ≤ √(C₀ * E) := by
    refine Real.le_sqrt_of_sq_le ((hC₀ W hW _ _ (by linarith) (by linarith) s hs').trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ hint) hC₀0))
    exact intervalIntegral.integral_mono_on (by linarith)
      ((hck.add hcz).intervalIntegrable _ _)
      ((hcW.add hcz).intervalIntegrable _ _) fun t _ => add_le_add
        (pow_le_pow_left₀ (formJet_nonneg _ _) (formJet_mono k.le_succ _) 2) le_rfl
  have hcurv : formJet e k (starCurvature e (B s)) ≤ √(C₀ * E) + γ := by
    rw [show starCurvature e (B s) = W s - G s (B s) from
      eq_sub_of_add_eq (unmovedVelocity_eq hflow (hI (hI' hs'))).symm]
    exact (formJet_sub_le k (fun i => (hW' s i).1)
      fun i => ((hG.isConnection s _ (hB' s)).1 i).1).trans
        (add_le_add hWs ((hG.jet k hk s _ (hB' s)).1.trans (hγ s (hI' hs'))))
  have hY : formJet e (k + 1) (B s) ≤ Y := by
    refine (Finset.sum_le_sum fun i _ =>
      (hgain S (fun j => (jetNorm_le_formJet k (B s) j).trans (hSB s (hI' hs'))) i).trans
        (mul_le_mul (le_abs_self (Φ S)) (add_le_add le_rfl hcurv)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => jetNorm_nonneg _ _))
          (abs_nonneg _))).trans_eq ?_
    simp [Y]
    ring
  refine ⟨fun t ht => le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le ?_) (by positivity),
    le_add_of_nonneg_of_le (Real.sqrt_nonneg _) hint₁⟩
  refine (hC₁ B hB s t (abs_le.2 ⟨by linarith [hs'.2, ht.1], by linarith [hs'.1, ht.2]⟩)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) hY 2) ?_) hC₁0)
  refine (abs_integral_le_of_mem_Icc hcv (fun t => sq_nonneg _) hs' ht).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hint₁ (sq_nonneg c₁)))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith) (hcv.intervalIntegrable _ _)
    ((hcW.const_mul _).intervalIntegrable _ _) fun u _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (formJet_nonneg _ _) (hc₁ σ hσ B hB hB' u) 2

/-- **The slices in all orders.**  A solution with velocity bounded on an interval is in one
gauge, away from the ends by `δ`, bounded in all orders of the slices, uniformly in the solution,
the gradients with constants `K` and the intervals of length at most `L`. -/
theorem exists_continuation_slice_bound (V L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Jb : ℕ → ℝ, ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, b - a ≤ L →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ m,
        formJet e m (gaugeTransform e g (B t)) ≤ Jb m := by
  obtain ⟨S, Φ, hS⟩ := exists_gauge_slice_two_le hF hJ hR hFR K |V| (abs_nonneg V) (L := L) hδ
  obtain ⟨C₂, -, hC₂⟩ :=
    exists_continuation_bound_two hF hJ hR hFR K |V| S (abs_nonneg V) (L := L) hδ
  have H : ∀ k : ℕ, ∃ r C : ℝ, 0 ≤ r ∧ r < δ / 2 ∧ ∀ σ ∈ J, ∀ G G' D,
      IsGaugeGradientPath e G G' D K →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b →
      b ≤ a + L →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ |V|) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2), formJet e 2 (B s) ≤ S →
      (∀ k, 1 ≤ k → ∀ T, (∀ i, jetNorm e.toFun k (B s i) ≤ T) →
        ∀ i, jetNorm e.toFun (k + 1) (B s i) ≤
          Φ k T * (1 + ∑ j, jetNorm e.toFun k (starCurvature e (B s) j))) →
        (∀ t ∈ Icc (a + r) (b - r), formJet e (k + 2) (B t) ≤ C) ∧
          ∫ t in (a + r)..(b - r), formJet e (k + 2) (unmovedVelocity e (F σ) B t) ^ 2 ≤ C := by
    intro k
    induction k with
    | zero =>
      exact ⟨δ / 4, C₂, by linarith, by linarith,
        fun σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hsS _ =>
          hC₂ σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hsS⟩
    | succ k ih =>
      obtain ⟨r, C, hr, hrδ, hC⟩ := ih
      obtain ⟨C', hC'⟩ := exists_continuation_bound_succ hF hJ hR hFR K (k := k + 2) (by omega) C
        (Φ (k + 2)) (r := r) (r' := (r + δ / 2) / 2) (L := L) hδ (by linarith) (by linarith)
      refine ⟨(r + δ / 2) / 2, C', by linarith, by linarith,
        fun σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hsS hgain => ?_⟩
      obtain ⟨h1, h2⟩ := hC σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hsS hgain
      exact hC' σ hσ G G' D hG B hB hB' a b hab hbL hr hflow s hs (hgain (k + 2) (by omega)) h1 h2
  choose r C hr hrδ hC using H
  refine ⟨C, fun σ hσ G G' D hG B hB hB' a b hbL hflow hVb => ?_⟩
  by_cases hab : a + 2 * δ ≤ b
  · have hVb' : ∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ |V| := fun t ht i x =>
      (hVb t ht i x).trans (le_abs_self V)
    obtain ⟨g, hg, s, hs, hsS, hgain⟩ :=
      hS σ hσ G G' D hG B hB hB' a b hab (by linarith) hflow hVb'
    obtain ⟨hgB, hv⟩ := isSmoothPath_gaugeTransform (e := e) hB hg
    refine ⟨g, hg, fun t ht m => (formJet_mono (by omega : m ≤ m + 2) _).trans
      ((hC m σ hσ G G' D hG _ hgB (fun t => isConnection_gaugeTransform e hg (hB' t)) a b hab
        (by linarith) (fun t ht => formVelocity_gaugeTransform_unmoved hG hB hB' hflow hg ht)
        (fun t ht i x => by rw [hv, norm_star_mul_mul hg]; exact hVb' t ht i x)
        s hs hsS hgain).1 t ⟨by linarith [ht.1, hrδ m], by linarith [ht.2, hrδ m]⟩)⟩
  · exact ⟨1, one_mem _, fun t ht => absurd (by linarith [ht.1, ht.2]) hab⟩

/-- **The bounds of all derivatives**: a bound of the velocity of a solution in the components of
the first frame bounds all derivatives in a gauge, uniformly in the moving gradients with the same
bounds `N`. -/
theorem exists_components_jet_bound {e' : OrientedFrame o} (P : PerturbationFamily e)
    (P' : PerturbationFamily e') (N : ℕ → ℝ) (V L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ σ ∈ J, ∀ G, IsMovingGradient P P' N G →
      ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ a b, b - a ≤ L →
      (∀ t ∈ Icc a b, formVelocity A t = componentsField e (F σ) G t (A t)) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity A t i x‖ ≤ V) →
      ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ j w i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ C j w := by
  obtain ⟨K, hK⟩ := exists_isGaugeGradientPath_moving P P' N
  obtain ⟨Jb, hJb⟩ := exists_continuation_slice_bound hF hJ hR hFR K V L hδ
  choose C hC using fun j w => exists_norm_componentsIterate_le hF hJ hR hFR P P' N Jb j w
  refine ⟨C, fun σ hσ G hGm A hA hA' a b hbL hflow hVb => ?_⟩
  obtain ⟨G', D, hG⟩ := hK G hGm
  have hfield : ∀ t B, componentsField e (F σ) G t B =
      matForm (frameStar e (F σ t)) (starCurvature e B + G t B) := fun t B => matForm_matForm _ _ _
  have hflow' : ∀ t ∈ Icc a b, formVelocity A t =
      matForm (frameStar e (F σ t)) (starCurvature e (A t) + G t (A t)) :=
    fun t ht => (hflow t ht).trans (hfield t (A t))
  obtain ⟨g, hg, hb⟩ := hJb σ hσ _ G' D hG A hA hA' a b hbL hflow' hVb
  refine ⟨g, hg, fun t ht j w i x =>
    hC j w σ hσ G hGm _ (isSmoothPath_gaugeTransform (e := e) hA hg).1
      (fun t => isConnection_gaugeTransform e hg (hA' t)) t ?_ (hb t ht) i x⟩
  filter_upwards [Icc_mem_nhds (show a < t by linarith [ht.1]) (show t < b by linarith [ht.2])]
    with u hu
  exact (formVelocity_gaugeTransform_unmoved hG hA hA' hflow' hg hu).trans (hfield u _).symm

/-- **Uniform jet bounds of moving frames and gradients**: over a compact set of parameters of
the frames and gradients with the same bounds `N`. -/
theorem hasUniformJetBounds_componentsField {e' : OrientedFrame o} (P : PerturbationFamily e)
    (P' : PerturbationFamily e') (N : ℕ → ℝ) {ι : Type*} {σ : ι → ℝ} (hσ : ∀ n, σ n ∈ J)
    {G : ι → ℝ → Form M → Form M} (hG : ∀ n, IsMovingGradient P P' N (G n)) :
    HasUniformJetBounds e fun n => componentsField e (F (σ n)) (G n) := fun V L δ hδ => by
  obtain ⟨C, hC⟩ := exists_components_jet_bound hF hJ hR hFR P P' N V L hδ
  exact ⟨C, fun n => hC _ (hσ n) _ (hG n)⟩

end Path

section Data

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The field of interpolating data in terms of `frameStar`. -/
theorem continuationField_eq_frameStar (t : ℝ) (B : Form M) : continuationField H t B =
    matForm (frameStar e (H.frame t)) (starCurvature e B + H.baseGradient t B) :=
  matForm_matForm _ _ _

/-- **The bounds of all derivatives**: a bound of the velocity of a solution in the components of
the first frame bounds all derivatives in a gauge, uniformly in the data on one path of frames
with the same bounds `N` of the extra coefficients. -/
theorem exists_continuation_jet_bound (N : ℕ → ℝ) (V L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ H₁ : Homotopy P π P' π', H₁.frame = H.frame →
      (∀ k t, ∑' i, P.weight i * |_root_.iteratedDeriv k (H₁.coeff · i) t| ≤ N k) →
      ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ a b, b - a ≤ L →
      (∀ t ∈ Icc a b, formVelocity A t = continuationField H₁ t (A t)) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity A t i x‖ ≤ V) →
      ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ j w i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ C j w := by
  obtain ⟨L', hL'⟩ := exists_isMovingGradient_baseGradient (P₀ := P) (π₀ := π) (π' := π') N
  obtain ⟨C, hC⟩ := exists_components_jet_bound (F := fun _ => H.frame)
    (isSmoothFramePath_homotopy H).const_family (isCompact_singleton (x := (0 : ℝ))) zero_le_one
    (fun _ _ => frame_eq_clamp H) P P' L' V L hδ
  refine ⟨C, fun H₁ hf hN => ?_⟩
  rw [← componentsField_homotopy H₁, hf]
  exact hC 0 rfl _ (hL' H₁ hN)

/-- **The interior bound of interpolating data.** -/
theorem hasFieldJetBounds_continuationField : HasFieldJetBounds e (continuationField H) := by
  intro V L δ hδ
  choose N hN using H.coeff_bound
  obtain ⟨C, hC⟩ := exists_continuation_jet_bound H N V L hδ
  exact ⟨C, hC H rfl fun k t => (hN k t).2⟩

end Data

end FarTopology.InstantonClosed
