/-
The velocity of limits of solutions of paths of frames and perturbations is bounded next to a bad
time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationForcing
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeResidual
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SlabBound

/-!
# Next to a bad time along paths of frames and perturbations

In the components of the moving frames the squared velocity and defect of a solution of a path of
frames and perturbations form a family with the inequalities of a velocity, with constants of the
bounds of the paths.  The defect is bounded by the velocity, a constant and the derivative of the
gradient, whose mass on short intervals of time is small.  So limits in gauges on either side of a
bad time, of solutions for a bounded sequence of converging paths, have bounded velocity next to it.

## Main results

* `FarTopology.InstantonClosed.exists_path_crossing_bound`: the bound on either side.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Components

variable {F : ℝ → OrientedFrame o} (hs : IsSmoothFramePath e F) {B : ℝ → Form M}
  (hB : IsSmoothPath B)

include hs hB in
/-- The defect from the derivatives of the components in the fixed frame. -/
theorem movingDefect_pathMatrix (t : ℝ) :
    movingDefect e F (fun s => matForm (pathMatrix e F s) (B s)) t =
      matForm (matrixVelocity (pathMatrix e F) t) (formVelocity B t) +
        matForm (pathMatrix e F t) (formVelocity (formVelocity B) t) -
          matForm (cofactorField e (F t)) (formVelocity (fun s => starCurvature e (B s)) t) := by
  set A := fun s => matForm (pathMatrix e F s) (B s)
  have h : formVelocity (movingVelocity e F A) t =
      matForm (matrixVelocity (pathMatrix e F) t) (formVelocity B t) +
        matForm (pathMatrix e F t) (formVelocity (formVelocity B) t) := by
    rw [show movingVelocity e F A = fun s => matForm (pathMatrix e F s) (formVelocity B s) from
      funext fun s => by rw [movingVelocity, fixedComponents_pathMatrix]]
    exact funext fun a => funext fun x =>
      (hasDerivAt_matForm hs.smooth (isSmoothPath_formVelocity hB) t a x).deriv
  rw [movingDefect, h, starCovCurl_movingVelocity hs (isSmoothPath_matForm hs.smooth hB),
    fixedComponents_pathMatrix]

end Components

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (P : PerturbationFamily e)

/-- **The powers of the defect on a slice** are bounded by those of the velocity, with one constant
of the bounds of the paths. -/
theorem exists_lintegral_movingDefect_pow_le (C₀ N : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (F : ℝ → OrientedFrame o) (σ : ℝ → P.Element) G, IsFramePathBounded e F C₀ →
    IsElementPath P σ G N → ∀ {B : ℝ → Form M},
    IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ {O : Set ℝ}, IsOpen O →
    (∀ s ∈ O, formVelocity B s = componentsField e F G s (B s)) → ∀ t ∈ O, ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (velocityDensity
          (movingDefect e F (fun s => matForm (pathMatrix e F s) (B s)) t) x ^ (k + 1))
          ∂Manifold.frameVolume e.toFun ≤
        ENNReal.ofReal (K ^ (k + 1)) * ∫⁻ x, ENNReal.ofReal (max (velocityDensity
          (matForm (pathMatrix e F t) (formVelocity B t)) x) 1 ^ (k + 1))
            ∂Manifold.frameVolume e.toFun := by
  obtain ⟨C, hC, hdef⟩ := exists_velocityDensity_movingDefect_le P C₀ N
  obtain ⟨G₁, hG, hGle⟩ := exists_integral_gradientDeriv_path_pow_le P N
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have hn : ∀ (p : Form M) x, 0 ≤ velocityDensity p x := fun p x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨2 * C * (2 + G₁ * (9 * C₀ ^ 2)), by positivity,
    fun F σ G hF hσ {B} hB hB' {O} hO hflow t ht k => ?_⟩
  set q := k + 1
  have hs := hF.toIsSmoothFramePath
  set A := fun s => matForm (pathMatrix e F s) (B s)
  have hA : IsSmoothPath A := isSmoothPath_matForm hs.smooth hB
  have hA' : ∀ s, IsConnection (A s) := fun s => isConnection_matForm e (F s) (hB' s)
  have hb := isConnection_formVelocity hB hB' t
  set p := matForm (pathMatrix e F t) (formVelocity B t)
  set M₀ := fun x => max (velocityDensity p x) 1
  set G₀ := fun x => velocityDensity (P.gradientDeriv (σ t) (B t) (formVelocity B t)) x
  have hM : Continuous M₀ :=
    (continuous_velocityDensity (isConnection_matForm e (F t) hb)).max continuous_const
  have hGc : Continuous G₀ :=
    continuous_velocityDensity (isConnection_gradientDeriv P (σ t) (hB' t) hb)
  have hM0 : ∀ x, 0 ≤ M₀ x := fun x => le_max_of_le_right zero_le_one
  have hG0 : ∀ x, 0 ≤ G₀ x := hn _
  have hWc : Continuous fun x => velocityDensity (movingDefect e F A t) x :=
    continuous_velocityDensity (isConnection_movingDefect hs hA hA' t)
  have hle : ∀ x, velocityDensity (movingDefect e F A t) x ≤ C * (2 * M₀ x + G₀ x) := by
    intro x
    have h := hdef F σ G hF hσ hA hA' hO (by rw [fixedComponents_pathMatrix]; exact hflow) t ht x
    simp only [A, movingVelocity, fixedComponents_pathMatrix] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    linarith [le_max_left (velocityDensity p x) 1, le_max_right (velocityDensity p x) 1]
  have hG' : ∫ x, G₀ x ^ q ∂ν ≤ (G₁ * (9 * C₀ ^ 2)) ^ q * ∫ x, M₀ x ^ q ∂ν := by
    refine (hGle _ (hσ.bound t) _ _ (hB' t) hb q (Nat.le_add_left 1 k)).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hG q)
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_continuous e.isFrame
      ((continuous_velocityDensity hb).pow q))
      ((integrable_of_continuous e.isFrame (hM.pow q)).const_mul _) fun x => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (hn _ x) ?_ q
    have h := velocityDensity_matForm_le (fun a c => (hF.entries t x a c).2.1) p
    rw [matForm_transition_symm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal
      (f := fun x => velocityDensity (movingDefect e F A t) x ^ q)
      (integrable_of_continuous e.isFrame (hWc.pow q)) (ae_of_all _ fun x => pow_nonneg (hn _ x) q),
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x => M₀ x ^ q)
      (integrable_of_continuous e.isFrame (hM.pow q))
      (ae_of_all _ fun x => pow_nonneg (hM0 x) q), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hi₁ : Integrable (fun x => M₀ x ^ q) ν := integrable_of_continuous e.isFrame (hM.pow q)
  have hi₂ : Integrable (fun x => G₀ x ^ q) ν := integrable_of_continuous e.isFrame (hGc.pow q)
  calc ∫ x, velocityDensity (movingDefect e F A t) x ^ q ∂ν
      ≤ ∫ x, (2 * C) ^ q * (2 ^ q * M₀ x ^ q + G₀ x ^ q) ∂ν := by
        refine integral_mono (integrable_of_continuous e.isFrame (hWc.pow q))
          (((hi₁.const_mul _).add hi₂).const_mul _) fun x => ?_
        refine (pow_le_pow_left₀ (hn _ x) (hle x) q).trans ?_
        rw [mul_pow, mul_pow (2 : ℝ) C, mul_comm ((2 : ℝ) ^ q) (C ^ q), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC q)
        rw [← mul_pow]
        exact (add_pow_le (mul_nonneg zero_le_two (hM0 x)) (hG0 x) q).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le q 1))
            (add_nonneg (pow_nonneg (mul_nonneg zero_le_two (hM0 x)) q) (pow_nonneg (hG0 x) q)))
    _ ≤ (2 * C) ^ q * ((2 ^ q + (G₁ * (9 * C₀ ^ 2)) ^ q) * ∫ x, M₀ x ^ q ∂ν) := by
        rw [integral_const_mul, integral_add (hi₁.const_mul _) hi₂, integral_const_mul, add_mul]
        gcongr
    _ ≤ (2 * C * (2 + G₁ * (9 * C₀ ^ 2))) ^ q * ∫ x, M₀ x ^ q ∂ν := by
        rw [← mul_assoc, mul_pow (2 * C)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_add_pow_le zero_le_two
          (by positivity) (Nat.add_one_ne_zero k)) (by positivity))
          (integral_nonneg fun x => pow_nonneg (hM0 x) q)

/-- **The velocity is bounded next to a bad time.**  Limits in gauges on either side of a time, of
solutions of bounded energy for converging paths of frames and perturbations with common bounds,
with velocity bounded on compact sets of other times, have bounded velocity next to it. -/
theorem exists_path_crossing_bound {F : ℝ → OrientedFrame o} {Fs : ℕ → ℝ → OrientedFrame o}
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hF : IsFramePathBounded e F C₀)
    (hFs : ∀ n, IsFramePathBounded e (Fs n) C₀)
    (hT : ∀ t x i j, Tendsto (fun n => pathMatrix e (Fs n) t x i j) atTop
      (𝓝 (pathMatrix e F t x i j)))
    (hT' : ∀ t x i j, Tendsto (fun n => matrixVelocity (pathMatrix e (Fs n)) t x i j) atTop
      (𝓝 (matrixVelocity (pathMatrix e F) t x i j)))
    {σ : ℝ → P.Element} {σs : ℕ → ℝ → P.Element} {G : ℝ → Form M → Form M}
    {Gs : ℕ → ℝ → Form M → Form M} {N : ℝ} (hσ : IsElementPath P σ G N)
    (hσs : ∀ n, IsElementPath P (σs n) (Gs n) N) {B : ℕ → ℝ → Form M}
    (hB : ∀ n, IsSmoothPath (B n)) (hB' : ∀ n t, IsConnection (B n t)) {a m b E : ℝ} (ha : a < m)
    (hb : m < b) (hσm : Tendsto (fun n => σs n m) atTop (𝓝 (σ m)))
    (hflow : ∀ n, ∀ t ∈ Icc a b, formVelocity (B n) t = componentsField e (Fs n) (Gs n) t (B n t))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (B n) t) (formVelocity (B n) t) ≤ E)
    (hV : ∀ K ⊆ Ioo a b \ {m}, IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (B n) t i x‖ ≤ C)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsFieldSolutionOn (componentsField e F G) wl (Ioo a m))
    (hwr : IsFieldSolutionOn (componentsField e F G) wr (Ioo m b))
    (hl : ConvergesInGauge e B g wl (Ioo a m)) (hr : ConvergesInGauge e B h wr (Ioo m b)) :
    ∃ d > 0, ∃ V : ℝ, (∀ t ∈ Ioo (m - d) m, ∀ i x, ‖componentsField e F G t (wl t) i x‖ ≤ V) ∧
      ∀ t ∈ Ioo m (m + d), ∀ i x, ‖componentsField e F G t (wr t) i x‖ ≤ V := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  have hn0 : ∀ (b : Form M) x, 0 ≤ velocityDensity b x := fun b x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨L, hL, hLG⟩ := IsElementPath.exists_isBoundedGradient P N
  obtain ⟨R, C, hR, hC, hfam⟩ := exists_isFrameBochnerFamily_moving (e := e) (C₀ := 3 * C₀)
    (by positivity) hL
  obtain ⟨D, hD, hdef⟩ := exists_velocityDensity_movingDefect_le P C₀ N
  obtain ⟨K₁, hK₁, hGle⟩ := exists_integral_gradientDeriv_path_pow_le P N
  have hs := hF.toIsSmoothFramePath
  set κ := 9 * C₀ ^ 2
  have hκ : 0 ≤ κ := by positivity
  -- the families in moving components
  set A := fun n t => matForm (pathMatrix e (Fs n) t) (B n t)
  have hA : ∀ n, IsSmoothPath (A n) := fun n => isSmoothPath_matForm (hFs n).smooth (hB n)
  have hA' : ∀ n t, IsConnection (A n t) := fun n t =>
    isConnection_matForm e (Fs n t) (hB' n t)
  have hAB : ∀ n, fixedComponents e (Fs n) (A n) = B n := fun n => fixedComponents_pathMatrix _
  set u := fun n t x => velocityDensity (movingVelocity e (Fs n) (A n) t) x
  set W := fun n t x => velocityDensity (movingDefect e (Fs n) (A n) t) x
  have hd : ∀ n, IsFrameBochnerFamily e (Fs n) R C (Icc a b) (u n) _ _ (W n) _ := fun n =>
    hfam (Fs n) (Gs n) (A n) ((hFs n).mono (by linarith)) (hLG _ _ (hσs n))
      (abs_volumeRate_le (hFs n))
      (isMovingSolutionOn_pathMatrix (hFs n).toIsSmoothFramePath (hB n) (hB' n) (hflow n))
  have hmv : ∀ n t, movingVelocity e (Fs n) (A n) t =
      matForm (pathMatrix e (Fs n) t) (formVelocity (B n) t) := fun n t => by
    rw [movingVelocity, hAB]
  have huv : ∀ n t x, u n t x ≤ κ * velocityDensity (formVelocity (B n) t) x ∧
      velocityDensity (formVelocity (B n) t) x ≤ κ * u n t x := fun n t x => by
    simp only [u, hmv]
    refine ⟨velocityDensity_matForm_le (fun a c => ((hFs n).entries t x a c).1) _, ?_⟩
    have h := velocityDensity_matForm_le (fun a c => ((hFs n).entries t x a c).2.1)
      (matForm (pathMatrix e (Fs n) t) (formVelocity (B n) t))
    rwa [matForm_transition_symm] at h
  set G₁ := fun n t x =>
    velocityDensity (P.gradientDeriv (σs n t) (B n t) (formVelocity (B n) t)) x
  have hWle : ∀ n, ∀ t ∈ Ioo a b, ∀ x, W n t x ≤ D * (u n t x + 1 + G₁ n t x) := fun n t ht x => by
    have h := hdef _ _ _ (hFs n) (hσs n) (hA n) (hA' n) isOpen_Ioo
      (fun s hs' => by rw [hAB]; exact hflow n s (Ioo_subset_Icc_self hs')) t ht x
    rwa [hAB] at h
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n =>
    (hd n).regular.1.continuous
  have hWc : ∀ n, Continuous fun z : ℝ × M => W n z.1 z.2 := fun n => (hd n).regular.2.2.2.2
  have hvd : ∀ n, Continuous fun z : ℝ × M => velocityDensity (formVelocity (B n) z.1) z.2 :=
    fun n => continuous_velocityDensity_formVelocity (hB n)
  have hG₁ : ∀ n, Continuous fun z : ℝ × M => G₁ n z.1 z.2 := fun n =>
    (hσs n).continuous_gradientDeriv (hB n) (hB' n)
  have hsl : ∀ f : ℝ → M → ℝ, (Continuous fun z : ℝ × M => f z.1 z.2) →
      Continuous fun t => ∫ x, f t x ∂ν := fun f hf => continuous_integral_slices e (F := f) hf
  have hi : ∀ f : ℝ → M → ℝ, (Continuous fun z : ℝ × M => f z.1 z.2) →
      ∀ t, Integrable (f t) ν := fun f hf t =>
    integrable_of_continuous e.isFrame (Continuous.along_snd (f := fun z : ℝ × M => f z.1 z.2) hf)
  set v₁ := fun n t x => velocityDensity (formVelocity (B n) t) x
  have hiu := fun n => hi (u n) (huc n)
  have hiv := fun n => hi (v₁ n) (hvd n)
  have hiW := fun n => hi (W n) (hWc n)
  have hiG := fun n => hi (G₁ n) (hG₁ n)
  have hsu := fun n => hsl (u n) (huc n)
  have hsv := fun n => hsl (v₁ n) (hvd n)
  have hEb : ∀ n, ∫ t in Icc a b, ∫ x, velocityDensity (formVelocity (B n) t) x ∂ν ≤ E :=
    fun n => by
      refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun t _ => ?_) (hE n)
      exact integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun i _ =>
        (real_inner_self_eq_norm_sq _).symm)
  set E' := max (κ * E) (D * ((κ + K₁) * E + (b - a) * ν.real univ))
  have hEu : ∀ n, ∫ t in Icc a b, ∫ x, u n t x ∂ν ≤ E' := fun n => by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hEb n) hκ).trans (le_max_left _ _))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hsu n).continuousOn.integrableOn_Icc
      ((hsv n).const_mul κ).continuousOn.integrableOn_Icc measurableSet_Icc fun t _ => ?_
    rw [← integral_const_mul]
    exact integral_mono (hiu n t) ((hiv n t).const_mul κ) fun x => (huv n t x).1
  have hEW : ∀ n, ∫ t in Icc a b, ∫ x, W n t x ∂ν ≤ E' := fun n => by
    refine le_trans ?_ (le_max_right _ _)
    have hc := ((hsv n).const_mul (κ + K₁)).add
      (continuous_const (y := ν.real univ))
    rw [integral_Icc_eq_integral_Ioo]
    refine (setIntegral_mono_on (g := fun t => D * ((κ + K₁) *
        (∫ x, velocityDensity (formVelocity (B n) t) x ∂ν) + ν.real univ))
      ((hsl (W n) (hWc n)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hc.const_mul D).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun t ht => ?_).trans ?_
    · refine (integral_mono (hiW n t) ((((hiu n t).add (integrable_const 1)).add
        (hiG n t)).const_mul D) fun x => hWle n t ht x).trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hD
      simp only [Pi.add_apply]
      rw [integral_add ((hiu n t).fun_add (integrable_const 1)) (hiG n t),
        integral_add (hiu n t) (integrable_const 1), integral_const, smul_eq_mul, mul_one]
      have h1 := integral_mono (hiu n t) ((hiv n t).const_mul κ) fun x => (huv n t x).1
      rw [integral_const_mul] at h1
      have h2 := hGle _ ((hσs n).bound t) _ _ (hB' n t)
        (isConnection_formVelocity (hB n) (hB' n) t) 1 le_rfl
      simp only [pow_one] at h2
      linarith
    · rw [← integral_Icc_eq_integral_Ioo, integral_const_mul,
        integral_add (((hsv n).const_mul _).continuousOn.integrableOn_Icc)
          (integrableOn_const measure_Icc_lt_top.ne), integral_const_mul, setIntegral_const,
        Real.volume_real_Icc_of_le (ha.trans hb).le, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hEb n) (by positivity)) le_rfl) hD
  obtain ⟨φ, Z, hφ, hsq⟩ :=
    IsFrameBochnerFamily.exists_finite_sq_bound hR hC (ha.trans hb) hd hEu hEW
  -- one path for both sides
  set w : ℝ → Form M := fun t => if t < m then wl t else wr t
  set U := Ioo a b \ {m}
  have hU : IsOpen U := isOpen_Ioo.sdiff isClosed_singleton
  have hwlE : EqOn w wl (Iio m) := fun t ht => if_pos ht
  have hwrE : EqOn w wr (Ioi m) := fun t ht => if_neg (mem_Ioi.1 ht).not_gt
  have hw : IsFieldSolutionOn (componentsField e F G) w U := isSolutionOn_of_locally fun t ht => by
    rcases lt_or_gt_of_ne (fun he : t = m => ht.2 he) with h' | h'
    · exact ⟨Ioo a m, wl, isOpen_Ioo, ⟨ht.1.1, h'⟩, hwl, hwlE.mono fun s hs => hs.2⟩
    · exact ⟨Ioo m b, wr, isOpen_Ioo, ⟨h', ht.1.2⟩, hwr, hwrE.mono fun s hs => hs.1⟩
  have hside : ∀ t ∈ U, ∃ c : ℕ → M → ℍ[ℝ], (∀ n, c n ∈ gaugeGroup M) ∧
      ConvergesInGauge e (fun n => B (φ n)) c w {t} := fun t ht => by
    rcases lt_or_gt_of_ne (fun he : t = m => ht.2 he) with h' | h'
    · exact ⟨_, fun n => hg (φ n), (((hl.congr_limit isOpen_Iio (fun s hs => hs.2) hwlE).comp
        hφ).mono (singleton_subset_iff.2 ⟨ht.1.1, h'⟩))⟩
    · exact ⟨_, fun n => hh (φ n), (((hr.congr_limit isOpen_Ioi (fun s hs => hs.1) hwrE).comp
        hφ).mono (singleton_subset_iff.2 ⟨h', ht.1.2⟩))⟩
  set u₀ := fun t x => velocityDensity (matForm (pathMatrix e F t) (formVelocity w t)) x
  set W₀ := fun t x => velocityDensity
    (matForm (matrixVelocity (pathMatrix e F) t) (formVelocity w t) +
      matForm (pathMatrix e F t) (formVelocity (formVelocity w) t) -
        matForm (cofactorField e (F t)) (starCovCurl e (w t) (formVelocity w t))) x
  have hzero : ∀ V : Form M, matForm (fun _ => 0) V = 0 := fun V =>
    funext fun i => funext fun x => by simp [matForm]
  have hlim : ∀ t ∈ U, ∀ x, Tendsto (fun n => u (φ n) t x) atTop (𝓝 (u₀ t x)) ∧
      Tendsto (fun n => W (φ n) t x) atTop (𝓝 (W₀ t x)) := fun t ht x => by
    obtain ⟨c, hc, hcv⟩ := hside t ht
    have hTφ := fun i j => (hT t x i j).comp hφ.tendsto_atTop
    have h0' : ∀ _ _ : Fin 3, Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := fun _ _ =>
      tendsto_const_nhds
    refine ⟨?_, ?_⟩
    · have h1 := hcv.tendsto_velocityDensity_residual (fun n => hB (φ n)) (fun n => hB' (φ n)) hc
        rfl (Ts₀ := fun n => pathMatrix e (Fs (φ n)) t) (Ts₁ := fun _ _ => 0) (Ts₂ := fun _ _ => 0)
        (T₀ := pathMatrix e F t) (T₁ := fun _ => 0) (T₂ := fun _ => 0) x hTφ h0' h0'
      simp only [hzero, add_zero, sub_zero] at h1
      simpa only [u, hmv] using h1
    · simp only [W, A, movingDefect_pathMatrix (hFs _).toIsSmoothFramePath (hB _)]
      refine hcv.tendsto_velocityDensity_residual (fun n => hB (φ n)) (fun n => hB' (φ n)) hc rfl x
        (fun i j => (hT' t x i j).comp hφ.tendsto_atTop) hTφ fun i j => ?_
      simp only [cofactorField_apply]
      exact ((hTφ _ _).mul (hTφ _ _)).sub ((hTφ _ _).mul (hTφ _ _))
  have hcont : ∀ t ∈ U, ∀ x, ContinuousAt (fun z : ℝ × M => u₀ z.1 z.2) (t, x) := fun t ht x => by
    obtain ⟨B₀, O, hB₀, -, hO, htO, -, hBw⟩ := hw.exists_model hU ht
    refine (isSmoothFamily_velocityDensity
      (isSmoothPath_matForm hs.smooth (isSmoothPath_formVelocity hB₀))).continuous
      |>.continuousAt.congr ?_
    filter_upwards [(continuous_fst.tendsto (t, x)).eventually (hO.mem_nhds htO)] with z hzO
    simp only [u₀, (hBw z.1 hzO).2]
  obtain ⟨J, hJ, hJle⟩ := exists_norm_gradientDeriv_le P
  have hbdd : ∀ T ⊆ U, IsCompact T → ∃ V : ℝ, ∀ᶠ n in atTop, ∀ t ∈ T, ∀ x, W (φ n) t x ≤ V := by
    intro T hT hTc
    obtain ⟨V, hV'⟩ := hV T hT hTc
    refine ⟨D * (κ * (3 * (|V| + 1) ^ 2) + 1 + 3 * (J * N * (|V| + 1)) ^ 2),
      (hφ.tendsto_atTop.eventually hV').mono fun n hn t ht x =>
        (hWle _ t (hT ht).1 x).trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
    have hb : ∀ i y, ‖formVelocity (B (φ n)) t i y‖ ≤ |V| + 1 := fun i y =>
      (hn t ht i y).trans (by linarith [le_abs_self V])
    refine add_le_add (add_le_add ((huv _ t x).1.trans (mul_le_mul_of_nonneg_left ?_ hκ)) le_rfl)
      ((Finset.sum_le_sum (g := fun _ => (J * N * (|V| + 1)) ^ 2) fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((hJle _ _ _ _ (hB' _ t) (isConnection_formVelocity (hB _)
          (hB' _) t) (by positivity) hb i x).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hσs _).bound t) hJ) (by positivity))) 2).trans_eq
              (by simp))
    exact (Finset.sum_le_sum (g := fun _ => (|V| + 1) ^ 2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i x) 2).trans_eq (by simp)
  have hwin : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∫ t in Icc (m - δ) (m + δ),
      ∫ x, max (W (φ n) t x - D * (u (φ n) t x + 1)) 0 ∂ν ≤ η := by
    intro η hη
    obtain ⟨a₁, ha₁, ha₁m⟩ := exists_between ha
    obtain ⟨b₁, hmb₁, hb₁⟩ := exists_between hb
    have hI₁ : Icc a₁ b₁ ⊆ Ioo a b := Icc_subset_Ioo ha₁ hb₁
    obtain ⟨δ, hδ, hδI, hev⟩ := exists_gradientDeriv_window_le (fun n => hσs (φ n))
      (B := fun n => B (φ n)) (fun n => hB _) (fun n => hB' _)
      (S := Prod.snd '' (Z : Set (ℝ × M))) (Z.finite_toSet.image _) (a := a₁) (b := b₁)
      (t₀ := m) (E := E) ⟨ha₁m, hmb₁⟩ (hσm.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n =>
        (setIntegral_mono_set (hsv _).continuousOn.integrableOn_Icc
          (ae_of_all _ fun t => integral_nonneg (hn0 _))
          (hI₁.trans Ioo_subset_Icc_self).eventuallyLE).trans (hEb (φ n)))
      (fun O hO hFO => by
        have hKc : IsCompact (Icc a₁ b₁ ×ˢ Oᶜ) := isCompact_Icc.prod hO.isClosed_compl.isCompact
        obtain ⟨Q, hQ⟩ := hsq _ hKc (Set.prod_mono hI₁ (subset_univ _))
          fun z hz hz' => hz'.2 (hFO ⟨z, hz, rfl⟩)
        refine ⟨κ ^ 2 * Q, hQ.mono fun n hn => ?_⟩
        have hc := (hvd (φ n)).pow 2
        refine le_of_eq_of_le (setIntegral_prod (fun z : ℝ × M =>
          velocityDensity (formVelocity (B (φ n)) z.1) z.2 ^ 2)
            (hc.continuousOn.integrableOn_compact hKc)).symm ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (sq_nonneg κ))
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hc.continuousOn.integrableOn_compact hKc)
          ((((huc (φ n)).pow 2).const_mul _).continuousOn.integrableOn_compact hKc)
          hKc.measurableSet fun z _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hn0 _ _) (huv (φ n) z.1 z.2).2 2)
      (show 0 < η / (D + 1) by positivity)
    refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
    have hmc : Continuous fun z : ℝ × M => max (W (φ n) z.1 z.2 - D * (u (φ n) z.1 z.2 + 1)) 0 :=
      ((hWc _).sub (((huc _).add continuous_const).const_mul D)).max continuous_const
    set mf := fun t x => max (W (φ n) t x - D * (u (φ n) t x + 1)) 0
    refine (setIntegral_mono_on (hsl mf hmc).continuousOn.integrableOn_Icc
      ((hsl (G₁ (φ n)) (hG₁ (φ n))).const_mul D).continuousOn.integrableOn_Icc measurableSet_Icc
      fun t ht => ?_).trans ?_
    · rw [← integral_const_mul]
      refine integral_mono (hi mf hmc t) ((hiG _ t).const_mul D) fun x => max_le ?_
        (mul_nonneg hD (hn0 _ _))
      have := hWle (φ n) t (hI₁ (hδI ht)) x
      nlinarith
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hn hD).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨K, hK, hKle⟩ := exists_lintegral_movingDefect_pow_le P C₀ N
  obtain ⟨d, hd0, V, hVd⟩ := IsFrameBochnerFamily.exists_bound_next (e := e) (E := E')
    (L := D) hR hC hD hK ha hb (fun n => hd (φ n)) (fun n => hEu (φ n)) (fun n => hEW (φ n))
    hsq (u₀ := u₀) (W₀ := W₀) (fun t x => ⟨hn0 _ _, hn0 _ _⟩) hlim hcont hbdd hwin
    fun t ht k => by
      obtain ⟨B₀, O, hB₀, hB₀', hO, htO, hOU, hBw⟩ := hw.exists_model hU ht
      have hev : ∀ᶠ s in 𝓝 t, B₀ s = w s :=
        eventually_of_mem (hO.mem_nhds htO) fun s hs' => (hBw s hs').1
      have hcurv : formVelocity (fun s => starCurvature e (B₀ s)) t =
          starCovCurl e (B₀ t) (formVelocity B₀ t) :=
        funext fun i => funext fun x => (hasDerivAt_starCurvature e hB₀ t i x).deriv
      have h := hKle _ _ _ hF hσ hB₀ hB₀' hO (fun s hs' => by
        rw [(hBw s hs').2, (hBw s hs').1]; exact hw.flow s (hOU hs')) t htO k
      simp only [movingDefect_pathMatrix hs hB₀, hcurv,
        show formVelocity (formVelocity B₀) t = formVelocity (formVelocity w) t from
          (eventually_formVelocity_iterate_eq hev 2).self_of_nhds, (hBw t htO).2,
        (hBw t htO).1] at h
      exact h
  have hd₁ : 0 < min d (min (m - a) (b - m)) := lt_min hd0 (lt_min (by linarith) (by linarith))
  have hle := min_le_left d (min (m - a) (b - m))
  have hla := (min_le_right d (min (m - a) (b - m))).trans (min_le_left _ _)
  have hlb := (min_le_right d (min (m - a) (b - m))).trans (min_le_right _ _)
  have hbound : ∀ t ∈ U, t ∈ Ioo (m - d) (m + d) → ∀ i x,
      ‖componentsField e F G t (w t) i x‖ ≤ √(κ * V) := by
    intro t htU ht i x
    rw [← hw.flow t htU]
    have h := velocityDensity_matForm_le (fun a c => (hF.entries t x a c).2.1)
      (matForm (pathMatrix e F t) (formVelocity w t))
    rw [matForm_transition_symm] at h
    exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum
      (f := fun i => ‖formVelocity w t i x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        ).trans (h.trans (mul_le_mul_of_nonneg_left (hVd t ht htU.2 x) hκ)))
  refine ⟨_, hd₁, √(κ * V), fun t ht i x => ?_, fun t ht i x => ?_⟩
  · have h1 := hbound t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.2.ne⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ i x
    rwa [hwlE ht.2] at h1
  · have h1 := hbound t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne'⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ i x
    rwa [hwrE ht.1] at h1

end FarTopology.InstantonClosed
