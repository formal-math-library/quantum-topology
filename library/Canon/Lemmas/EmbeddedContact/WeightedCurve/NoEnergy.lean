/-
Limits of thick forms without energy.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscIntegrals
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LeafBox
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularEnergy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume

/-!
# Limits without energy

If the energy of thick forms does not grow near a sequence of heights, then the limit of their
supports there consists of cylinders over closed Reeb orbits.

## Main results

* `EmbeddedContact.exists_le_setIntegral`: the energy near a regular point of the limit.
* `EmbeddedContact.IsCountingForm.le_slabEnergy_sub`: the growth of the energy.
* `EmbeddedContact.exists_eq_cylinderWeight_of_slabEnergy`: limits without energy.
-/

open Complex Filter Manifold Manifold3 MeasureTheory Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}

section

variable (hα : IsContactForm o α) (hX : IsTamedStructure α X)
include hα hX

/-- The value of a form on the directions of the line and of the Reeb field is continuous. -/
theorem IsCountingForm.continuous_apply_line {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ}
    {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsCountingForm Z c τ) :
    Continuous fun q : ℝ × M => τ q ![(1, 0), X q.2 (1, 0)] := by
  have h1 : (fun q : ℝ × M => τ q ![(1, 0), X q.2 (1, 0)]) =
      fun q => τ q ![(1, 0), (0, Reeb.field hα q.2)] := funext fun q =>
    congrArg (fun v => τ q ![(1, 0), v])
      (Prod.ext (hX.apply_height q.2).1 (Reeb.eq_field hα (hX.apply_height q.2).2))
  rw [h1]
  exact (h.contMDiff_apply 1 0 (Bundle.contMDiff_zeroSection ℝ
    (TangentSpace (𝓡 3) : M → Type _)) (Reeb.contMDiff_reebField hα)).continuous

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- **The energy near a regular point** of the limit, at which the limit has energy. -/
theorem exists_le_setIntegral {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
    {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n))
    {a : ℕ → ℝ} {m : ℝ × M → ℕ} (hZ : TendstoCurve α X univ Z c a m) {φ : ℂ → ℝ × M}
    (hφ : IsHolomorphicMap X (ball 0 1) φ) (h0 : tamingDensity α 0 1 φ 0 ≠ 0) (hm0 : m (φ 0) ≠ 0)
    (hm : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → m q = m (φ 0) ∧ ∃ z ∈ U, φ z = q) :
    ∃ R κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, κ ≤ ∫ q in Icc (-R) R ×ˢ univ,
      max (τ n (raise (a n) q) ![(1, 0), X q.2 (1, 0)]) 0
        ∂(MeasureTheory.volume.prod (frameVolume e)) := by
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hi := injective_boxDeriv_leafBox hϕ hφ.1 isOpen_ball hb h0
  obtain ⟨r, hr, hinj, hrm⟩ := exists_leafBox hϕ hφ.1 isOpen_ball hb hi
    (fun U hU => (hm U hU).mono fun q hq h => (hq h).2) he
  let Φ (p : ℂ × ℂ) : ℝ × M := leafBox ϕ φ (r • p)
  let K : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKr {p : ℂ × ℂ} (hp : p ∈ K) : r • p ∈ closedBall (0 : ℂ × ℂ) r := by
    have hp' : p ∈ closedBall ((0 : ℂ), (0 : ℂ)) 1 := (closedBall_prod_same _ _ _).subset hp
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hp')
  let W : Set (ℂ × ℂ) := {p | (r • p).1 ∈ ball (0 : ℂ) 1}
  have hW : IsOpen W := isOpen_ball.preimage (by fun_prop)
  have hKW : K ⊆ W := fun p hp => (hrm _ (hKr hp)).1
  have hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W :=
    (contMDiffOn_leafBox hϕ hφ.1).comp (contDiff_id.const_smul r).contMDiff.contMDiffOn
      fun p hp => ⟨hp, mem_univ _⟩
  have hd {p : ℂ × ℂ} (hp : p ∈ W) (u : ℂ × ℂ) :
      boxDeriv Φ p u = r • boxDeriv (leafBox ϕ φ) (r • p) u := by
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => r • p) (r • ContinuousLinearMap.id ℝ (ℂ × ℂ)) p :=
      (hasFDerivAt_id p).const_smul r
    have h1 := boxDeriv_comp (Φ := leafBox ϕ φ) (Ψ := fun p : ℂ × ℂ => r • p) (p := p)
      (((contMDiffOn_leafBox hϕ hφ.1).contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        (x := r • p) ⟨hp, mem_univ _⟩)).of_le (by simp)) h2.differentiableAt
    rw [h2.fderiv] at h1
    exact (congrArg (fun A : ℂ × ℂ →L[ℝ] ℝ × Space => A u) h1).trans
      ((boxDeriv (leafBox ϕ φ) (r • p)).map_smul r u)
  have hΦi {p : ℂ × ℂ} (hp : p ∈ K) : Function.Injective (boxDeriv Φ p) := fun u v huv => by
    rw [hd (hKW hp), hd (hKW hp)] at huv
    exact (hrm _ (hKr hp)).2.1 (smul_right_injective _ hr.ne' huv)
  have hΦinj : InjOn Φ K := fun p hp q hq hpq =>
    smul_right_injective _ hr.ne' (hinj (hKr hp) (hKr hq) hpq)
  have hΦm {p : ℂ × ℂ} (hp : p ∈ K) (h : m (Φ p) ≠ 0) : p.2 = 0 :=
    (smul_eq_zero.1 ((hrm _ (hKr hp)).2.2 h)).resolve_left hr.ne'
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn ⟨0, by simp [K]⟩
    ((continuousOn_det_boxMatrix he hW hΦ).mono hKW).abs
  have hκ : 0 < |(boxMatrix he Φ p₀).det| := abs_pos.2 (isUnit_det_boxMatrix he (hΦi hp₀)).ne_zero
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn (hΦ.continuousOn.mono hKW))
  have hvol : 0 < MeasureTheory.volume.real (ball (0 : ℂ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  -- the intersections with the cylinder over one trajectory
  let D (z : ℂ) : ℝ × M := Φ (0, z)
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D :=
    (contMDiff_leafMap hϕ (φ (r • (0 : ℂ)))).comp (contDiff_id.const_smul r).contMDiff
  have hD0 : D 0 = φ 0 := by simp [D, Φ, leafBox, leafMap_zero hϕ]
  have hs : intersectionSign α φ D 0 0 = 1 := by
    have h1 : D = fun z : ℂ => leafMap ϕ (φ 0) (0 + r * z) := by
      funext z
      simp [D, Φ, leafBox]
    rw [h1, intersectionSign_add_mul ((contMDiff_leafMap hϕ _).mdifferentiable (by simp) 0) hr.ne']
    exact intersectionSign_leafMap hϕ hφ.1 hα hX hφ isOpen_ball hb hi
  have hcount := hZ.eventually_eq φ D hφ hD (mapsTo_univ _ _) hD0 hm (fun z hz =>
    ⟨hΦm (p := (0, z)) ⟨mem_closedBall_self zero_le_one, hz⟩, fun h => by rwa [h, hD0]⟩)
    (by rw [hs]; exact one_ne_zero)
  have hmiss : ∀ᶠ n in atTop, ∀ q ∈ Φ '' (closedBall 0 1 ×ˢ sphere 0 1), raise (a n) q ∉ Z n := by
    have h1 : closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ⊆ K :=
      prod_mono_right sphere_subset_closedBall
    refine hZ.eventually_notMem _ (((isCompact_closedBall _ _).prod
      (isCompact_sphere _ _)).image_of_continuousOn (hΦ.continuousOn.mono (h1.trans hKW)))
      (subset_univ _) ?_
    rintro _ ⟨p, hp, rfl⟩
    by_contra h
    have h2 := mem_sphere_zero_iff_norm.1 hp.2
    rw [hΦm (h1 hp) h, norm_zero] at h2
    exact zero_ne_one h2
  refine ⟨R, |(boxMatrix he Φ p₀).det| * (r ^ 2)⁻¹ *
    (MeasureTheory.volume.real (ball (0 : ℂ) 1) * m (φ 0)), by positivity, ?_⟩
  filter_upwards [hcount, hmiss] with n hn hn'
  -- the integral over the cylinders
  let g (q : ℝ × M) : ℝ := τ n (raise (a n) q) ![(1, 0), X q.2 (1, 0)]
  have hmax : Continuous fun q => max (g q) 0 :=
    (((hτ n).comp_raise (a n)).continuous_apply_line hα hX).max continuous_const
  have h1 := ((hτ n).comp_raise (a n)).setIntegral_prod_boxForm_eq hW hΦ (A := ball 0 1)
    ((prod_mono_left ball_subset_closedBall).trans hKW) (fun w hw z hz => hn' _ ⟨(w, z),
      ⟨ball_subset_closedBall hw, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩)
    (convex_ball _ _).isPreconnected measurableSet_ball (isCompact_closedBall 0 1)
    ball_subset_closedBall hKW hD hb fun z _ => rfl
  have hform {p : ℂ × ℂ} (hp : p ∈ K) :
      boxForm Φ (fun q => τ n (raise (a n) q)) p ![(0, 1), (0, I)] = r ^ 2 * g (Φ p) := by
    obtain ⟨R, -, h2⟩ := exists_curveDeriv_leafMap hϕ (φ (r • p).1) (r • p).2
    have h3 : curveDeriv (planeMap ∅ (leafMap ϕ (φ (r • p).1))) (r • p).2 1 = (1, 0) :=
      (h2 1).trans (by simp)
    have h4 := (isHolomorphicMap_leafMap hα hX hϕ (φ (r • p).1)).2 (r • p).2 (mem_univ _) 1
    rw [mul_one, h3] at h4
    have h5 := (τ n (raise (a n) (Φ p))).toMultilinearMap.map_smul_univ (fun _ => r)
      ![(1, 0), X (Φ p).2 (1, 0)]
    rw [Fin.prod_const] at h5
    have h6 := boxDeriv_leafBox_right hϕ hφ.1 isOpen_ball (hKW hp)
    rw [boxForm_apply, hd (hKW hp), hd (hKW hp), h6, h6, h3, h4]
    refine Eq.trans ?_ h5
    exact congrArg (τ n (raise (a n) (Φ p))) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hB : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ K :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hBm : MeasurableSet (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
    measurableSet_ball.prod measurableSet_ball
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hint : IntegrableOn (fun q => max (g q) 0) (Icc (-R) R ×ˢ univ)
      (MeasureTheory.volume.prod (frameVolume e)) :=
    hmax.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hsub : Φ '' (ball 0 1 ×ˢ ball 0 1) ⊆ Icc (-R) R ×ˢ univ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨abs_le.1 (hR p (hB hp)), mem_univ _⟩
  have h2 := (integrableOn_image_iff he hW hΦ hBm (hB.trans hKW) (hΦinj.mono hB)
    (fun p hp => hΦi (hB hp)) hmax.aestronglyMeasurable).1 (hint.mono_set hsub)
  have h3 := setIntegral_image_eq he hW hΦ hBm (hB.trans hKW) (hΦinj.mono hB)
    (fun p hp => hΦi (hB hp)) (g := fun q => max (g q) 0) hmax.aestronglyMeasurable
  rw [hn, hs, one_mul] at h1
  refine le_trans (le_of_eq ?_) ((setIntegral_mono_on (h1.1.const_mul
    (|(boxMatrix he Φ p₀).det| * (r ^ 2)⁻¹)) h2 hBm fun p hp => ?_).trans (h3.symm.trans_le
      (setIntegral_mono_set hint (ae_of_all _ fun q => le_max_right _ _) hsub.eventuallyLE)))
  · rw [integral_const_mul, h1.2]
    norm_cast
  · rw [hform (hB hp), mul_assoc, inv_mul_cancel_left₀ (by positivity), smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hmin (hB hp)) (le_max_right _ _))

/-- **The growth of the energy** of slabs is at least that of the integrals between their slices. -/
theorem IsCountingForm.le_slabEnergy_sub {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ}
    {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsCountingForm Z c τ) {l : M → ℝ}
    (hl : Continuous l) (hlX : ∀ y, l y • (X y (1, 0)).2 =
      ∑ k, Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y] • (e k y : Space))
    {s t κ : ℝ} (hst : s ≤ t) (hκ : ∀ u ∈ Icc (0 : ℝ) 1, κ ≤ ∫ q in Ioc (s + u) (t + u) ×ˢ univ,
      l q.2 * τ q ![(1, 0), X q.2 (1, 0)] ∂(MeasureTheory.volume.prod (frameVolume e))) :
    κ ≤ slabEnergy e α τ t - slabEnergy e α τ s := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let G (q : ℝ × M) : ℝ := l q.2 * τ q ![(1, 0), X q.2 (1, 0)]
  have hG : Continuous G := (hl.comp continuous_snd).mul (h.continuous_apply_line hα hX)
  let f (t : ℝ) : ℝ := ∫ y, sliceProduct e α τ (t, y) ∂frameVolume e
  have hf (t : ℝ) : HasDerivAt f (∫ y, G (t, y) ∂frameVolume e) t :=
    (h.hasDerivAt_integral he hα.1 t).congr_deriv (integral_congr_ae (.of_forall fun y =>
      (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (sum_mul_apply_line hX _ (hlX y))))
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hg : Continuous fun t => ∫ y, G (t, y) ∂frameVolume e :=
    (continuous_parametric_integral_of_continuous hG isCompact_univ).congr fun t => by
      rw [Measure.restrict_univ]
  have h1 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : κ ≤ f (t + u) - f (s + u) := by
    refine (hκ u hu).trans_eq ?_
    have h2 : IntegrableOn G (Ioc (s + u) (t + u) ×ˢ univ)
        (MeasureTheory.volume.prod (frameVolume e)) :=
      (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
        (prod_mono_left Ioc_subset_Icc_self)
    have h3 := setIntegral_prod _ h2
    simp only [Measure.restrict_univ] at h3
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hg.intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith), ← h3]
  have h2 (s : ℝ) : slabEnergy e α τ s = ∫ u in (0 : ℝ)..1, f (s + u) :=
    ((intervalIntegral.integral_comp_add_left f s).trans (by rw [add_zero]; rfl)).symm
  have h3 (s : ℝ) : IntervalIntegrable (fun u => f (s + u)) MeasureTheory.volume 0 1 :=
    (hfc.comp (by fun_prop : Continuous fun u : ℝ => s + u)).intervalIntegrable 0 1
  rw [h2, h2, ← intervalIntegral.integral_sub (h3 t) (h3 s)]
  simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    ((h3 t).sub (h3 s)) h1

end

/-- **Limits without energy**: if the energy of thick forms does not grow near a sequence of
heights, then their limit there consists of cylinders over closed orbits. -/
theorem exists_eq_cylinderWeight_of_slabEnergy [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ} (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hα : IsContactForm o α) (hX : IsTamedStructure α X) {Z : ℕ → Set (ℝ × M)}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n)) {a : ℕ → ℝ} (h : ∀ x, IsThickFormAt X Z τ a x)
    {m : ℝ × M → ℕ} (hm : IsWeightedCurve X univ m)
    (hZ : TendstoCurve α X univ Z c a m) (h0 : ∀ b : ℝ, Tendsto (fun n =>
      slabEnergy e α (τ n) (a n + b) - slabEnergy e α (τ n) (a n)) atTop (𝓝 0)) :
    ∃ q, IsOrbitSet α q ∧ m = cylinderWeight q := by
  refine (hm.exists_eq_cylinderWeight_or hα hX).resolve_right ?_
  rintro ⟨φ, hφ, hφ0, hm0, hmφ⟩
  obtain ⟨R, κ, hκ, hR⟩ := exists_le_setIntegral hα hX he hτ hZ hφ hφ0 hm0 hmφ
  obtain ⟨l, hl, hl0, hlX⟩ := exists_sum_extDeriv_smul_eq he ho hα hX
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_univ (X := M)).exists_isMinOn ⟨(φ 0).2, mem_univ _⟩
    hl.continuousOn
  obtain ⟨y₁, -, hy₁⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨(φ 0).2, mem_univ _⟩
    hl.continuousOn
  have h1 : Tendsto (fun n => slabEnergy e α (fun q => τ n (raise (a n) q)) (|R| + 2) -
      slabEnergy e α (fun q => τ n (raise (a n) q)) (-(|R| + 2))) atTop (𝓝 0) := by
    have hr (n : ℕ) (b : ℝ) : slabEnergy e α (fun q => τ n (raise (a n) q)) b =
        slabEnergy e α (τ n) (a n + b) := by
      refine (intervalIntegral.integral_comp_add_right (a := b) (b := b + 1) (fun t =>
        ∫ y, ∑ k, α y (fun _ => e k y) * τ n (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]
          ∂frameVolume e) (a n)).trans ?_
      rw [slabEnergy, add_comm (a n) b, add_right_comm]
    simpa only [hr, sub_zero, sub_sub_sub_cancel_right] using
      (h0 (|R| + 2)).sub (h0 (-(|R| + 2)))
  have h2 := tendsto_lintegral_neg he h (|R| + 3)
  have hl₀ := hl0 y₀
  have hl₁ := hl0 y₁
  obtain ⟨n, hn1, hn2, hn⟩ := ((h1.eventually_lt_const (u := l y₀ * κ / 2) (by positivity)).and
    ((h2.eventually_lt_const (u := ENNReal.ofReal (l y₀ * κ / 2 / l y₁)) (by positivity)).and
      hR)).exists
  refine hn1.not_ge (((hτ n).comp_raise (a n)).le_slabEnergy_sub hα hX he hl hlX
    (by linarith [abs_nonneg R]) fun u hu => ?_)
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let g (q : ℝ × M) : ℝ := τ n (raise (a n) q) ![(1, 0), X q.2 (1, 0)]
  have hg : Continuous g := ((hτ n).comp_raise (a n)).continuous_apply_line hα hX
  let S : Set (ℝ × M) := Ioc (-(|R| + 2) + u) (|R| + 2 + u) ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioc.prod .univ
  have hi {f : ℝ × M → ℝ} (hf : Continuous f) :
      IntegrableOn f S (MeasureTheory.volume.prod (frameVolume e)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  have hp := hi (f := fun q => max (g q) 0) (hg.max continuous_const)
  have hq := hi (f := fun q => max (-g q) 0) (hg.neg.max continuous_const)
  have hsub : Icc (-R) R ×ˢ univ ⊆ S := prod_mono_left fun t ht =>
    ⟨by linarith [ht.1, hu.2, le_abs_self R], by linarith [ht.2, hu.1, le_abs_self R]⟩
  have h3 : κ ≤ ∫ q in S, max (g q) 0 ∂(MeasureTheory.volume.prod (frameVolume e)) :=
    hn.trans (setIntegral_mono_set hp (ae_of_all _ fun q => le_max_right _ _) hsub.eventuallyLE)
  have h4 : ∫ q in S, max (-g q) 0 ∂(MeasureTheory.volume.prod (frameVolume e)) ≤
      l y₀ * κ / 2 / l y₁ := by
    refine (integral_eq_lintegral_of_nonneg_ae (f := fun q => max (-g q) 0)
      (ae_of_all _ fun q => le_max_right _ _) hq.aestronglyMeasurable).trans_le ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hn2.le)
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
    exact lintegral_mono_set (Set.prod_mono_left fun t ht => ⟨by linarith [ht.1, hu.1],
      by linarith [ht.2, hu.2]⟩)
  have h5 : ∫ q in S, (l y₀ * max (g q) 0 - l y₁ * max (-g q) 0)
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤
        ∫ q in S, l q.2 * g q ∂(MeasureTheory.volume.prod (frameVolume e)) := by
    refine setIntegral_mono_on ((hp.const_mul _).sub (hq.const_mul _))
      (hi ((hl.comp continuous_snd).mul hg)) hS fun q _ => ?_
    have h6 : l y₀ ≤ l q.2 := hy₀ (mem_univ q.2)
    have h7 : l q.2 ≤ l y₁ := hy₁ (mem_univ q.2)
    rcases le_total 0 (g q) with h8 | h8
    · rw [max_eq_left h8, max_eq_right (neg_nonpos.2 h8), mul_zero, sub_zero]
      gcongr
    · rw [max_eq_right h8, max_eq_left (neg_nonneg.2 h8)]
      nlinarith
  rw [integral_sub (hp.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul] at h5
  refine le_trans ?_ h5
  rw [le_div_iff₀ hl₁] at h4
  nlinarith

end EmbeddedContact
