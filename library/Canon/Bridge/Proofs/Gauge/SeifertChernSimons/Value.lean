import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.ChartWeights
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Stokes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Chern–Simons invariant of the flat connection on Seifert blocks

The connection glued from a pants model and three torus models commutes with itself off the
compact part of the pants and off the three shells of radii `1/4` to `1/2`, so its invariant is
the integral of the pants model over a slab plus the three torus integrals.

## Main results

* `Gauge.chernSimons_blocks`: the value `I₀ / 8π² + ∑ l i * m i`.
* `Gauge.chernSimons_blocks_eq`: for the models of `Gauge.exists_endModel` it is
  `∑ (b i * m i ^ 2 - k * m i + k ^ 2 / 4 * α i) / β i`.
-/

noncomputable section

open Set Filter Function MeasureTheory Matrix Manifold3 Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology

namespace Gauge

/-- The slab parameters off the ends. -/
def pantsMiddle : Set (Fin 3 → ℝ) := {t | ∀ i, planeProj t ∉ pantsEnd i}

theorem measurableSet_pantsMiddle : MeasurableSet pantsMiddle := by
  have h : ∀ i, IsOpen (pantsEnd i) := fun i => by
    fin_cases i
    exacts [isOpen_lt continuous_const continuous_norm,
      isOpen_lt (continuous_id.add continuous_const).norm continuous_const,
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const]
  have e : pantsMiddle = ⋂ i, (planeProj ⁻¹' pantsEnd i)ᶜ := by
    ext
    simp [pantsMiddle]
  rw [e]
  exact (isClosed_iInter fun i =>
    ((h i).preimage planeProj.continuous).isClosed_compl).measurableSet

theorem planeProj_mem_pantsZone {t : Fin 3 → ℝ} (h : t ∈ pantsMiddle) :
    planeProj t ∈ pantsZone ∧ planeProj t ∈ pantsRegion := by
  have h0 : ‖planeProj t‖ ≤ 6 := not_lt.1 (h 0)
  have h1 : 1 ≤ ‖planeProj t + 2‖ := not_lt.1 (h 1)
  have h2 : 1 ≤ ‖planeProj t - 2‖ := not_lt.1 (h 2)
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  · simp only [mem_union, Metric.mem_ball, Complex.dist_eq, sub_neg_eq_add, not_or, not_lt]
    exact ⟨by linarith, by linarith⟩

/-- The integral over a product of intervals of a product of functions of the coordinates. -/
theorem setIntegral_pi_prod (s : Fin 3 → Set ℝ) (f : Fin 3 → ℝ → ℝ) :
    (∫ t in Set.univ.pi s, ∏ i, f i (t i)) = ∏ i, ∫ r in s i, f i r := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

theorem sum_integral_circleWeight :
    ∑ j, ∫ s in Ioo (stripStart j) (stripStart j + 1), circleWeight j s = 1 := by
  have h : ∀ j, ∫ s in Ioo (stripStart j) (stripStart j + 1), circleWeight j s =
      ∫ s in (0 : ℝ)..1, circleWeight j s := fun j => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    simpa using Function.Periodic.intervalIntegral_add_eq (f := circleWeight j) (T := (1 : ℝ))
      (fun s => by simpa using circleWeight_add_int j s 1) (stripStart j) 0
  simp only [h, Fin.sum_univ_two]
  rw [← intervalIntegral.integral_add ((continuous_circleWeight 0).intervalIntegrable _ _)
    ((continuous_circleWeight 1).intervalIntegrable _ _)]
  simp [circleWeight_add]

theorem setIntegral_shell (m : ℤ) (l : ℝ) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) :
    ∑ j, ∑ j', (∫ t in shellDomain ∩ (strip 1 j ∩ strip 2 j'),
      shellCutoff (t 0) * (circleWeight j (t 1) * circleWeight j' (t 2)) *
        Canon.chernSimonsDensity (torusModel m l u) t) = 8 * Real.pi ^ 2 * (l * m) := by
  set G := fun r => 8 * Real.pi ^ 2 * l * m * deriv (fun r => Real.sin (windingProfile r) ^ 2) r
  have hG : ∀ r, shellCutoff r * G r = G r := fun r => by
    by_cases hr : r ∈ Icc (1 / 4 : ℝ) (1 / 2)
    · rw [shellCutoff_eq_one hr, one_mul]
    · have hc : ∃ c : ℝ, windingProfile =ᶠ[𝓝 r] fun _ => c := by
        rcases not_and_or.1 hr with h | h
        · exact ⟨0, (eventually_lt_nhds (not_le.1 h)).mono fun s hs =>
            windingProfile_of_le hs.le⟩
        · exact ⟨Real.pi / 2, (eventually_gt_nhds (not_le.1 h)).mono fun s hs =>
            windingProfile_of_ge hs.le⟩
      obtain ⟨c, hc⟩ := hc
      have : G r = 0 := by
        have e : (fun r => Real.sin (windingProfile r) ^ 2) =ᶠ[𝓝 r] fun _ => Real.sin c ^ 2 :=
          hc.mono fun s hs => by simp only [hs]
        simp [G, e.deriv_eq]
      rw [this, mul_zero]
  have hset : ∀ j j', shellDomain ∩ (strip 1 j ∩ strip 2 j') = Set.univ.pi
      ![Ioo (0 : ℝ) 2, Ioo (stripStart j) (stripStart j + 1),
        Ioo (stripStart j') (stripStart j' + 1)] := fun j j' => by
    ext t
    simp [shellDomain, strip, Fin.forall_fin_succ, and_assoc]
  have hsum : ∀ j j', (∫ t in shellDomain ∩ (strip 1 j ∩ strip 2 j'),
      shellCutoff (t 0) * (circleWeight j (t 1) * circleWeight j' (t 2)) *
        Canon.chernSimonsDensity (torusModel m l u) t) = (∫ r in Ioo (0 : ℝ) 2, G r) *
      ((∫ s in Ioo (stripStart j) (stripStart j + 1), circleWeight j s) *
        ∫ s in Ioo (stripStart j') (stripStart j' + 1), circleWeight j' s) := fun j j' => by
    rw [hset, show (fun t : Fin 3 → ℝ =>
        shellCutoff (t 0) * (circleWeight j (t 1) * circleWeight j' (t 2)) *
          Canon.chernSimonsDensity (torusModel m l u) t) =
        fun t => ∏ i, ![G, circleWeight j, circleWeight j'] i (t i) from funext fun t => by
      rw [chernSimonsDensity_torusModel m l hu hu', Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (circleWeight j (t 1) * circleWeight j' (t 2)) * hG (t 0),
      setIntegral_pi_prod, Fin.prod_univ_three]
    simp [mul_assoc]
  simp only [hsum, ← Finset.mul_sum, sum_integral_circleWeight, mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_two,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun r _ => (contDiff_windingProfile.sin.pow 2).differentiable (by simp) r)
      (((contDiff_windingProfile.sin.pow 2).continuous_deriv (by simp)).intervalIntegrable 0 2),
    windingProfile_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
    windingProfile_of_ge (by norm_num : (1 : ℝ) / 2 ≤ 2)]
  simp
  ring

variable {k : ℤ} {η : Fin 3 → ℝ} {v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
  {c : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}

/-- A model on the pants has no density at the ends. -/
theorem EndModel.density_eq_zero (h : EndModel k η v c) {t : Fin 3 → ℝ}
    (hne : planeProj t ≠ -2 ∧ planeProj t ≠ 2) (ht : t ∉ pantsMiddle) :
    Canon.chernSimonsDensity c t = 0 := by
  simp only [pantsMiddle, mem_ofPred_eq, not_forall, not_not] at ht
  obtain ⟨i, hi⟩ := ht
  refine chernSimonsDensity_of_commute (fun x y => ?_) (h.flat t hne)
  simp only [h.ends i t hi, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

theorem sum_setIntegral_pants (h : EndModel k η v c) {D : Set (Fin 3 → ℝ)} (hD : IsOpen D)
    (hsub : pantsMiddle ⊆ D) (hDne : ∀ t ∈ D, planeProj t ≠ -2 ∧ planeProj t ≠ 2) :
    ∑ j, (∫ t in D ∩ strip 2 j,
      pantsCutoff (planeProj t) * circleWeight j (t 2) * Canon.chernSimonsDensity c t) =
      ∫ t in pantsSlab, Canon.chernSimonsDensity c t := by
  set F := Canon.chernSimonsDensity c
  set C : Set (Fin 3 → ℝ) := planeProj ⁻¹' pantsRegion
  have hC : MeasurableSet C :=
    (isCompact_pantsRegion.isClosed.preimage planeProj.continuous).measurableSet
  have hms : ∀ j, MeasurableSet (strip 2 j) := fun j => (isOpen_strip 2 j).measurableSet
  have e : ∀ j, ∫ t in D ∩ strip 2 j, pantsCutoff (planeProj t) * circleWeight j (t 2) * F t =
      ∫ t in C ∩ strip 2 j, circleWeight j (t 2) * F t := fun j => by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hD.measurableSet.inter (hms j))
        (inter_subset_inter_left _ hsub) fun t ht => by
          exact mul_eq_zero_of_right _
            (h.density_eq_zero (hDne t ht.1.1) fun hm => ht.2 ⟨hm, ht.1.2⟩),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hC.inter (hms j))
        (inter_subset_inter_left (strip 2 j) fun t ht => (planeProj_mem_pantsZone ht).2)
        fun t ht => by
          exact mul_eq_zero_of_right _ (h.density_eq_zero (ne_of_mem_pantsRegion ht.1.1)
            fun hm => ht.2 ⟨hm, ht.1.2⟩)]
    refine setIntegral_congr_fun (measurableSet_pantsMiddle.inter (hms j)) fun t ht => ?_
    simp [pantsCutoff_eq_one ht.1]
  simp only [e]
  have hshift : ∀ t : Fin 3 → ℝ, planeProj (t + Pi.single 2 (1 : ℝ)) = planeProj t := fun t => by
    simp [planeProj]
  rw [sum_setIntegral_circleWeight hC (fun t => by simp only [C, mem_preimage, hshift])
    (chernSimonsDensity_add fun t w => by simpa using h.periodic 1 t w) fun j j' => ?_]
  · refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · have hsub : C ∩ strip 2 0 ⊆ pantsSlab := fun t ht =>
        ⟨ht.1, Ioo_subset_Icc_self (by simpa [strip, stripStart] using ht.2)⟩
      rw [sdiff_eq_empty.2 hsub, measure_empty]
    · refine measure_mono_null (t := {t : Fin 3 → ℝ | t 2 = 0} ∪ {t | t 2 = 1}) (fun t ht => ?_)
        (measure_union_null ?_ ?_)
      · obtain ⟨⟨hz, h0, h1⟩, hn⟩ := ht
        rcases h0.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · refine Or.inr (le_antisymm h1 (not_lt.1 fun hlt => hn ⟨hz, ?_⟩))
          simpa [strip, stripStart] using ⟨h0, hlt⟩
      all_goals
        rw [volume_pi]
        exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 2 _
  · set K : Set (Fin 3 → ℝ) := {t | planeProj t ∈ pantsRegion ∧ t 2 ∈ Icc (0 : ℝ) (3 / 2)}
    have hK : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isCompact_pantsRegion.isClosed.preimage planeProj.continuous).inter
          (isClosed_Icc.preimage (continuous_apply 2)))
        ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 8)).subset fun t ht => ?_)
      obtain ⟨⟨hz, -⟩, h2⟩ := ht
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hr := (Complex.abs_re_le_norm _).trans hz
      have hi := (Complex.abs_im_le_norm _).trans hz
      simp [planeProj] at hr hi
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro l
      fin_cases l <;> simp [Real.norm_eq_abs, abs_le] at hr hi ⊢ <;>
        constructor <;> linarith [h2.1, h2.2]
    refine IntegrableOn.mono_set ?_ (t := K) fun t ht => ⟨ht.1, ?_⟩
    · exact ((((continuous_circleWeight j).comp (continuous_apply 2)).continuousOn).mul
        ((continuousOn_chernSimonsDensity ((isOpen_ne.inter isOpen_ne).preimage
          planeProj.continuous) h.contDiffOn).mono fun t ht => ne_of_mem_pantsRegion ht.1))
        |>.integrableOn_compact hK
    · obtain ⟨h0, h1⟩ := ht.2
      fin_cases j' <;> simp [stripStart] at h0 h1 ⊢ <;> constructor <;> linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
theorem commute_of_pullback_eq_smul {A : Canon.MatrixOneForm (𝓡 3) N 2}
    {g : (Fin 3 → ℝ) → N} {t : Fin 3 → ℝ} {r : (Fin 3 → ℝ) → ℝ}
    {K : Matrix (Fin 2) (Fin 2) ℂ} (hs : Surjective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t))
    (h : ∀ w, A.pullback g t w = r w • K) (x y : EuclideanSpace ℝ (Fin 3)) :
    A (g t) x * A (g t) y = A (g t) y * A (g t) x := by
  obtain ⟨x', rfl⟩ := hs x
  obtain ⟨y', rfl⟩ := hs y
  have hx : A (g t) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t x') = r x' • K := h x'
  have hy : A (g t) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t y') = r y' • K := h y'
  rw [hx, hy]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

variable [T2Space N] [CompactSpace N] {o : Canon.ManifoldOrientation (𝓡 3) N}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks (Manifold.Orientation.ofOther o) α β a b)

omit [CompactSpace N] in
theorem isPositiveParametrisation_pants (j : Fin 2) :
    Canon.IsPositiveParametrisation o (pantsDomain B ∩ strip 2 j) (pantsChart B) where
  isOpen := (isOpen_pantsDomain B).inter (isOpen_strip 2 j)
  injOn s hs t ht he := by
    obtain ⟨n, rfl⟩ := (pantsChart_eq_iff B hs.1.1 ht.1.1).1 he
    have h : |((n : ℤ) : ℝ)| < 1 := by
      have := hs.2
      simp [strip] at this
      rw [abs_lt]
      constructor <;> linarith [ht.2.1, ht.2.2, this.1, this.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h
    simp [h]
  contMDiffOn t ht := (contMDiffAt_pantsChart B ht.1.1).contMDiffWithinAt
  isPositiveFrame t ht := (positive_pantsChart B ht.1.1).1

omit [T2Space N] [CompactSpace N] in
theorem isPositiveParametrisation_shell (i : Fin 3) (j j' : Fin 2) :
    Canon.IsPositiveParametrisation o (shellDomain ∩ (strip 1 j ∩ strip 2 j'))
      (shellChart B i) where
  isOpen := isOpen_shellDomain.inter ((isOpen_strip 1 j).inter (isOpen_strip 2 j'))
  injOn s hs t ht he := by
    obtain ⟨-, n₁, n₂, rfl⟩ := (shellChart_eq_iff B hs.1.1 ht.1.1).1 he
    obtain ⟨h₁, h₂⟩ := hs.2
    simp [strip] at h₁ h₂
    have e₁ : |((n₁ : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.2.1.1, ht.2.1.2, h₁.1, h₁.2]
    have e₂ : |((n₂ : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.2.2.1, ht.2.2.2, h₂.1, h₂.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at e₁ e₂
    simp [e₁, e₂]
  contMDiffOn := (contMDiff_shellChart B i).contMDiffOn
  isPositiveFrame p hp := (positive_shellChart B i hp.1.1).1

/-- **The invariant of the connection on the blocks.** -/
theorem chernSimons_blocks (h : EndModel k η v c) (m : Fin 3 → ℤ) (l : Fin 3 → ℝ)
    {A : Canon.MatrixOneForm (𝓡 3) N 2} (hflat : Canon.IsFlatConnection A)
    (hP : ∀ t ∈ pantsDomain B, ∀ w, A.pullback (pantsChart B) t w = c t w)
    (hS : ∀ i, ∀ p ∈ shellDomain, ∀ w,
      A.pullback (shellChart B i) p w = torusModel (m i) (l i) (v i) p w)
    (hC : ∀ i, ∀ t ∈ coreDomain, ∀ w, A.pullback (coreChart B i) t w =
      (-(2 * Real.pi * l i * w 2)) • conjAxis (v i))
    {S : ℝ} (hI : Canon.IsChernSimonsInvariant o A S) :
    S = 1 / (8 * Real.pi ^ 2) * (∫ t in pantsSlab, Canon.chernSimonsDensity c t) +
      ∑ i, l i * m i := by
  choose ρP hρP hsP hzP using exists_pantsWeight B
  choose ρS hρS hsS hzS hzS' using exists_shellWeight B
  let ρ : Fin 2 ⊕ (Fin 3 × Fin 2 × Fin 2) → C(N, ℝ) :=
    Sum.elim ρP fun q => ρS q.1 q.2.1 q.2.2
  let p : Fin 2 ⊕ (Fin 3 × Fin 2 × Fin 2) → (Fin 3 → ℝ) → N :=
    Sum.elim (fun _ => pantsChart B) fun q => shellChart B q.1
  let U : Fin 2 ⊕ (Fin 3 × Fin 2 × Fin 2) → Set (Fin 3 → ℝ) :=
    Sum.elim (fun j => pantsDomain B ∩ strip 2 j)
      fun q => shellDomain ∩ (strip 1 q.2.1 ∩ strip 2 q.2.2)
  have key := chernSimons_eq_sum_of_commute hflat hI (U := U) (p := p) (ρ := ρ)
    (Sum.forall.2 ⟨isPositiveParametrisation_pants B,
      fun q => isPositiveParametrisation_shell B q.1 q.2.1 q.2.2⟩)
    (Sum.forall.2 ⟨hsP, fun q => hsS q.1 q.2.1 q.2.2⟩) fun x hx => by
      rcases exists_mem_charts B x with ⟨t, ht, rfl⟩ | ⟨i, q, hq, rfl⟩ | ⟨i, t, ht, rfl⟩
      · by_cases hm : t ∈ pantsMiddle
        · refine absurd ?_ hx
          have hz : ∀ i j j', ρS i j j' (pantsChart B t) = 0 := fun i j j' =>
            by_contra fun hne => hm i (endRegion_subset_pantsEnd i (hzS' i j j' _ hne t ht rfl))
          simp [ρ, Fintype.sum_sum_type, hz, hρP _ t ht, pantsCutoff_eq_one hm, circleWeight_add]
        · simp only [pantsMiddle, mem_ofPred_eq, not_forall, not_not] at hm
          obtain ⟨i, hi⟩ := hm
          exact commute_of_pullback_eq_smul (positive_pantsChart B ht.1).2.2
            fun w => (hP t ht w).trans (h.ends i t hi w)
      · have hsurj := (positive_shellChart B i hq.1).2.2
        rcases lt_or_ge (q 0) (1 / 4) with hlo | hlo
        · exact commute_of_pullback_eq_smul hsurj
            fun w => (hS i q hq w).trans (torusModel_inner _ _ _ hlo w)
        rcases lt_or_ge (1 / 2) (q 0) with hhi | hhi
        · exact commute_of_pullback_eq_smul hsurj
            fun w => (hS i q hq w).trans (torusModel_outer _ _ _ hhi w)
        refine absurd ?_ hx
        have hz : ∀ j, ρP j (shellChart B i q) = 0 := fun j =>
          by_contra fun hne => hzP j _ hne i q hq rfl
        have hz' : ∀ i', i' ≠ i → ∀ j j', ρS i' j j' (shellChart B i q) = 0 :=
          fun i' hne j j' => by_contra fun h' => hne (hzS i' j j' _ h' i q hq rfl).symm
        simp only [ρ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hz, Finset.sum_const_zero,
          zero_add, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i (fun i' _ hne => by simp [hz' i' hne]) (by simp)]
        simp only [hρS _ _ _ q hq, shellCutoff_eq_one ⟨hlo, hhi⟩, one_mul, ← Finset.mul_sum,
          sum_circleWeight, mul_one]
      · exact commute_of_pullback_eq_smul (positive_coreChart B i t).2.2 (hC i t ht)
  have eP : ∀ j, Canon.chernSimonsIntegral A (U (.inl j)) (p (.inl j)) (ρ (.inl j)) =
      1 / (8 * Real.pi ^ 2) * ∫ t in pantsDomain B ∩ strip 2 j,
        pantsCutoff (planeProj t) * circleWeight j (t 2) * Canon.chernSimonsDensity c t :=
    fun j => congrArg (1 / (8 * Real.pi ^ 2) * ·) <| setIntegral_congr_fun
      ((isOpen_pantsDomain B).inter (isOpen_strip 2 j)).measurableSet fun t ht =>
        congrArg₂ (· * ·) (hρP j t ht.1) (Canon.chernSimonsDensity_congr
          (eventually_of_mem ((isOpen_pantsDomain B).mem_nhds ht.1) fun z hz =>
            funext fun w => hP z hz w))
  have eS : ∀ i j j', Canon.chernSimonsIntegral A (U (.inr (i, j, j'))) (p (.inr (i, j, j')))
      (ρ (.inr (i, j, j'))) = 1 / (8 * Real.pi ^ 2) *
        ∫ t in shellDomain ∩ (strip 1 j ∩ strip 2 j'),
          shellCutoff (t 0) * (circleWeight j (t 1) * circleWeight j' (t 2)) *
            Canon.chernSimonsDensity (torusModel (m i) (l i) (v i)) t :=
    fun i j j' => congrArg (1 / (8 * Real.pi ^ 2) * ·) <| setIntegral_congr_fun
      (isOpen_shellDomain.inter ((isOpen_strip 1 j).inter (isOpen_strip 2 j'))).measurableSet
      fun t ht => congrArg₂ (· * ·) (hρS i j j' t ht.1) (Canon.chernSimonsDensity_congr
          (eventually_of_mem (isOpen_shellDomain.mem_nhds ht.1) fun z hz =>
            funext fun w => hS i z hz w))
  have hmid : pantsMiddle ⊆ pantsDomain B := fun t ht =>
    mem_pantsDomain_of_mem_pantsZone B (planeProj_mem_pantsZone ht).1
  rw [key, Fintype.sum_sum_type, Fintype.sum_congr _ _ eP, ← Finset.mul_sum,
    sum_setIntegral_pants h (isOpen_pantsDomain B) hmid
      fun t ht => planeProj_ne_of_mem_domain ht.1]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hu, -⟩ := mem_specialUnitaryGroup_iff.1 (h.mem i)
  rw [Fintype.sum_prod_type]
  simp only [eS, ← Finset.mul_sum]
  rw [setIntegral_shell (m i) (l i) (mem_unitaryGroup_iff'.1 hu) (mem_unitaryGroup_iff.1 hu)]
  field_simp

/-- **The Chern–Simons values of the flat connections on Seifert blocks.** -/
theorem chernSimons_blocks_eq (h : EndModel k η v c)
    (hint : (∫ t in pantsSlab, Canon.chernSimonsDensity c t) =
      -(4 * Real.pi ^ 2 * k * ∑ i, η i))
    (hβ : ∀ i, β i ≠ 0) (m : Fin 3 → ℤ) (hm : ∀ i, η i * β i + k / 2 * α i = m i)
    {A : Canon.MatrixOneForm (𝓡 3) N 2} (hflat : Canon.IsFlatConnection A)
    (hP : ∀ t ∈ pantsDomain B, ∀ w, A.pullback (pantsChart B) t w = c t w)
    (hS : ∀ i, ∀ p ∈ shellDomain, ∀ w, A.pullback (shellChart B i) p w =
      torusModel (m i) (longitudeWeight k η a b i) (v i) p w)
    (hC : ∀ i, ∀ t ∈ coreDomain, ∀ w, A.pullback (coreChart B i) t w =
      (-(2 * Real.pi * longitudeWeight k η a b i * w 2)) • conjAxis (v i))
    {S : ℝ} (hI : Canon.IsChernSimonsInvariant o A S) :
    S = ∑ i, ((b i : ℝ) * m i ^ 2 - k * m i + (k : ℝ) ^ 2 / 4 * α i) / β i := by
  rw [chernSimons_blocks B h m _ hflat hP hS hC hI, hint, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (α i : ℝ) * b i - β i * a i = 1 := mod_cast B.det i
  have hb : (β i : ℝ) ≠ 0 := mod_cast hβ i
  rw [longitudeWeight, ← hm i]
  field_simp
  linear_combination (-(64 * β i * k * η i + 32 * (k : ℝ) ^ 2 * α i)) * hd

end Gauge

end
