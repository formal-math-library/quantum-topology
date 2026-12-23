import Canon.Lemmas.Analysis.Quasiconformal.Differentiable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Quasiconformal embeddings along lines

A quasiconformal embedding maps null subsets of almost every line of a given direction to sets
whose Lipschitz projections are null (Gehring). Hence an oscillation of a Lipschitz function of
the image is bounded by the integral along the line of the length of the gradient.

## Main results

* `Quasiconformal.IsEmbeddingOn.ae_volume_image_eq_zero`
* `Quasiconformal.IsEmbeddingOn.ae_clamp_sub_le`
* `Quasiconformal.IsEmbeddingOn.lintegral_pullbackGrad_pow_le`
-/

open Set Metric Filter MeasureTheory Module
open scoped Topology ENNReal NNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {U : Set E}

/-- Almost every line of a given direction has tubes of radius `r` whose image has measure of
order `r ^ (n - 1)`. -/
theorem exists_tube_bound {v : E} (hv : v ≠ 0) (ν : Measure E) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂μ, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      ∀ T : Set E, T ⊆ {z | ∃ t : ℝ, dist z (x + t • v) ≤ R} →
        ν.real T ≤ C * R ^ (finrank ℝ E - 1) := by
  obtain ⟨φ, hφ1, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hφv0 : φ v ≠ 0 := by rw [hφv]; simpa using hv
  set p : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - φ.smulRight ((φ v)⁻¹ • v)
  have hp : ∀ z, p z ∈ φ.ker := fun z => by
    simp [p, LinearMap.mem_ker, hφv0]
  set π : E →L[ℝ] φ.ker := p.codRestrict φ.ker hp
  have hπv : π v = 0 := by
    apply Subtype.ext
    change v - φ v • (φ v)⁻¹ • v = 0
    rw [smul_smul, mul_inv_cancel₀ hφv0, one_smul, sub_self]
  have hsurj : Function.Surjective π := fun q => ⟨q, by
    apply Subtype.ext
    have : φ (q : E) = 0 := q.2
    simp [π, p, this]⟩
  have hdim : finrank ℝ φ.ker = finrank ℝ E - 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero
      (f := (φ : E →ₗ[ℝ] ℝ)) (fun h => hφv0 (by simpa using LinearMap.congr_fun h v))
    change finrank ℝ φ.ker + 1 = finrank ℝ E at h
    omega
  set m : Measure φ.ker := Measure.addHaar
  have hmap : Measure.QuasiMeasurePreserving π μ m := by
    obtain ⟨c, -, hc⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar (L := (π : E →ₗ[ℝ] φ.ker))
      μ m hsurj
    exact ⟨π.continuous.measurable, hc ▸ Measure.smul_absolutelyContinuous⟩
  have : IsFiniteMeasure (ν.map π) := Measure.isFiniteMeasure_map ν π
  have key : ∀ᵐ q ∂m, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      (ν.map π).real (closedBall q R) ≤ C * R ^ (finrank ℝ E - 1) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (ν.map π) m, (ν.map π).rnDeriv_lt_top m]
      with q hq hfin
    obtain ⟨L, hL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hfin
    obtain ⟨ε, hε, hεr⟩ := Metric.mem_nhdsWithin_iff.1 (hq.eventually_le_const hL.1)
    refine ⟨L * m.real (closedBall 0 1), ε, by positivity, hε, fun R hR hRε => ?_⟩
    have h1 : ν.map π (closedBall q R) / m (closedBall q R) ≤ L :=
      hεr ⟨by simpa [abs_of_pos hR] using hRε, hR⟩
    rw [ENNReal.div_le_iff (measure_closedBall_pos m q hR).ne' measure_closedBall_lt_top.ne,
      Measure.addHaar_closedBall' m q hR.le, hdim] at h1
    calc (ν.map π).real (closedBall q R)
        ≤ ((L : ℝ≥0∞) * (ENNReal.ofReal (R ^ (finrank ℝ E - 1)) * m (closedBall 0 1))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)) h1
      _ = _ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
            ENNReal.toReal_ofReal (by positivity), Measure.real]
          ring
  filter_upwards [hmap.ae key] with x hx
  obtain ⟨C, ε, hC, hε, hb⟩ := hx
  refine ⟨C * (‖π‖ + 1) ^ (finrank ℝ E - 1), ε / (‖π‖ + 1), by positivity, by positivity,
    fun R hR hRε T hT => ?_⟩
  rw [lt_div_iff₀ (by positivity), mul_comm] at hRε
  calc ν.real T ≤ ν.real (π ⁻¹' closedBall (π x) ((‖π‖ + 1) * R)) := by
        refine measureReal_mono (fun z hz => ?_)
        obtain ⟨t, ht⟩ := hT hz
        rw [mem_preimage, mem_closedBall]
        calc dist (π z) (π x) = dist (π z) (π (x + t • v)) := by simp [hπv]
          _ ≤ ‖π‖ * dist z (x + t • v) := π.lipschitz.dist_le_mul _ _
          _ ≤ (‖π‖ + 1) * R := by
              have := mul_le_mul_of_nonneg_left ht (norm_nonneg π)
              nlinarith
    _ = (ν.map π).real (closedBall (π x) ((‖π‖ + 1) * R)) := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply π.continuous.measurable measurableSet_closedBall]
    _ ≤ C * ((‖π‖ + 1) * R) ^ (finrank ℝ E - 1) := hb _ (by positivity) hRε
    _ = _ := by rw [mul_pow]; ring

/-- A nonnegative number is at most `l` plus its `n`-th power over `l ^ (n - 1)`. -/
theorem le_add_pow_div {d l : ℝ} (hd : 0 ≤ d) (hl : 0 < l) {n : ℕ} (hn : 1 ≤ n) :
    d ≤ l + d ^ n / l ^ (n - 1) := by
  rcases le_total d l with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine le_add_of_nonneg_of_le hl.le ?_
    rw [le_div_iff₀ (by positivity)]
    calc d * l ^ (n - 1) ≤ d * d ^ (n - 1) := by gcongr
      _ = d ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]

/-- On almost every line of a given direction, null sets have images with null projections. -/
theorem IsEmbeddingOn.ae_volume_image_eq_zero (hf : IsEmbeddingOn f U) (hn : 2 ≤ finrank ℝ E)
    {v : E} (hv : v ≠ 0) :
    ∀ᵐ x ∂μ, ∀ {L : ℝ≥0} {h : E → ℝ}, LipschitzWith L h → ∀ Z ⊆ Icc (0 : ℝ) 1,
      (∀ t ∈ Z, x + t • v ∈ U) → volume Z = 0 →
        volume ((fun t : ℝ => h (f (x + t • v))) '' Z) = 0 := by
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨H, hH1, hH⟩ := hf.exists_distortion_one_le
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  obtain ⟨ν, hνf, hν⟩ := hf.exists_imageMeasure μ
  filter_upwards [exists_tube_bound μ hv ν] with x ⟨C, ε, hC, hε, hb⟩
  intro L h hh Z hZ hZU hZ0
  set n := finrank ℝ E
  set ω := μ.real (closedBall (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne'
    measure_closedBall_lt_top.ne
  set A : ℝ := H ^ n * 8 * C * (2 * ‖v‖) ^ (n - 1) / ω
  have hA : 0 ≤ A := by positivity
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun e he _ => ?_) zero_le
  rw [zero_add]
  set η : ℝ := (e : ℝ) / (4 * (L + 1))
  have hη : 0 < η := by have : (0 : ℝ) < e := he; positivity
  set c : ℝ := max 1 (A / η)
  have hc : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hcA : A / c ^ (n - 1) ≤ η := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hη]
    exact (le_max_right _ _).trans (le_self_pow₀ hc (by omega))
  obtain ⟨O, hZO, hO, hO'⟩ := exists_isOpen_lt_of_lt Z (ENNReal.ofReal (η / c))
    (hZ0 ▸ ENNReal.ofReal_pos.2 (by positivity))
  set Zk : ℕ → Set ℝ := fun k => {t ∈ Z | ball t (1 / ((k : ℝ) + 1)) ⊆ O ∧
    ∀ r, 0 < r → r < 1 / ((k : ℝ) + 1) → closedBall (x + t • v) (2 * r) ⊆ U ∧ ∀ y z,
      dist y (x + t • v) = r → dist z (x + t • v) = 2 * r →
        dist (f y) (f (x + t • v)) ≤ H * dist (f z) (f (x + t • v))}
  have hmono : Monotone Zk := fun k l hkl t ⟨htZ, htO, htr⟩ => by
    have hle : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
    exact ⟨htZ, (ball_subset_ball hle).trans htO, fun r hr hr' => htr r hr (hr'.trans_le hle)⟩
  have hcover : Z ⊆ ⋃ k, Zk k := fun t ht => by
    have hd : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by
          simp only [mem_Ioi]; positivity⟩
    have he' := (hd.eventually (eventually_closedBall_subset hf.isOpen (hZU t ht))).and
      (hH _ (hZU t ht) 2 one_lt_two)
    obtain ⟨a, ha, har⟩ := Metric.mem_nhdsWithin_iff.1 he'
    obtain ⟨b, hb', hbO⟩ := Metric.isOpen_iff.1 hO t (hZO ht)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min ha hb')
    rw [lt_min_iff] at hk
    exact mem_iUnion.2 ⟨k, ht, (ball_subset_ball hk.2.le).trans hbO,
      fun r hr hr' => har ⟨by simpa [abs_of_pos hr] using hr'.trans hk.1, hr⟩⟩
  refine (measure_mono (image_mono hcover)).trans ?_
  rw [image_iUnion, Monotone.measure_iUnion (fun _ _ hkl => image_mono (hmono hkl))]
  refine iSup_le fun k => ?_
  set d : ℝ := 1 / ((k : ℝ) + 1)
  have hd : 0 < d := by positivity
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨r, hr, hrd, hrv, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r < d ∧ r * ‖v‖ < d ∧ 2 * (r * ‖v‖) < ε := by
    have hm : 0 < min d ε / (‖v‖ + 1) := by positivity
    refine ⟨min d ε / (‖v‖ + 1) / 2, half_pos hm, ?_⟩
    have h1 : min d ε / (‖v‖ + 1) * (‖v‖ + 1) = min d ε := div_mul_cancel₀ _ (by positivity)
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [min_le_left d ε, min_le_right d ε]
  classical
  set I : Finset ℤ := (Finset.Icc 0 ⌊1 / r⌋).filter fun j => ∃ t ∈ Zk k, ⌊t / r⌋ = j
  have hI : ∀ j ∈ I, ∃ t ∈ Zk k, ⌊t / r⌋ = j := fun j hj => (Finset.mem_filter.1 hj).2
  choose! τ hτZ hτj using hI
  have hτI : ∀ t ∈ Zk k, ⌊t / r⌋ ∈ I := fun t ht => by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Int.floor_nonneg.2 ?_, ?_⟩, t, ht, rfl⟩
    · exact div_nonneg (hZ ht.1).1 hr.le
    · gcongr; exact (hZ ht.1).2
  have hIcc : ∀ j ∈ I, (j : ℝ) * r ≤ τ j ∧ τ j < ((j : ℝ) + 1) * r := fun j hj => by
    have h1 := Int.floor_le (τ j / r)
    have h2 := Int.lt_floor_add_one (τ j / r)
    rw [hτj j hj] at h1 h2
    exact ⟨(le_div_iff₀ hr).1 h1, (div_lt_iff₀ hr).1 h2⟩
  set R : ℝ := 2 * (r * ‖v‖)
  have hR : 0 < R := by positivity
  set B : ℤ → Set E := fun j => closedBall (x + τ j • v) R
  -- the number of intervals
  have hcard : (I.card : ℝ) * r ≤ η / c := by
    have hdis : (I : Set ℤ).PairwiseDisjoint fun j : ℤ => Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r) := by
      intro i _ j _ hij
      refine disjoint_left.2 fun t hi hj => hij ?_
      have key : ∀ {l : ℤ}, t ∈ Ico ((l : ℝ) * r) (((l : ℝ) + 1) * r) → ⌊t / r⌋ = l :=
        fun {l} hl => Int.floor_eq_iff.2 ⟨(le_div_iff₀ hr).2 hl.1, (div_lt_iff₀ hr).2 hl.2⟩
      rw [← key hi, key hj]
    have hle : volume (⋃ j ∈ I, Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r)) ≤ ENNReal.ofReal (η / c) := by
      refine (measure_mono (iUnion₂_subset fun j hj t ht => ?_)).trans hO'.le
      refine (hτZ j hj).2.1 (mem_ball.2 ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith [hIcc j hj, ht.1, ht.2]
    rw [measure_biUnion_finset hdis fun _ _ => measurableSet_Ico] at hle
    simp only [Real.volume_Ico, add_mul, one_mul, add_sub_cancel_left, Finset.sum_const,
      nsmul_eq_mul] at hle
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    exact hle
  -- the overlap
  have hsum : ∑ j ∈ I, ν.real (B j) ≤ 8 * C * R ^ (n - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ℤ => j % 8) (t := Finset.Ico 0 8)
      fun j _ => Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩]
    refine (Finset.sum_le_sum (g := fun _ => C * R ^ (n - 1)) fun i _ => ?_).trans (by simp; linarith)
    have hdis : ((I.filter fun j => j % 8 = i : Finset ℤ) : Set ℤ).PairwiseDisjoint B := by
      intro a ha b hb' hab
      simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb'
      refine disjoint_left.2 fun z hza hzb => ?_
      have h1 := dist_triangle_left (x + τ a • v) (x + τ b • v) z
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at h1
      have h2 : |τ a - τ b| ≤ 4 * r := by
        refine le_of_mul_le_mul_right ?_ hv0
        calc _ ≤ dist z (x + τ a • v) + dist z (x + τ b • v) := h1
          _ ≤ R + R := add_le_add (mem_closedBall.1 hza) (mem_closedBall.1 hzb)
          _ = _ := by simp only [R]; ring
      rw [abs_le] at h2
      have h4 : 8 ≤ a - b ∨ 8 ≤ b - a := by omega
      rcases h4 with h4 | h4 <;>
      · have h4' := (Int.cast_le (R := ℝ)).2 h4
        push_cast at h4'
        nlinarith [hIcc a ha.1, hIcc b hb'.1, mul_le_mul_of_nonneg_right h4' hr.le]
    rw [← measureReal_biUnion_finset hdis fun _ _ => measurableSet_closedBall]
    refine hb R hR hrε _ (iUnion₂_subset fun j _ z hz => ⟨τ j, mem_closedBall.1 hz⟩)
  -- the images
  set D : ℤ → ℝ := fun j => c * r + H ^ n * ν.real (B j) / (ω * (c * r) ^ (n - 1))
  have hsub : (fun t : ℝ => h (f (x + t • v))) '' Zk k ⊆
      ⋃ j ∈ I, closedBall (h (f (x + τ j • v))) (L * D j) := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_iUnion₂.2 ⟨_, hτI t ht, mem_closedBall.2 ((hh.dist_le_mul _ _).trans ?_)⟩
    refine mul_le_mul_of_nonneg_left ?_ L.2
    set j := ⌊t / r⌋
    have hj : j ∈ I := hτI t ht
    refine (le_add_pow_div dist_nonneg (mul_pos hc0 hr) (show 1 ≤ n by omega)).trans ?_
    simp only [D]
    gcongr c * r + ?_
    rw [← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ hω]
    set y := x + τ j • v
    set ρ := dist (x + t • v) y
    have hρR : ρ ≤ r * ‖v‖ := by
      have hρeq : ρ = |t - τ j| * ‖v‖ := by
        simp only [ρ, y, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      rw [hρeq]
      gcongr
      rw [abs_le]
      have h1 := Int.floor_le (t / r)
      have h2 := Int.lt_floor_add_one (t / r)
      rw [le_div_iff₀ hr] at h1
      rw [div_lt_iff₀ hr] at h2
      constructor <;> nlinarith [hIcc j hj]
    rcases (dist_nonneg (x := x + t • v) (y := y)).eq_or_lt with h0 | h0
    · have : x + t • v = y := dist_eq_zero.1 h0.symm
      rw [this, dist_self, zero_pow (by omega), zero_mul]
      positivity
    obtain ⟨hsubU, hdis⟩ := (hτZ j hj).2.2 ρ h0 (hρR.trans_lt hrv)
    have key := hf.ofReal_dist_pow_le μ (by positivity) hH0 (show ρ ≤ 2 * ρ by linarith) hsubU
      (fun z hz => hdis _ z rfl hz) hν
    have key' := key.trans (mul_le_mul_right (measure_mono (closedBall_subset_closedBall
      (show 2 * ρ ≤ R by simp only [R]; linarith))) _)
    have key'' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) key'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at key''
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_closedBall]
  have hD : ∀ j, 0 ≤ D j := fun j => by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity [hD j], ← Finset.mul_sum,
    ← Finset.mul_sum, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hDsum : ∑ j ∈ I, D j ≤ 2 * η := by
    simp only [D, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
      ← Finset.mul_sum]
    refine (add_le_add (b := η) ?_ ?_).trans_eq (two_mul η).symm
    · have := mul_le_mul_of_nonneg_left hcard hc0.le
      rw [mul_div_cancel₀ _ hc0.ne'] at this
      linarith
    · refine le_trans ?_ hcA
      calc (H ^ n * ∑ j ∈ I, ν.real (B j)) / (ω * (c * r) ^ (n - 1))
          ≤ H ^ n * (8 * C * R ^ (n - 1)) / (ω * (c * r) ^ (n - 1)) := by gcongr
        _ = A / c ^ (n - 1) := by
            simp only [A, R, mul_pow]
            field_simp
  calc 2 * ((L : ℝ) * ∑ j ∈ I, D j) ≤ 2 * ((L : ℝ) * (2 * η)) := by gcongr
    _ ≤ 4 * ((L : ℝ) + 1) * η := by nlinarith [L.2]
    _ = e := by simp only [η]; field_simp

/-- The length of the gradient of a function of the image, pulled back. -/
def pullbackGrad (f : E → E) (U A : Set E) (ρ : E → ℝ) : E → ℝ≥0∞ :=
  {y ∈ U | f y ∈ A}.indicator fun y => ENNReal.ofReal (ρ (f y) * ‖fderiv ℝ f y‖)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The points of `U` sent into an open set form an open set. -/
theorem IsEmbeddingOn.isOpen_setOf_mem (hf : IsEmbeddingOn f U) {A : Set E} (hA : IsOpen A) :
    IsOpen {y ∈ U | f y ∈ A} :=
  hf.continuousOn.isOpen_inter_preimage hf.isOpen hA

/-- The pulled back gradient is measurable. -/
theorem IsEmbeddingOn.measurable_pullbackGrad (hf : IsEmbeddingOn f U) {A : Set E} (hA : IsOpen A)
    {ρ : E → ℝ} (hρ : ContinuousOn ρ A) : Measurable (pullbackGrad f U A ρ) := by
  classical
  have h1 : Measurable ({y ∈ U | f y ∈ A}.piecewise (fun y => ρ (f y)) 0) :=
    (hρ.comp (hf.continuousOn.mono fun _ h => h.1) fun _ h => h.2).measurable_piecewise
      continuousOn_const (hf.isOpen_setOf_mem hA).measurableSet
  have : pullbackGrad f U A ρ = {y ∈ U | f y ∈ A}.indicator fun y =>
      ENNReal.ofReal ({y ∈ U | f y ∈ A}.piecewise (fun y => ρ (f y)) 0 y * ‖fderiv ℝ f y‖) :=
    indicator_congr fun y hy => by rw [piecewise_eq_of_mem _ _ _ hy]
  rw [this]
  exact (ENNReal.measurable_ofReal.comp
    (h1.mul (measurable_fderiv ℝ f).norm)).indicator (hf.isOpen_setOf_mem hA).measurableSet

/-- The clamped oscillation along almost every segment is at most the integral of the gradient. -/
theorem IsEmbeddingOn.ae_clamp_sub_le (hf : IsEmbeddingOn f U) (hn : 2 ≤ finrank ℝ E) (v : E)
    {L : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith L u) {A : Set E} (hA : IsOpen A) {ρ : E → ℝ}
    (hd : ∀ y ∈ A, ∃ D : E →L[ℝ] ℝ, HasFDerivAt u D y ∧ ‖D‖ ≤ ρ y)
    (h01 : ∀ y, u y ∈ Ioo (0 : ℝ) 1 → y ∈ A) :
    ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ U) →
      ENNReal.ofReal |max 0 (min 1 (u (f (x + v)))) - max 0 (min 1 (u (f x)))| ≤
        ENNReal.ofReal ‖v‖ * ∫⁻ t in Icc (0 : ℝ) 1, pullbackGrad f U A ρ (x + t • v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hf.ae_differentiableAt μ))
  have hline : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, x + t • v ∈ Nᶜ := by
    have h := (ae_ae_add_linearMap_mem_iff (LinearMap.toSpanSingleton ℝ E v) volume μ
      hNm.compl).2 (compl_mem_ae_iff.2 hN0)
    simpa using h
  filter_upwards [hf.ae_volume_image_eq_zero μ hn hv, hline] with x hnull hae hseg
  set h : ℝ → ℝ := fun t => u (f (x + t • v))
  have hc : ContinuousOn h (Icc 0 1) :=
    hu.continuous.comp_continuousOn (hf.continuousOn.comp (by fun_prop) hseg)
  set W := {y ∈ U | f y ∈ A}
  set G := Icc (0 : ℝ) 1 ∩ (fun t : ℝ => x + t • v) ⁻¹' (W ∩ {y | DifferentiableAt ℝ f y})
  set Z := Icc (0 : ℝ) 1 ∩ (fun t : ℝ => x + t • v) ⁻¹' N
  have hGm : MeasurableSet G := measurableSet_Icc.inter (((hf.isOpen_setOf_mem hA).measurableSet.inter
    (measurableSet_of_differentiableAt ℝ f)).preimage (by fun_prop))
  have hZ0 : volume Z = 0 := measure_mono_null inter_subset_right
    (by simpa [ae_iff, preimage] using hae)
  have hder : ∀ t ∈ G, ∃ d : ℝ, HasDerivAt h d t ∧
      ENNReal.ofReal |d| ≤ ENNReal.ofReal ‖v‖ * pullbackGrad f U A ρ (x + t • v) := fun t ht => by
    obtain ⟨D, hD, hDρ⟩ := hd _ ht.2.1.2
    refine ⟨D (fderiv ℝ f (x + t • v) v), ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact hD.comp_hasDerivAt t ((DifferentiableAt.hasFDerivAt ht.2.2).comp_hasDerivAt t h1)
    · rw [pullbackGrad, indicator_of_mem ht.2.1, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |D (fderiv ℝ f (x + t • v) v)| ≤ ‖D‖ * ‖fderiv ℝ f (x + t • v) v‖ := D.le_opNorm _
        _ ≤ ρ (f (x + t • v)) * (‖fderiv ℝ f (x + t • v)‖ * ‖v‖) :=
            mul_le_mul hDρ ((fderiv ℝ f _).le_opNorm _) (norm_nonneg _)
              ((norm_nonneg _).trans hDρ)
        _ = _ := by ring
  choose! d hd' hdle using hder
  set w₀ := max 0 (min 1 (u (f x)))
  set w₁ := max 0 (min 1 (u (f (x + v))))
  have hsub : Ioo (min w₀ w₁) (max w₀ w₁) ⊆ h '' (G ∪ Z) := by
    intro y hy
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_lt (le_min (le_max_left _ _) (le_max_left _ _)) hy.1, hy.2.trans_le ?_⟩
      exact max_le (max_le zero_le_one (min_le_left _ _)) (max_le zero_le_one (min_le_left _ _))
    have hbetween : y ∈ uIcc (h 0) (h 1) := by
      have h0 : h 0 = u (f x) := by simp [h]
      have h1 : h 1 = u (f (x + v)) := by simp [h]
      rw [h0, h1, mem_uIcc]
      simp only [w₀, w₁] at hy
      rcases le_total (u (f x)) (u (f (x + v))) with hle | hle
      · left
        constructor
        · by_contra hlt; push Not at hlt
          exact hy.1.not_ge (le_min (le_max_of_le_right (le_min hy01.2.le hlt.le))
            (le_max_of_le_right (le_min hy01.2.le (hlt.le.trans hle))))
        · by_contra hlt; push Not at hlt
          exact hy.2.not_ge (max_le (max_le hy01.1.le ((min_le_right _ _).trans (hle.trans hlt.le)))
            (max_le hy01.1.le ((min_le_right _ _).trans hlt.le)))
      · right
        constructor
        · by_contra hlt; push Not at hlt
          exact hy.1.not_ge (le_min (le_max_of_le_right (le_min hy01.2.le (hlt.le.trans hle)))
            (le_max_of_le_right (le_min hy01.2.le hlt.le)))
        · by_contra hlt; push Not at hlt
          exact hy.2.not_ge (max_le (max_le hy01.1.le ((min_le_right _ _).trans hlt.le))
            (max_le hy01.1.le ((min_le_right _ _).trans (hle.trans hlt.le))))
    obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le zero_le_one]) hbetween
    rw [uIcc_of_le zero_le_one] at ht
    refine ⟨t, ?_, hty⟩
    by_cases htN : x + t • v ∈ N
    · exact Or.inr ⟨ht, htN⟩
    · refine Or.inl ⟨ht, ⟨hseg t ht, h01 _ ?_⟩, ?_⟩
      · change h t ∈ _; rwa [hty]
      · by_contra hnd
        exact htN (hN fun h => hnd (h (hseg t ht)))
  calc ENNReal.ofReal |w₁ - w₀| = volume (Ioo (min w₀ w₁) (max w₀ w₁)) := by
        rw [Real.volume_Ioo, max_sub_min_eq_abs, abs_sub_comm]
    _ ≤ volume (h '' G) + volume (h '' Z) := by
        refine (measure_mono hsub).trans ?_
        rw [image_union]
        exact measure_union_le _ _
    _ = volume (h '' G) := by
        rw [hnull hu Z inter_subset_left (fun t ht => hseg t ht.1) hZ0, add_zero]
    _ ≤ ∫⁻ t in G, ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (d t)).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hGm fun t ht =>
          (hd' t ht).hasDerivWithinAt.hasFDerivWithinAt
    _ ≤ ∫⁻ t in G, ENNReal.ofReal ‖v‖ * pullbackGrad f U A ρ (x + t • v) := by
        refine setLIntegral_mono' hGm fun t ht => ?_
        simpa [ContinuousLinearMap.det, LinearMap.det_ring] using hdle t ht
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact inter_subset_left

/-- The `n`-th power of the pulled back gradient integrates to at most `K ^ n` times the integral
of the `n`-th power of the gradient. -/
theorem IsEmbeddingOn.lintegral_pullbackGrad_pow_le [Nontrivial E] (hf : IsEmbeddingOn f U)
    {K : ℝ} (hK : 0 < K) (hKae : ∀ᵐ x ∂μ, x ∈ U → DistortionAt f K x) {A : Set E}
    (hA : IsOpen A) (ρ : E → ℝ) :
    ∫⁻ y, pullbackGrad f U A ρ y ^ finrank ℝ E ∂μ ≤
      ENNReal.ofReal (K ^ finrank ℝ E) *
        ∫⁻ w in A, ENNReal.ofReal (ρ w) ^ finrank ℝ E ∂μ := by
  set n := finrank ℝ E with hn'
  have hn : n ≠ 0 := (Module.finrank_pos (R := ℝ)).ne'
  set W := {y ∈ U | f y ∈ A}
  set S := W ∩ {y | DifferentiableAt ℝ f y}
  have hWm : MeasurableSet W := (hf.isOpen_setOf_mem hA).measurableSet
  have hSm : MeasurableSet S := hWm.inter (measurableSet_of_differentiableAt ℝ f)
  have heq : (fun y => pullbackGrad f U A ρ y ^ n) =
      W.indicator fun y => ENNReal.ofReal (ρ (f y) * ‖fderiv ℝ f y‖) ^ n := by
    funext y
    by_cases hy : y ∈ W
    · rw [pullbackGrad, indicator_of_mem hy, indicator_of_mem hy]
    · rw [pullbackGrad, indicator_of_notMem hy, indicator_of_notMem hy, zero_pow hn]
  have hSW : S =ᵐ[μ] W := by
    filter_upwards [hf.ae_differentiableAt μ] with y hy
    exact propext ⟨fun h => h.1, fun h => ⟨h, hy h.1⟩⟩
  rw [heq, lintegral_indicator hWm, ← setLIntegral_congr hSW]
  calc ∫⁻ y in S, ENNReal.ofReal (ρ (f y) * ‖fderiv ℝ f y‖) ^ n ∂μ
      ≤ ∫⁻ y in S, ENNReal.ofReal (K ^ n) *
          (ENNReal.ofReal |(fderiv ℝ f y).det| * ENNReal.ofReal (ρ (f y)) ^ n) ∂μ := by
        refine lintegral_mono_ae ((ae_restrict_iff' hSm).2 ?_)
        filter_upwards [hKae] with y hy hyS
        have hb := norm_pow_le_det μ (DifferentiableAt.hasFDerivAt hyS.2) hK (hy hyS.1.1)
        rw [ENNReal.ofReal_mul' (norm_nonneg _), mul_pow, ← ENNReal.ofReal_pow (norm_nonneg _)]
        calc ENNReal.ofReal (ρ (f y)) ^ n * ENNReal.ofReal (‖fderiv ℝ f y‖ ^ n)
            ≤ ENNReal.ofReal (ρ (f y)) ^ n *
                ENNReal.ofReal (K ^ n * |(fderiv ℝ f y).det|) := by gcongr
          _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ = ENNReal.ofReal (K ^ n) * ∫⁻ w in f '' S, ENNReal.ofReal (ρ w) ^ n ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hSm
            (fun y hy => (DifferentiableAt.hasFDerivAt hy.2).hasFDerivWithinAt)
            (hf.injOn.mono fun y hy => hy.1.1)]
    _ ≤ _ := by
        gcongr
        exact image_subset_iff.2 fun y hy => hy.1.2

end Quasiconformal
