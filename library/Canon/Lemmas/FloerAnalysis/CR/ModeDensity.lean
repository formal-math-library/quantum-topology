/-
Finite combinations of modes with compactly supported coefficients are dense in `L^p` of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.Modes
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Density of finite mode sums

The maps `(s, t) ↦ g t • i exp (iπns)`, placed in one coordinate, with `g` continuous with compact
support, span a dense subspace of `L^p` of the strip for finite `p ≥ 1`.

## Main result

* `FloerAnalysis.exists_modeBlocks_eLpNorm_sub_le`.
-/

open Set MeasureTheory Filter HeegaardFloer
open scoped ENNReal Topology Real

noncomputable section

namespace FloerAnalysis

/-- The combinations of `(s, t) ↦ g t * exp (iπns)` with `g` continuous with compact support. -/
def modeTensors : Submodule ℝ (ℝ × ℝ → ℂ) :=
  Submodule.span ℝ {f | ∃ (g : ℝ → ℝ) (n : ℤ), Continuous g ∧ HasCompactSupport g ∧
    f = fun x => (g x.2 : ℂ) * stripMode n x.1}

/-- The map `(s, t) ↦ g t • i exp (iπns)` in the coordinate `j`. -/
def modeBlock {d : ℕ} (j : Fin d) (n : ℤ) (g : ℝ → ℝ) (x : ℝ × ℝ) : Fin d → ℂ :=
  Pi.single j ((g x.2 : ℂ) * (Complex.I * stripMode n x.1))

/-- The combinations of mode blocks with continuous compactly supported coefficients. -/
def modeBlocks (d : ℕ) : Submodule ℝ (ℝ × ℝ → Fin d → ℂ) :=
  Submodule.span ℝ {f | ∃ (j : Fin d) (n : ℤ) (g : ℝ → ℝ),
    Continuous g ∧ HasCompactSupport g ∧ f = modeBlock j n g}

/-- A mode tensor times a mode is a mode tensor. -/
lemma mul_stripMode_mem_modeTensors {f : ℝ × ℝ → ℂ} (hf : f ∈ modeTensors) (n : ℤ) :
    (fun x => f x * stripMode n x.1) ∈ modeTensors := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, m, hg, hg', rfl⟩ := hf
    refine Submodule.subset_span ⟨g, m + n, hg, hg', ?_⟩
    simp only [mul_assoc, stripMode_mul]
  | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
  | add f f' _ _ h h' => simp only [Pi.add_apply, add_mul]; exact add_mem h h'
  | smul a f _ h =>
    simp only [Pi.smul_apply, smul_mul_assoc]
    exact Submodule.smul_mem _ a h

/-- A mode tensor times a continuous function of the second coordinate is a mode tensor. -/
lemma mul_snd_mem_modeTensors {f : ℝ × ℝ → ℂ} (hf : f ∈ modeTensors) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : (fun x => (φ x.2 : ℂ) * f x) ∈ modeTensors := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, m, hg, hg', rfl⟩ := hf
    refine Submodule.subset_span ⟨φ * g, m, hφ.mul hg, hg'.mul_left, ?_⟩
    simp only [Pi.mul_apply, Complex.ofReal_mul, mul_assoc]
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add f f' _ _ h h' => simp only [Pi.add_apply, mul_add]; exact add_mem h h'
  | smul a f _ h =>
    simp only [Pi.smul_apply, mul_smul_comm]
    exact Submodule.smul_mem _ a h

/-- A mode tensor times `cos (πs)` is a mode tensor. -/
lemma mul_cos_mem_modeTensors {f : ℝ × ℝ → ℂ} (hf : f ∈ modeTensors) :
    (fun x => (Real.cos (π * x.1) : ℂ) * f x) ∈ modeTensors := by
  have h := Submodule.smul_mem modeTensors (1 / 2 : ℝ)
    (add_mem (mul_stripMode_mem_modeTensors hf 1) (mul_stripMode_mem_modeTensors hf (-1)))
  convert h using 1
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, re_stripMode, im_stripMode] <;>
    simp <;> ring

/-- A mode tensor times `i sin (πs)` is a mode tensor. -/
lemma mul_sin_mem_modeTensors {f : ℝ × ℝ → ℂ} (hf : f ∈ modeTensors) :
    (fun x => (Real.sin (π * x.1) : ℂ) * Complex.I * f x) ∈ modeTensors := by
  have h := Submodule.smul_mem modeTensors (1 / 2 : ℝ)
    (sub_mem (mul_stripMode_mem_modeTensors hf 1) (mul_stripMode_mem_modeTensors hf (-1)))
  convert h using 1
  ext x
  simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    re_stripMode, im_stripMode] <;> simp <;> ring

/-- Continuous real functions of compact support are, uniformly on the strip, limits of real mode
tensors. -/
lemma exists_modeTensors_near {u : ℝ × ℝ → ℝ} (hu : Continuous u) (hu' : HasCompactSupport u) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ ε > 0, ∃ a : ℝ × ℝ → ℝ,
      (fun x => (a x : ℂ)) ∈ modeTensors ∧ ∀ x ∈ strip,
        |u x - a x| ≤ ε ∧ (x ∉ K → u x = a x) := by
  obtain ⟨R, hR⟩ := hu'.isCompact.isBounded.subset_closedBall 0
  set S : ℝ := max R 0 + 1
  set χ : ℝ → ℝ := fun t => max 0 (min 1 (S - |t|))
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-S) S
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine ⟨K, hK, fun ε hε => ?_⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let c₁ : C(K, ℝ) := ⟨fun x => Real.cos (π * x.1.1), by fun_prop⟩
  let c₂ : C(K, ℝ) := ⟨fun x => x.1.2, by fun_prop⟩
  have hsep : (Algebra.adjoin ℝ ({c₁, c₂} : Set C(K, ℝ))).SeparatesPoints := by
    intro x y hxy
    have hne : x.1.1 ≠ y.1.1 ∨ x.1.2 ≠ y.1.2 := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (Prod.ext h.1 h.2))
    rcases hne with h | h
    · refine ⟨c₁, ⟨c₁, Algebra.subset_adjoin (Or.inl rfl), rfl⟩, fun e => h ?_⟩
      have hx := x.2.1
      have hy := y.2.1
      exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
        ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩
        ⟨mul_nonneg Real.pi_pos.le hy.1, mul_le_of_le_one_right Real.pi_pos.le hy.2⟩ e)
    · exact ⟨c₂, ⟨c₂, Algebra.subset_adjoin (Or.inr rfl), rfl⟩, h⟩
  obtain ⟨⟨b, hb⟩, hbu⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ hsep
    (fun x : K => u x.1) (hu.comp continuous_subtype_val) ε hε
  have key : ∃ B : ℝ × ℝ → ℝ, (∀ f ∈ modeTensors, (fun x => (B x : ℂ) * f x) ∈ modeTensors) ∧
      ∀ x : K, b x = B x.1 := by
    clear hbu
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      rcases hb with rfl | rfl
      · exact ⟨fun x => Real.cos (π * x.1), fun f hf => mul_cos_mem_modeTensors hf, fun _ => rfl⟩
      · exact ⟨fun x => x.2, fun f hf => mul_snd_mem_modeTensors hf (φ := fun t => t) continuous_id,
          fun _ => rfl⟩
    | algebraMap r =>
      refine ⟨fun _ => r, fun f hf => ?_, fun _ => by simp [algebraMap_apply]⟩
      simp only [← Complex.real_smul]
      exact Submodule.smul_mem _ r hf
    | add b b' _ _ h h' =>
      obtain ⟨B, hB, hB₀⟩ := h
      obtain ⟨B', hB', hB₀'⟩ := h'
      refine ⟨B + B', fun f hf => ?_, fun x => by simp [hB₀, hB₀']⟩
      simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
      exact add_mem (hB f hf) (hB' f hf)
    | mul b b' _ _ h h' =>
      obtain ⟨B, hB, hB₀⟩ := h
      obtain ⟨B', hB', hB₀'⟩ := h'
      refine ⟨B * B', fun f hf => ?_, fun x => by simp [hB₀, hB₀']⟩
      simp only [Pi.mul_apply, Complex.ofReal_mul, mul_assoc]
      exact hB _ (hB' f hf)
  obtain ⟨B, hB, hB₀⟩ := key
  have hχc : Continuous χ := by fun_prop
  have hχ : HasCompactSupport χ := HasCompactSupport.intro (isCompact_Icc (a := -S) (b := S))
    fun t ht => by
      have h : S < |t| := not_le.1 fun h => ht (abs_le.1 h)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨fun x => B x * χ x.2, ?_, fun x hx => ?_⟩
  · simpa using hB _ (Submodule.subset_span ⟨χ, 0, hχc, hχ, rfl⟩)
  have hu0 : R < |x.2| → u x = 0 := fun h => image_eq_zero_of_notMem_tsupport fun h' => by
    have h2 := mem_closedBall_zero_iff.1 (hR h')
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    linarith [le_max_right |x.1| |x.2|]
  have hχ1 : |x.2| ≤ R → χ x.2 = 1 := fun h => by
    have h' : (1 : ℝ) ≤ S - |x.2| := by linarith [le_max_left R 0]
    simp [χ, min_eq_left h']
  by_cases hxK : x ∈ K
  · refine ⟨?_, fun h => absurd hxK h⟩
    have h := hbu ⟨x, hxK⟩
    rw [Real.norm_eq_abs] at h
    simp only [hB₀] at h
    have h0 : 0 ≤ χ x.2 := le_max_left _ _
    have h1 : χ x.2 ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have e : u x = u x * χ x.2 := by
      rcases le_or_gt |x.2| R with h' | h'
      · rw [hχ1 h', mul_one]
      · simp [hu0 h']
    rw [e, ← sub_mul, abs_mul, abs_of_nonneg h0, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans h.le
  · have hS : S < |x.2| := not_le.1 fun h => hxK ⟨hx.1, abs_le.1 h⟩
    have h0 : χ x.2 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [hu0 (by linarith [le_max_left R 0]), h0, hε.le]

variable {p : ℝ≥0∞} {d : ℕ}

/-- A bound for the seminorm of a map small on a compact set and zero off it. -/
lemma eLpNorm_restrict_le_of_norm_le {E : Type*} [NormedAddCommGroup E] {h : ℝ × ℝ → E}
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) {δ : ℝ} (hδ : ∀ x ∈ strip, ‖h x‖ ≤ δ)
    (hh : ∀ x ∈ strip, x ∉ K → h x = 0) :
    eLpNorm h p (volume.restrict strip) ≤
      (volume.restrict strip) K ^ p.toReal⁻¹ * ENNReal.ofReal δ := by
  have hm : ∀ᵐ x ∂(volume.restrict strip), x ∈ strip :=
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
  have he : h =ᵐ[volume.restrict strip] K.indicator h := hm.mono fun x hx => by
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hh x hx hxK]
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hK]
  refine (eLpNorm_le_of_ae_bound (ae_restrict_of_ae (hm.mono fun x hx => hδ x hx))).trans ?_
  rw [Measure.restrict_apply_univ]

/-- The maps with an `L^p` approximation by the given subspace on the strip. -/
def IsApproximable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (S : Submodule ℝ (ℝ × ℝ → E)) (f : ℝ × ℝ → E) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ h ∈ S, AEStronglyMeasurable h (volume.restrict strip) ∧
    eLpNorm (f - h) p (volume.restrict strip) ≤ ε

/-- Mode tensors are continuous. -/
lemma continuous_of_mem_modeTensors {f : ℝ × ℝ → ℂ} (hf : f ∈ modeTensors) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, n, hg, -, rfl⟩ := hf
    fun_prop
  | zero => exact continuous_const
  | add f f' _ _ h h' => exact h.add h'
  | smul a f _ h => exact h.const_smul a

/-- Approximable maps form a set stable under addition. -/
lemma IsApproximable.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hp : 1 ≤ p)
    {S : Submodule ℝ (ℝ × ℝ → E)} {f g : ℝ × ℝ → E} (hf : IsApproximable p S f)
    (hg : IsApproximable p S g) (hfm : AEStronglyMeasurable f (volume.restrict strip))
    (hgm : AEStronglyMeasurable g (volume.restrict strip)) : IsApproximable p S (f + g) := by
  intro ε hε
  obtain ⟨a, ha, ham, hfa⟩ := hf (ε / 2) (by simpa using hε)
  obtain ⟨b, hb, hbm, hgb⟩ := hg (ε / 2) (by simpa using hε)
  refine ⟨a + b, add_mem ha hb, ham.add hbm, ?_⟩
  rw [add_sub_add_comm]
  exact (eLpNorm_add_le (hfm.sub ham) (hgm.sub hbm) hp).trans
    ((add_le_add hfa hgb).trans_eq (ENNReal.add_halves ε))

/-- A continuous compactly supported real function is approximable by mode tensors. -/
lemma isApproximable_ofReal {u : ℝ × ℝ → ℝ} (hu : Continuous u) (hu' : HasCompactSupport u) :
    IsApproximable p modeTensors fun x => (u x : ℂ) := by
  intro ε hε
  obtain ⟨K, hK, hA⟩ := exists_modeTensors_near hu hu'
  set M : ℝ≥0∞ := (volume.restrict strip) K ^ p.toReal⁻¹
  have hM : M ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ((hK.measure_lt_top).ne)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ M * ENNReal.ofReal δ ≤ ε := by
    have ht : Tendsto (fun δ : ℝ => M * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 0)))
        (Or.inr hM)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨δ, h1, h2⟩ :=
      ((ht.eventually (eventually_le_nhds (pos_iff_ne_zero.2 hε))).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  obtain ⟨a, ha, hua⟩ := hA δ hδ
  refine ⟨_, ha, (continuous_of_mem_modeTensors ha).aestronglyMeasurable, le_trans ?_ hδε⟩
  refine eLpNorm_restrict_le_of_norm_le hK.measurableSet (fun x hx => ?_) (fun x hx hxK => ?_)
  · rw [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hua x hx).1
  · rw [Pi.sub_apply, ← Complex.ofReal_sub, sub_eq_zero.2 ((hua x hx).2 hxK), Complex.ofReal_zero]

/-- The edges of the strip are null. -/
lemma ae_mem_interior_strip :
    ∀ᵐ x ∂(volume.restrict strip), x ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have h : (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =ᵐ[volume] strip := by
    rw [strip, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc EventuallyEq.rfl
  rw [← Measure.restrict_congr_set h]
  exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)

/-- A continuous compactly supported imaginary function is approximable by mode tensors. -/
lemma isApproximable_I_mul (hp : 1 ≤ p) (hp' : p ≠ ⊤) {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hv' : HasCompactSupport v) :
    IsApproximable p modeTensors fun x => Complex.I * (v x : ℂ) := by
  intro ε hε
  set μ := volume.restrict strip
  have hε2 : ε / 2 ≠ 0 := by simpa using hε
  obtain ⟨M, hM⟩ := hv.bounded_above_of_compact_support hv'
  obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := μ) hp' M hε2
  set K : Set (ℝ × ℝ) := tsupport v
  set A : ℕ → Set (ℝ × ℝ) := fun k => K ∩ {x | Real.sin (π * x.1) < 1 / (k + 1 : ℝ)}
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    hv'.isCompact.measurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
  have hlim : Tendsto (fun k => μ (A k)) atTop (𝓝 0) := by
    have hanti : Antitone A := fun i k hik x hx =>
      ⟨hx.1, lt_of_lt_of_le (Set.mem_ofPred.1 hx.2) (Nat.one_div_le_one_div hik)⟩
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hAm k).nullMeasurableSet) hanti
      ⟨0, ((measure_mono inter_subset_left).trans_lt hv'.isCompact.measure_lt_top).ne⟩
    have h0 : μ (⋂ k, A k) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_mem_interior_strip] with x hx hxA
      have hpos : 0 < Real.sin (π * x.1) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1.1)
          (mul_lt_of_lt_one_right Real.pi_pos hx.1.2)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact lt_asymm hk (mem_iInter.1 hxA k).2
    rwa [h0] at h
  obtain ⟨k, hk⟩ := (hlim.eventually (eventually_le_nhds (ENNReal.coe_pos.2 hη))).exists
  set c : ℝ := 1 / (k + 1 : ℝ)
  have hc : 0 < c := by positivity
  set w : ℝ × ℝ → ℝ := fun x => v x / max (Real.sin (π * x.1)) c
  have hwc : Continuous w :=
    hv.div (by fun_prop) fun x => (lt_of_lt_of_le hc (le_max_right _ _)).ne'
  have hw : HasCompactSupport w := hv'.mono fun x hx h => hx (by simp [w, h])
  obtain ⟨b, hb, hbm, hwb⟩ := isApproximable_ofReal (p := p) hwc hw (ε / 2) hε2
  refine ⟨_, mul_sin_mem_modeTensors hb,
    (continuous_of_mem_modeTensors (mul_sin_mem_modeTensors hb)).aestronglyMeasurable, ?_⟩
  set f₁ : ℝ × ℝ → ℂ := fun x =>
    Complex.I * (v x : ℂ) - (Real.sin (π * x.1) : ℂ) * Complex.I * (w x : ℂ)
  set f₂ : ℝ × ℝ → ℂ := fun x => (Real.sin (π * x.1) : ℂ) * Complex.I * ((w x : ℂ) - b x)
  have hsum : ((fun x => Complex.I * (v x : ℂ)) -
      fun x => (Real.sin (π * x.1) : ℂ) * Complex.I * b x) = f₁ + f₂ := by
    funext x; simp only [Pi.sub_apply, Pi.add_apply, f₁, f₂]; ring
  rw [hsum]
  have hm₁ : AEStronglyMeasurable f₁ μ := (by fun_prop : Continuous f₁).aestronglyMeasurable
  have hbc := continuous_of_mem_modeTensors hb
  have hm₂ : AEStronglyMeasurable f₂ μ := (by fun_prop : Continuous f₂).aestronglyMeasurable
  refine (eLpNorm_add_le hm₁ hm₂ hp).trans ((add_le_add ?_ ?_).trans_eq (ENNReal.add_halves ε))
  · refine le_trans (eLpNorm_mono_ae (g := (A k).indicator fun _ => M) ?_) (hsmall _ hk)
    filter_upwards [ae_mem_interior_strip] with x hx
    have hpos : 0 < Real.sin (π * x.1) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.1.2)
    have e : f₁ x = Complex.I * ((v x * (1 - Real.sin (π * x.1) /
        max (Real.sin (π * x.1)) c) : ℝ) : ℂ) := by
      simp only [f₁, w]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    by_cases hxA : x ∈ A k
    · rw [indicator_of_mem hxA, Real.norm_eq_abs]
      refine le_trans ?_ (((Real.norm_eq_abs (v x)).symm.le.trans (hM x)).trans (le_abs_self M))
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(div_le_one (lt_of_lt_of_le hc (le_max_right (Real.sin (π * x.1)) c))).2
          (le_max_left (Real.sin (π * x.1)) c)]
      · linarith [div_nonneg hpos.le (hc.le.trans (le_max_right (Real.sin (π * x.1)) c))]
    · rw [indicator_of_notMem hxA, norm_zero]
      rcases eq_or_ne (v x) 0 with hv0 | hv0
      · simp [hv0]
      · have : c ≤ Real.sin (π * x.1) := not_lt.1 fun h => hxA ⟨subset_tsupport _ hv0, h⟩
        simp [max_eq_left this, hpos.ne']
  · refine le_trans (eLpNorm_mono fun x => ?_) hwb
    rw [Pi.sub_apply, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

/-- Mode tensors, multiplied by `i` and placed in a coordinate, are mode blocks. -/
lemma single_mem_modeBlocks {f : ℝ × ℝ → ℂ} (hf : f ∈ modeTensors) (j : Fin d) :
    (fun x => Pi.single j (Complex.I * f x)) ∈ modeBlocks d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, n, hg, hg', rfl⟩ := hf
    exact Submodule.subset_span
      ⟨j, n, g, hg, hg', funext fun x => by simp [modeBlock, mul_left_comm]⟩
  | zero => simp only [Pi.zero_apply, mul_zero, Pi.single_zero]; exact zero_mem _
  | add f f' _ _ h h' => simp only [Pi.add_apply, mul_add, Pi.single_add]; exact add_mem h h'
  | smul a f _ h =>
    simp only [Pi.smul_apply, mul_smul_comm, Pi.single_smul']
    exact Submodule.smul_mem _ a h

/-- A continuous compactly supported map in one coordinate is approximable by mode blocks. -/
lemma isApproximable_single (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : ℝ × ℝ → ℂ} (hgc : Continuous g)
    (hg' : HasCompactSupport g) (j : Fin d) :
    IsApproximable p (modeBlocks d) fun x => Pi.single j (g x) := by
  set q : ℝ × ℝ → ℂ := fun x => -Complex.I * g x
  have hqc : Continuous q := continuous_const.mul hgc
  have hq' : HasCompactSupport q := hg'.mul_left
  have hre : Continuous fun x => (q x).re := Complex.continuous_re.comp hqc
  have him : Continuous fun x => (q x).im := Complex.continuous_im.comp hqc
  have hq : IsApproximable p modeTensors
      ((fun x => ((q x).re : ℂ)) + fun x => Complex.I * ((q x).im : ℂ)) :=
    (isApproximable_ofReal hre (hq'.comp_left Complex.zero_re)).add hp
      (isApproximable_I_mul hp hp' him (hq'.comp_left Complex.zero_im))
      (Complex.continuous_ofReal.comp hre).aestronglyMeasurable
      (continuous_const.mul (Complex.continuous_ofReal.comp him)).aestronglyMeasurable
  intro ε hε
  obtain ⟨h, hh, -, hqh⟩ := hq ε hε
  refine ⟨_, single_mem_modeBlocks hh j, ((continuous_single j).comp
    (continuous_const.mul (continuous_of_mem_modeTensors hh))).aestronglyMeasurable,
    le_trans (eLpNorm_mono fun x => ?_) hqh⟩
  rw [Pi.sub_apply, ← Pi.single_sub, Pi.norm_single, Pi.sub_apply, Pi.add_apply,
    mul_comm Complex.I ((q x).im : ℂ), Complex.re_add_im]
  have e : g x - Complex.I * h x = Complex.I * (q x - h x) := by
    simp only [q]; linear_combination (g x) * Complex.I_mul_I
  rw [e, norm_mul, Complex.norm_I, one_mul]

/-- Finite mode sums are dense in `L^p` of the strip. -/
theorem exists_modeBlocks_eLpNorm_sub_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : MemLp f p (volume.restrict strip)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ h ∈ modeBlocks d, eLpNorm (f - h) p (volume.restrict strip) ≤ ε := by
  set μ := volume.restrict (strip : Set (ℝ × ℝ))
  obtain ⟨g, hg', hfg, hgc, -⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp' (ε := ε / 2) (by simpa using hε)
  have happ : IsApproximable p (modeBlocks d) (∑ j, fun x => Pi.single j (g x j)) := by
    refine (Finset.sum_induction _ (fun F : ℝ × ℝ → Fin d → ℂ =>
      IsApproximable p (modeBlocks d) F ∧ Continuous F) (fun a b ha hb =>
        ⟨ha.1.add hp hb.1 ha.2.aestronglyMeasurable hb.2.aestronglyMeasurable, ha.2.add hb.2⟩)
      ⟨fun ε _ => ⟨0, zero_mem _, aestronglyMeasurable_zero, by simp⟩, continuous_const⟩
      fun j _ => ⟨isApproximable_single hp hp' ((continuous_apply j).comp hgc)
        (hg'.comp_left (g := fun v : Fin d → ℂ => v j) rfl) j,
        (continuous_single j).comp ((continuous_apply j).comp hgc)⟩).1
  have hsum : g = ∑ j, fun x => Pi.single j (g x j) := by
    funext x; simp [Finset.univ_sum_single]
  obtain ⟨h, hh, hhm, hgh⟩ := happ (ε / 2) (by simpa using hε)
  refine ⟨h, hh, ?_⟩
  rw [← sub_add_sub_cancel f g h]
  rw [← hsum] at hgh
  exact (eLpNorm_add_le (hf.1.sub hgc.aestronglyMeasurable)
    (hgc.aestronglyMeasurable.sub hhm) hp).trans
      ((add_le_add hfg hgh).trans_eq (ENNReal.add_halves ε))

end FloerAnalysis
