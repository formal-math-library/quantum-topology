/-
A Whitney disk from a crossing of two great circles to itself that covers one hemisphere.
-/
import Canon.Lemmas.HeegaardFloer.SphereComplex

/-!
# A class from a crossing to itself on the Riemann sphere

Between the real line with `∞` and the unit circle the Whitney disk `z ↦ -z²` on the left half of
the disk and `z ↦ |z|²` on the right half runs from `1` to `1`: it sweeps the unit disk once, its
boundary being constant on the right arc and once around the unit circle on the left one.  So it
has Maslov index two, multiplicity one inside the unit circle and zero outside.

## Main results

* `FloerAnalysis.SphereLoop.hasMultiplicity_innerLoop`: its multiplicities.
* `FloerAnalysis.SphereLoop.exists_innerLoop_class`: its class, with the index and the
  multiplicities at the four reference points.
* `FloerAnalysis.SphereLoop.even_of_hasClassMaslovIndex_loop`: every class from a crossing to
  itself has even Maslov index.
-/

open Set Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerAnalysis

namespace SphereLoop

open HeegaardFloer HeegaardFloer.SphereMaslov HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold

/-- The map `z ↦ -z²` for non-positive and `z ↦ |z|²` for non-negative real part. -/
def innerLoopMap (z : ℂ) : ℂ := if z.re ≤ 0 then -z ^ 2 else ((‖z‖ ^ 2 : ℝ) : ℂ)

/-- On the imaginary axis the two halves agree. -/
theorem continuous_innerLoopMap : Continuous innerLoopMap := by
  refine continuous_if_le Complex.continuous_re continuous_const (by fun_prop) (by fun_prop)
    fun z hz => ?_
  rw [Complex.sq_norm, Complex.ext_iff]
  constructor <;> simp [Complex.normSq_apply, hz, pow_two]

/-- The disk from `1` to itself that sweeps the inside of the unit circle. -/
def innerLoop : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ) :=
  ⟨fun z => pt (innerLoopMap z), continuous_pi fun _ =>
    OnePoint.continuous_coe.comp (continuous_innerLoopMap.comp continuous_subtype_val)⟩

/-- It is a Whitney disk from `1` to `1`. -/
theorem isWhitneyDisk_innerLoop :
    IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1) (pt 1)
      innerLoop := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => FirstPower.mem_torus_model_iff.2 ?_,
    fun z h1 h2 => FirstPower.mem_torus_model_iff.2 ?_⟩
  · simp [innerLoop, innerLoopMap, hz]
  · simp [innerLoop, innerLoopMap, hz]
  · refine coe_mem_realCircle.2 ?_
    rcases h2.eq_or_lt with h | h
    · simp [innerLoopMap, ← h, pow_two]
    · simp [innerLoopMap, not_le.2 h, pow_two]
  · refine coe_mem_unitCircle.2 ?_
    simp [innerLoopMap, h2, h1]

/-- At the entry of the disk the map is `innerLoopMap`. -/
theorem diskExtension_innerLoop {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension innerLoop z 0 = ((innerLoopMap z : ℂ) : OnePoint ℂ) := by
  simp [diskExtension, hz, innerLoop]

/-- Outside the unit circle its multiplicity is zero, at `± i/2` it is one. -/
theorem hasMultiplicity_innerLoop :
    (∀ p : ℂ, 1 < ‖p‖ → HasMultiplicity qS (p : OnePoint ℂ) innerLoop 0) ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        HasMultiplicity qS (((s : ℂ) * (I / 2) : ℂ) : OnePoint ℂ) innerLoop 1 := by
  have hmeet : ∀ (p : ℂ), ∀ z ∈ closedBall (0 : ℂ) 1,
      (∃ P, qS P = diskExtension innerLoop z ∧ ∃ k, P k = (p : OnePoint ℂ)) ↔
        innerLoopMap z = p := by
    intro p z hz
    rw [← OnePoint.coe_eq_coe, ← diskExtension_innerLoop hz]
    exact ⟨fun ⟨P, hP, k, hk⟩ => by rw [← hP, Subsingleton.elim (0 : Fin 1) k]; exact hk,
      fun h => ⟨_, rfl, 0, h⟩⟩
  refine ⟨fun p hp => ⟨∅, fun _ => 1, fun z hz => ?_, by simp, by simp⟩, fun s hs => ?_⟩
  · rw [hmeet p z hz]
    refine iff_of_false (fun h => hp.not_ge ?_) (by simp)
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have h2 := pow_le_one₀ (n := 2) (norm_nonneg z) hz1
    rw [← h, innerLoopMap]
    split_ifs <;> simpa using h2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set z₀ : ℂ := -(1 / 2) + (s : ℂ) * (I / 2) with hz₀
  have hre : z₀.re = -(1 / 2) := by simp [hz₀]
  have him : z₀.im = s / 2 := by simp [hz₀, div_eq_mul_inv]
  have hsq : -z₀ ^ 2 = (s : ℂ) * (I / 2) := by
    rw [Complex.ext_iff]
    constructor
    · rw [neg_re, pow_two, mul_re, hre, him]
      simp only [mul_re, ofReal_re, ofReal_im, Complex.div_ofNat_re, I_re, zero_mul, sub_zero,
        zero_div, mul_zero]
      linarith
    · rw [neg_im, pow_two, mul_im, hre, him]
      simp
      ring
  have hlt : ‖z₀‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith
  have hval : innerLoopMap z₀ = (s : ℂ) * (I / 2) := by
    rw [innerLoopMap, if_pos (by rw [hre]; norm_num), hsq]
  have hne : z₀ ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [hmeet _ z hz, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ hval⟩
    rw [innerLoopMap] at h
    split_ifs at h with hzr
    · rw [← hsq, neg_inj, sq_eq_sq_iff_eq_or_eq_neg] at h
      refine h.resolve_right fun e => ?_
      rw [e, neg_re, hre] at hzr
      norm_num at hzr
    · have := congrArg Complex.im h
      rcases hs with rfl | rfl <;> simp [-Complex.ofReal_pow] at this
  · rw [Finset.mem_singleton.1 hz]
    have hb : closedBall (0 : ℂ) 1 ∈ 𝓝 z₀ :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall
    refine ⟨hlt, fun P hP => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩,
      fun z => diskExtension innerLoop z 0,
      (ContinuousLinearMap.toSpanSingleton ℂ (-(2 * z₀))).restrictScalars ℝ,
      ?_, ?_, Filter.Eventually.of_forall fun z => ⟨_, rfl, 0, rfl⟩, ?_, Or.inl rfl, ?_⟩
    · change P = diskExtension innerLoop z₀ at hP
      rw [hP, diskExtension_innerLoop (mem_of_mem_nhds hb), hval]
    · dsimp only
      rw [diskExtension_innerLoop (mem_of_mem_nhds hb), hval]
    · exact ((OnePoint.continuous_coe.comp continuous_innerLoopMap).continuousAt).congr
        (Filter.eventuallyEq_of_mem hb fun z hz => (diskExtension_innerLoop hz).symm)
    · have hd : HasDerivAt (fun z : ℂ => -z ^ 2) (-(2 * z₀)) z₀ := by
        simpa using (hasDerivAt_pow 2 z₀).fun_neg
      refine (hd.congr_of_eventuallyEq ?_).hasFDerivAt.restrictScalars ℝ
      filter_upwards [hb, Complex.continuous_re.continuousAt.eventually_lt continuousAt_const
        (show z₀.re < 0 by rw [hre]; norm_num)] with z hz hzr
      rw [diskExtension_innerLoop hz, chartAt_coe, chartZero_coe, innerLoopMap, if_pos hzr.le]
    · rw [Int.cast_one, one_mul, det_restrictScalars_toSpanSingleton]
      exact normSq_pos.2 (neg_ne_zero.2 (mul_ne_zero two_ne_zero hne))

/-- The loop turns once about the two reference points inside the unit circle and not about the
other two. -/
theorem turns_innerLoop (j : Fin 4) : Turns (regionPoint j) innerLoop (![1, 1, 0, 0] j) := by
  have h1 : ∀ p : ℂ, 1 < ‖p‖ → Turns p innerLoop 0 := fun p hp =>
    turns_of_hasMultiplicity (hasMultiplicity_innerLoop.1 p hp)
  fin_cases j
  · simpa [regionPoint] using turns_of_hasMultiplicity (hasMultiplicity_innerLoop.2 1 (Or.inl rfl))
  · simpa [regionPoint] using
      turns_of_hasMultiplicity (hasMultiplicity_innerLoop.2 (-1) (Or.inr rfl))
  · simpa [regionPoint] using h1 (2 * I) (by norm_num)
  · simpa [regionPoint] using h1 (-(2 * I)) (by norm_num)

/-- There is a class from `1` to `1` of Maslov index two with multiplicity one at `i/2` and zero
at `2 i`. -/
theorem exists_innerLoop_class :
    ∃ φ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1) (pt 1),
      HasClassMaslovIndex qS realCircle unitCircle φ 2 ∧
        HasClassMultiplicity qS realCircle unitCircle ((I / 2 : ℂ) : OnePoint ℂ) φ 1 ∧
        HasClassMultiplicity qS realCircle unitCircle ((2 * I : ℂ) : OnePoint ℂ) φ 0 :=
  ⟨Quot.mk _ ⟨innerLoop, isWhitneyDisk_innerLoop⟩,
    (hasClassMaslovIndex_mk_iff _ turns_innerLoop 2).2 (by simp [Fin.sum_univ_four]),
    ⟨innerLoop, isWhitneyDisk_innerLoop, rfl, by
      simpa using hasMultiplicity_innerLoop.2 1 (Or.inl rfl)⟩,
    ⟨innerLoop, isWhitneyDisk_innerLoop, rfl, hasMultiplicity_innerLoop.1 _ (by norm_num)⟩⟩

/-- A class from a crossing of the two circles to itself has even Maslov index. -/
theorem even_of_hasClassMaslovIndex_loop {x : Fin 1 → OnePoint ℂ}
    (hx : x ∈ torus.model qS realCircle ∩ torus.model qS unitCircle)
    (φ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) x x) {μ : ℤ}
    (h : HasClassMaslovIndex qS realCircle unitCircle φ μ) : 2 ∣ μ := by
  obtain ⟨u, hu, rfl, hμ⟩ := h
  choose n hn using fun i =>
    exists_turns (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i) hu
  rw [(hasMaslovIndex_iff hu hn μ).1 hμ, Fin.sum_univ_four]
  obtain ⟨a, ha, hxa⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ x = pt a := by
    rcases mem_both_iff.1 ⟨FirstPower.mem_torus_model_iff.1 hx.1,
      FirstPower.mem_torus_model_iff.1 hx.2⟩ with e | e
    · exact ⟨1, Or.inl rfl, funext fun k => by simp [Subsingleton.elim k 0, e]⟩
    · exact ⟨-1, Or.inr rfl, funext fun k => by simp [Subsingleton.elim k 0, e]⟩
  have := sub_eq_two_mul_turns hu ha ha hxa hxa hn
  rw [sub_self, zero_eq_mul] at this
  have h0 : n 0 + n 3 - n 1 - n 2 = 0 := by
    exact_mod_cast this.resolve_left two_ne_zero
  exact ⟨n 0 + n 3, by omega⟩

end SphereLoop

end FloerAnalysis
