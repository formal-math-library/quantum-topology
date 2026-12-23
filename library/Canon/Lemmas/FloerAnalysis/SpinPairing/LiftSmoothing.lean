/-
Smooth lifts of a smooth field near a continuous lift of a nearby field.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Smoothing lifts

A continuous lift over a compact set of a field without zeros gives, for a smooth field of nearby
directions, a smooth lift over a neighbourhood whose factor to the snapped lift has positive
real part, so that no factor between two such lifts changes its turns
(`FloerAnalysis.SpinPairing.exists_smooth_lift`).
-/

open scoped Manifold ContDiff Topology
open Set Function PoleDegree EulerVect ComplexConjugate FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- The nearest eigenvector is linear in the pair. -/
theorem snap_sub (v : ℝ × ℂ) (s t : ℂ × ℂ) : snap v (s - t) = snap v s - snap v t := by
  refine Prod.ext ?_ ?_ <;> simp only [snap, project, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- A complex factor passes through. -/
theorem snap_mul (v : ℝ × ℂ) (μ : ℂ) (s : ℂ × ℂ) :
    snap v (μ * s.1, μ * s.2) = (μ * (snap v s).1, μ * (snap v s).2) := by
  refine Prod.ext ?_ ?_ <;> simp only [snap, project] <;> ring

/-- Snapping is bounded by twice the norm. -/
theorem norm_snap_le {v : ℝ × ℂ} (hv : v ≠ 0) (d : ℂ × ℂ) : ‖snap v d‖ ≤ 2 * ‖d‖ := by
  have hl := len_pos hv
  have hsq := len_sq v
  have ha : |v.1| ≤ len v := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖v.2‖]) hl.le
  have hc : ‖v.2‖ ≤ len v :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hl.le two_ne_zero).1 (by nlinarith [sq_nonneg v.1])
  have h1 := norm_fst_le d
  have h2 := norm_snd_le d
  have hi : ‖((2 * len v : ℝ) : ℂ)⁻¹‖ = (2 * len v)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : ∀ r : ℝ, |r| ≤ len v → ‖((len v + r : ℝ) : ℂ)‖ ≤ 2 * len v := fun r hr => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hl]; linarith)
  have key : ∀ (p : ℂ) (q x y : ℂ), ‖p‖ ≤ 2 * len v → ‖q‖ ≤ len v → ‖x‖ ≤ ‖d‖ → ‖y‖ ≤ ‖d‖ →
      ‖((2 * len v : ℝ) : ℂ)⁻¹ * (p * x + q * y)‖ ≤ 2 * ‖d‖ := fun p q x y hp hq hx hy => by
    rw [norm_mul, hi, inv_mul_le_iff₀ (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul hp hx (norm_nonneg _) (by positivity),
      mul_le_mul hq hy (norm_nonneg _) hl.le, norm_nonneg d, mul_nonneg hl.le (norm_nonneg d)]
  refine max_le ?_ ?_
  · exact key _ _ _ _ (hp _ ha) (by rwa [Complex.norm_conj]) h1 h2
  · simp only [snap, project]
    rw [add_comm (v.2 * d.1), sub_eq_add_neg]
    exact key _ _ _ _ (hp _ (by rwa [abs_neg])) hc h2 h1

/-- A pair within a quarter of the length of a pair that is not zero has a factor to it of
positive real part. -/
theorem re_spinorFactor_pos {s t : ℂ × ℂ} (hs : s ≠ 0) (h : ‖t - s‖ ≤ ‖s‖ / 4) :
    0 < (spinorFactor s t).re := by
  have hN : ‖s‖ ^ 2 ≤ Complex.normSq s.1 + Complex.normSq s.2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    rcases max_choice ‖s.1‖ ‖s.2‖ with e | e <;> rw [Prod.norm_def, e] <;>
      nlinarith [sq_nonneg ‖s.1‖, sq_nonneg ‖s.2‖]
  have hN0 : 0 < ‖s‖ ^ 2 := by positivity
  have h1 := (norm_fst_le (t - s)).trans h
  have h2 := (norm_snd_le (t - s)).trans h
  have e : spinorFactor s t = 1 + (conj s.1 * (t - s).1 + conj s.2 * (t - s).2) /
      ((Complex.normSq s.1 + Complex.normSq s.2 : ℝ) : ℂ) := by
    have hd := sum_conj_ne_zero hs
    simp only [Complex.mul_conj] at hd
    push_cast
    rw [spinorFactor, Complex.mul_conj, Complex.mul_conj, one_add_div hd]
    simp only [← Complex.mul_conj, Prod.fst_sub, Prod.snd_sub]
    ring
  set d : ℂ := (conj s.1 * (t - s).1 + conj s.2 * (t - s).2) /
    ((Complex.normSq s.1 + Complex.normSq s.2 : ℝ) : ℂ)
  have hd : ‖d‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hN0.le.trans hN),
      div_lt_one (hN0.trans_le hN)]
    refine lt_of_le_of_lt (b := ‖s‖ * (‖s‖ / 4) + ‖s‖ * (‖s‖ / 4)) ((norm_add_le _ _).trans ?_)
      (lt_of_lt_of_le (b := ‖s‖ ^ 2) ?_ hN)
    · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      exact add_le_add (mul_le_mul (norm_fst_le s) h1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le s) h2 (norm_nonneg _) (norm_nonneg _))
    · nlinarith
  have := (abs_le.1 (Complex.abs_re_le_norm d)).1
  rw [e, Complex.add_re, Complex.one_re]
  linarith

/-- The snapped pair is smooth in the vector and the pair where the vector is not zero. -/
theorem contDiffAt_snap {v : ℝ × ℂ} (hv : v ≠ 0) (s : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => snap p.1 p.2) (v, s) := by
  set p₀ : (ℝ × ℂ) × (ℂ × ℂ) := (v, s)
  have hl : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => len p.1) p₀ := by
    refine ((contDiff_fst.fst.pow 2).add (contDiff_fst.snd.norm_sq ℝ)).contDiffAt.sqrt ?_
    intro e
    have := len_pos hv
    rw [len, Real.sqrt_pos] at this
    exact this.ne' e
  have ha : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => p.1.1) p₀ := contDiff_fst.fst.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => p.1.2) p₀ := contDiff_fst.snd.contDiffAt
  have hcc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => conj p.1.2) p₀ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p₀ hc
  have h1 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => p.2.1) p₀ := contDiff_snd.fst.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => p.2.2) p₀ := contDiff_snd.snd.contDiffAt
  have hr : ∀ {r : (ℝ × ℂ) × (ℂ × ℂ) → ℝ}, ContDiffAt ℝ ∞ r p₀ →
      ContDiffAt ℝ ∞ (fun p => (r p : ℂ)) p₀ :=
    fun h => Complex.ofRealCLM.contDiff.contDiffAt.comp p₀ h
  have hi : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × (ℂ × ℂ) => ((2 * len p.1 : ℝ) : ℂ)⁻¹) p₀ :=
    (hr (contDiffAt_const.mul hl)).inv (Complex.ofReal_ne_zero.2 (by
      have := len_pos hv
      positivity))
  exact (hi.mul (((hr (hl.add ha)).mul h1).add (hcc.mul h2))).prodMk
    (hi.mul ((hc.mul h1).add ((hr (hl.sub ha)).mul h2)))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth lift near a continuous one.**  Over a neighbourhood of a compact set a smooth
field without zeros has a smooth lift whose factor from the snapped lift of a nearby field has
positive real part on the set. -/
theorem exists_smooth_lift {K : Set M} (hK : IsCompact K) {n n₀ : M → ℝ × ℂ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ n) (h0 : ∀ x, n x ≠ 0) (hn₀ : ∀ x ∈ K, n₀ x ≠ 0)
    (hd : ∀ x ∈ K, dist (unit (n₀ x)) (unit (n x)) < 1 / 2) {s : M → ℂ × ℂ}
    (hs : ContinuousOn s K) (hsp : ∀ x ∈ K, IsSpinor (n₀ x) (s x) ∧ s x ≠ 0) :
    ∃ (U : Set M) (t : M → ℂ × ℂ), IsOpen U ∧ K ⊆ U ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ t ∧
      (∀ x ∈ U, IsSpinor (n x) (t x) ∧ t x ≠ 0) ∧
      ∀ x ∈ K, snap (n x) (s x) ≠ 0 ∧ 0 < (spinorFactor (snap (n x) (s x)) (t x)).re := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  set s₀ : M → ℂ × ℂ := fun x => snap (n x) (s x)
  have hs₀ : ContinuousOn s₀ K := continuousOn_snap hn.continuous.continuousOn hs fun x _ => h0 x
  have hs₀0 : ∀ x ∈ K, s₀ x ≠ 0 := fun x hx =>
    snap_ne_zero (hn₀ x hx) (h0 x) (hsp x hx).1 (hsp x hx).2 (hd x hx)
  obtain ⟨m, hm, hms⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ ‖s₀ x‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hs₀.norm
      exact ⟨_, norm_pos_iff.2 (hs₀0 x₀ hx₀), fun x hx => hmin hx⟩
  obtain ⟨T, hT⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict s₀, hs₀.domRestrict⟩ : C(K, ℂ × ℂ))
  have hTK : ∀ x ∈ K, T x = s₀ x := fun x hx => DFunLike.congr_fun hT ⟨x, hx⟩
  obtain ⟨G, hG, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ T.continuous
    (continuous_const (y := m / 8)) fun _ => by positivity
  set t : M → ℂ × ℂ := fun x => snap (n x) (G x)
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ t := fun x =>
    (contDiffAt_snap (h0 x) (G x)).comp_contMDiffAt (f := fun x => (n x, G x))
      ((hn x).prodMk_space (G.contMDiff x))
  refine ⟨{x | t x ≠ 0}, t, isOpen_ne_fun ht.continuous continuous_const, fun x hx => ?_, ht,
    fun x hx => ⟨isSpinor_snap _ _, hx⟩, fun x hx => ⟨hs₀0 x hx, ?_⟩⟩
  all_goals
    have hclose : ‖t x - s₀ x‖ ≤ ‖s₀ x‖ / 4 := by
      have e : snap (n x) (s₀ x) = s₀ x := snap_eq_self (h0 x) (isSpinor_snap _ _)
      rw [show t x - s₀ x = snap (n x) (G x - T x) by rw [snap_sub, hTK x hx, e]]
      refine (norm_snap_le (h0 x) _).trans ?_
      have := hG x
      rw [dist_eq_norm] at this
      linarith [hms x hx]
  · intro e
    rw [e, zero_sub, norm_neg] at hclose
    linarith [norm_pos_iff.2 (hs₀0 x hx)]
  · exact re_spinorFactor_pos (hs₀0 x hx) hclose

end FloerAnalysis.SpinPairing
