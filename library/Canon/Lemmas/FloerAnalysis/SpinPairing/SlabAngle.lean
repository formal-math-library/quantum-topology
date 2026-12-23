/-
Smooth lifts whose factor has a standard angle in the slabs.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FloerAnalysis.SpinPairing.LiftSmoothing
import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabWindow

/-!
# Lifts with a standard angle

A continuous lift over the handlebody and one over the part reached from above give smooth lifts
of a nearby smooth field on neighbourhoods, corrected by phases in the slabs, such that there the
conjugate of the factor divided by the factor is the exponential of the staircase times minus
twice the turns of the continuous factor (`FloerAnalysis.SpinPairing.exists_adjusted_lifts`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect ComplexConjugate FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- The factor is smooth in the two pairs. -/
theorem contDiffAt_spinorFactor {s : ℂ × ℂ} (hs : s ≠ 0) (t : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) => spinorFactor p.1 p.2) (s, t) := by
  have hc : ∀ {f : (ℂ × ℂ) × (ℂ × ℂ) → ℂ}, ContDiffAt ℝ ∞ f (s, t) →
      ContDiffAt ℝ ∞ (fun p => conj (f p)) (s, t) := fun h =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp _ h
  have h1 : ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.1.1) (s, t) :=
    contDiff_fst.fst.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.1.2) (s, t) :=
    contDiff_fst.snd.contDiffAt
  exact (((hc h1).mul contDiff_snd.fst.contDiffAt).add ((hc h2).mul contDiff_snd.snd.contDiffAt)).mul
    (((h1.mul (hc h1)).add (h2.mul (hc h2))).inv (sum_conj_ne_zero hs))

/-- The conjugate turns the other way. -/
theorem winds_conj {g : ℝ → ℂ} {n : ℤ} (h : Winds g n) : Winds (fun θ => conj (g θ)) (-n) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  refine ⟨fun θ => conj (ℓ θ), Complex.continuous_conj.comp hℓ, fun θ => ?_, ?_⟩
  · rw [Complex.exp_conj, he]
  · rw [← map_sub, hn]
    simp [map_ofNat]

/-- The factor between multiples of two spinors. -/
theorem spinorFactor_mul_mul {s : ℂ × ℂ} (hs : s ≠ 0) {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    spinorFactor (c * s.1, c * s.2) (d * s.1, d * s.2) = d / c := by
  have hcs : (c * s.1, c * s.2) ≠ (0 : ℂ × ℂ) := fun e =>
    hs (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hc)
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hc))
  conv_lhs => arg 2; rw [show d = d / c * c by field_simp, mul_assoc, mul_assoc]
  exact spinorFactor_mul hcs _

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)

omit [CompactSpace M] in
/-- The slab over positive heights up to the time `T` is below and reached by the time `T`. -/
theorem slab_mem_both {i : Fin g} {T δ τ : ℝ} (hδ : |δ| ≤ B.ε i) (hτ : τ ∈ Icc 0 T) (θ : ℝ) :
    F.Θ (-τ) (B.param i (δ, θ)) ∈ F.below ∧
      F.c ≤ F.f (F.Θ T (F.Θ (-τ) (B.param i (δ, θ)))) := by
  have hl : B.param i (δ, θ) ∈ F.level := F.exit_mem_level (B.crossing i δ θ hδ)
  refine ⟨F.flow_mem_below (F.mem_below_of_level hl) (by linarith [hτ.1]), ?_⟩
  rw [← F.flow_add]
  calc F.c = F.f (F.Θ 0 (B.param i (δ, θ))) := by rw [F.flow_zero]; exact hl.symm
    _ ≤ _ := (F.strictMono_flow (F.ne_zero_of_level hl)).monotone (by linarith [hτ.2])

/-- **Lifts with a standard angle in the slabs.** -/
theorem exists_adjusted_lifts {T : ℝ} (hT : 3 ≤ T) {n n₀ : M → ℝ × ℂ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ n) (h0 : ∀ x, n x ≠ 0) (hn₀ : ∀ x, n₀ x ≠ 0)
    (hd : ∀ x, dist (unit (n₀ x)) (unit (n x)) < 1 / 2)
    {s₁ s₂ : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ F.below)
    (hs₁p : ∀ q ∈ F.below, IsSpinor (n₀ q) (s₁ q) ∧ s₁ q ≠ 0)
    (hs₂ : ContinuousOn s₂ {q | F.c ≤ F.f (F.Θ T q)})
    (hs₂p : ∀ q, F.c ≤ F.f (F.Θ T q) → IsSpinor (n₀ q) (s₂ q) ∧ s₂ q ≠ 0) {m : Fin g → ℤ}
    (hm : ∀ i, Winds (fun θ => spinorFactor (s₂ (B.param i (B.ε i, θ)))
      (s₁ (B.param i (B.ε i, θ)))) (m i)) :
    ∃ (U₁ U₂ : Set M) (t₁ t₂ : M → ℂ × ℂ), IsOpen U₁ ∧ IsOpen U₂ ∧ F.below ⊆ U₁ ∧
      {q | F.c ≤ F.f (F.Θ T q)} ⊆ U₂ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ t₁ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ t₂ ∧
      (∀ x ∈ U₁, IsSpinor (n x) (t₁ x) ∧ t₁ x ≠ 0) ∧
      (∀ x ∈ U₂, IsSpinor (n x) (t₂ x) ∧ t₂ x ≠ 0) ∧
      ∀ i (z : R3), z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) → z 1 ∈ Icc (7 / 12) (17 / 6) →
        conj (spinorFactor (t₂ (slabPoint B i z)) (t₁ (slabPoint B i z))) /
            spinorFactor (t₂ (slabPoint B i z)) (t₁ (slabPoint B i z)) =
          Complex.exp ((-(4 * π * m i * staircase (z 2)) : ℝ) * Complex.I) := by
  classical
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hK₁ : IsCompact F.below := F.isClosed_below.isCompact
  have hK₂ : IsCompact {q | F.c ≤ F.f (F.Θ T q)} := (isClosed_le continuous_const
    (F.f_smooth.continuous.comp (F.continuous_flow_at T))).isCompact
  obtain ⟨U₁, t₁, hU₁, hKU₁, ht₁, ht₁p, hc₁⟩ := exists_smooth_lift hK₁ hn h0
    (fun x _ => hn₀ x) (fun x _ => hd x) hs₁ hs₁p
  obtain ⟨U₂, t₂, hU₂, hKU₂, ht₂, ht₂p, hc₂⟩ := exists_smooth_lift hK₂ hn h0
    (fun x _ => hn₀ x) (fun x _ => hd x) hs₂ hs₂p
  set μ : M → ℂ := fun x => spinorFactor (t₂ x) (t₁ x)
  have hμ : ∀ x ∈ U₁ ∩ U₂, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ μ x ∧ μ x ≠ 0 := fun x hx =>
    ⟨(contDiffAt_spinorFactor (ht₂p x hx.2).2 (t₁ x)).comp_contMDiffAt (f := fun x => (t₂ x, t₁ x))
      ((ht₂ x).prodMk_space (ht₁ x)),
      spinorFactor_ne_zero (h0 x) (ht₂p x hx.2).1 (ht₂p x hx.2).2 (ht₁p x hx.1).1 (ht₁p x hx.1).2⟩
  -- the turns of the factor
  have hslab : ∀ i (δ τ θ : ℝ), |δ| ≤ B.ε i → τ ∈ Icc (0 : ℝ) T →
      F.Θ (-τ) (B.param i (δ, θ)) ∈ F.below ∩ {q | F.c ≤ F.f (F.Θ T q)} :=
    fun i δ τ θ hδ hτ => slab_mem_both B hδ hτ θ
  have hturn : ∀ i, Winds (fun θ => μ (F.Θ (-1) (B.param i (B.ε i / 2, θ)))) (m i) := by
    intro i
    have he := B.ε_pos i
    have hpar : ∀ p ∈ Icc (0 : ℝ) 1, |B.ε i - p * (B.ε i / 2)| ≤ B.ε i := fun p hp =>
      abs_le.2 ⟨by nlinarith [hp.2], by nlinarith [hp.1]⟩
    set P : ℝ × ℝ → M := fun p => F.Θ (-p.1) (B.param i (B.ε i - p.1 * (B.ε i / 2), p.2))
    have hP : ContinuousOn P (Icc 0 1 ×ˢ univ) := by
      refine F.continuous_flow.comp_continuousOn ((continuous_fst.neg).continuousOn.prodMk ?_)
      exact (B.continuousOn_param i).comp (f := fun p : ℝ × ℝ => (B.ε i - p.1 * (B.ε i / 2), p.2))
        (by fun_prop) fun p hp => ⟨abs_le.1 (hpar _ hp.1), mem_univ _⟩
    have hPm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        P p ∈ F.below ∩ {q | F.c ≤ F.f (F.Θ T q)} := fun p hp =>
      hslab i _ _ _ (hpar _ hp.1) ⟨hp.1.1, hp.1.2.trans (by linarith)⟩
    have hper : ∀ s, Periodic (fun θ => P (s, θ)) (2 * π) := fun s θ => by
      simp only [P]
      rw [← B.param_add_int i (B.ε i - s * (B.ε i / 2)) θ 1, Int.cast_one, one_mul]
    have hold : Winds (fun θ => spinorFactor (s₂ (P (1, θ))) (s₁ (P (1, θ)))) (m i) := by
      refine winds_of_homotopy (G := fun s θ => spinorFactor (s₂ (P (s, θ))) (s₁ (P (s, θ))))
        (continuousOn_spinorFactor (hs₂.comp hP fun p hp => (hPm p hp).2)
          (hs₁.comp hP fun p hp => (hPm p hp).1) fun p hp => (hs₂p _ (hPm p hp).2).2)
        (fun s hs θ => ?_) (fun s _ θ => by simp only [hper s θ]) ?_
      · have hm' := hPm (s, θ) ⟨hs, mem_univ _⟩
        exact spinorFactor_ne_zero (hn₀ _) (hs₂p _ hm'.2).1 (hs₂p _ hm'.2).2 (hs₁p _ hm'.1).1
          (hs₁p _ hm'.1).2
      · simpa [P, F.flow_zero] using hm i
    set Q : ℝ → M := fun θ => P (1, θ)
    have hQc : Continuous Q := hP.comp_continuous (f := fun θ : ℝ => ((1 : ℝ), θ)) (by fun_prop)
      fun θ => ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    have hQm : ∀ θ, Q θ ∈ F.below ∩ {q | F.c ≤ F.f (F.Θ T q)} := fun θ =>
      hPm _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    have hre : ∀ {K : Set M} {s t : M → ℂ × ℂ}, ContinuousOn s K → Continuous t →
        (∀ θ, Q θ ∈ K) →
        (∀ x ∈ K, snap (n x) (s x) ≠ 0 ∧ 0 < (spinorFactor (snap (n x) (s x)) (t x)).re) →
        Winds (fun θ => spinorFactor (snap (n (Q θ)) (s (Q θ))) (t (Q θ))) 0 :=
      fun hs ht hK hc => winds_of_re_pos
        (continuousOn_univ.1 (continuousOn_spinorFactor
          ((continuousOn_snap (hn.continuous.continuousOn) hs fun x _ => h0 x).comp
            (f := Q) hQc.continuousOn fun θ _ => hK θ)
          (ht.comp hQc).continuousOn fun θ _ => (hc _ (hK θ)).1))
        (fun θ => (hc _ (hK θ)).2) (by simp only [Q, ← hper 1 0, zero_add])
    have h1 := hre hs₁ ht₁.continuous (fun θ => (hQm θ).1) hc₁
    have h2 := hre hs₂ ht₂.continuous (fun θ => (hQm θ).2) hc₂
    have hall := ((h1.mul hold).mul (winds_zpow h2 (-1)))
    rw [zero_add, mul_zero, add_zero] at hall
    refine (congrArg (Winds · (m i)) (funext fun θ => ?_)).mp hall
    have hQ1 : Q θ = F.Θ (-1) (B.param i (B.ε i / 2, θ)) := by
      simp only [Q, P, one_mul]
      rw [show B.ε i - B.ε i / 2 = B.ε i / 2 by ring]
    rw [← hQ1]
    set x := Q θ
    set S₁ := snap (n x) (s₁ x)
    set S₂ := snap (n x) (s₂ x)
    have hS₁ : S₁ = (spinorFactor (s₂ x) (s₁ x) * S₂.1, spinorFactor (s₂ x) (s₁ x) * S₂.2) := by
      simp only [S₁, S₂]
      rw [← snap_mul, ← eq_spinorFactor (hn₀ x) (hs₂p x (hQm θ).2).1 (hs₂p x (hQm θ).2).2
        (hs₁p x (hQm θ).1).1]
    have e₁ := eq_spinorFactor (h0 x) (isSpinor_snap _ (s₁ x)) (hc₁ x (hQm θ).1).1
      (ht₁p x (hKU₁ (hQm θ).1)).1
    have e₂ := eq_spinorFactor (h0 x) (isSpinor_snap _ (s₂ x)) (hc₂ x (hQm θ).2).1
      (ht₂p x (hKU₂ (hQm θ).2)).1
    have hne : spinorFactor S₂ (t₂ x) ≠ 0 := fun e => by
      have := (hc₂ x (hQm θ).2).2
      simp only [S₂] at e
      rw [e, Complex.zero_re] at this
      exact lt_irrefl _ this
    show spinorFactor S₁ (t₁ x) * spinorFactor (s₂ x) (s₁ x) * spinorFactor S₂ (t₂ x) ^ (-1 : ℤ) =
      μ x
    have e₁' : t₁ x = (spinorFactor S₁ (t₁ x) * spinorFactor (s₂ x) (s₁ x) * S₂.1,
        spinorFactor S₁ (t₁ x) * spinorFactor (s₂ x) (s₁ x) * S₂.2) := by
      refine e₁.trans ?_
      rw [congrArg Prod.fst hS₁, congrArg Prod.snd hS₁, mul_assoc, mul_assoc]
    conv_rhs => simp only [μ]; rw [e₂, e₁', spinorFactor_mul_mul (hc₂ x (hQm θ).2).1 hne]
    rw [zpow_neg_one, div_eq_mul_inv]
  -- the phases
  have hphase : ∀ i, ∃ R : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ R ∧
      (∀ q, (∀ θ δ τ, |δ| < B.ε i → q ≠ F.Θ (-τ) (B.param i (δ, θ))) → R q = 0) ∧
      ∀ z : R3, z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) → z 1 ∈ Icc (7 / 12) (17 / 6) →
        conj (μ (slabPoint B i z)) / μ (slabPoint B i z) *
            Complex.exp ((-R (slabPoint B i z) : ℝ) * Complex.I) =
          Complex.exp ((-(4 * π * m i * staircase (z 2)) : ℝ) * Complex.I) := by
    intro i
    have he := B.ε_pos i
    have hstrip : ∀ z : R3, z 0 ∈ Ioo (B.ε i / 20) (19 * B.ε i / 20) → z ∈ slabStrip B i :=
      fun z hz =>
      show |z 0| < B.ε i from abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hin : ∀ z : R3, z 0 ∈ Ioo (B.ε i / 20) (19 * B.ε i / 20) → z 1 ∈ Ioo (1 / 4 : ℝ) 3 →
        slabPoint B i z ∈ U₁ ∩ U₂ := fun z h1 h2 => by
      have := hslab i (z 0) (z 1) (z 2) (hstrip z h1).le ⟨by linarith [h2.1], by linarith [h2.2]⟩
      exact ⟨hKU₁ this.1, hKU₂ this.2⟩
    set f : R3 → ℂ := fun z => conj (μ (slabPoint B i z)) / μ (slabPoint B i z) *
      Complex.exp ((4 * π * m i * staircase (z 2) : ℝ) * Complex.I)
    have hperg : ∀ δ τ θ : ℝ, slabPoint B i !₂[δ, τ, θ + 2 * π] = slabPoint B i !₂[δ, τ, θ] :=
      fun δ τ θ => by simpa using slabPoint_add_int (B := B) (i := i) δ τ θ 1
    have hexpn : ∀ (k : ℤ) (x : ℝ), Complex.exp ((x + 2 * π * k : ℝ) * Complex.I) =
        Complex.exp ((x : ℝ) * Complex.I) := fun k x => by
      push_cast
      rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * k * Complex.I = k * (2 * π * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hfper : ∀ δ τ θ : ℝ, f !₂[δ, τ, θ + 2 * π] = f !₂[δ, τ, θ] := fun δ τ θ => by
      have h1 := staircase_add_int θ 1
      rw [Int.cast_one, one_mul] at h1
      simp only [f, hperg]
      congr 1
      show Complex.exp ((4 * π * m i * staircase (θ + 2 * π) : ℝ) * Complex.I) =
        Complex.exp ((4 * π * m i * staircase θ : ℝ) * Complex.I)
      rw [h1, mul_add, mul_one, show 4 * π * (m i : ℝ) = 2 * π * ((2 * m i : ℤ) : ℝ) by
        push_cast; ring, hexpn]
    have hfsm : ∀ z : R3, z 0 ∈ Ioo (B.ε i / 20) (19 * B.ε i / 20) → z 1 ∈ Ioo (1 / 4 : ℝ) 3 →
        ContDiffAt ℝ ∞ f z := fun z h1 h2 => by
      have hμz : ContDiffAt ℝ ∞ (μ ∘ slabPoint B i) z := contMDiffAt_iff_contDiffAt.1
        ((hμ _ (hin z h1 h2)).1.comp z (contMDiffAt_slabPoint (hstrip z h1)))
      refine ((((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z hμz).mul
        (hμz.inv (hμ _ (hin z h1 h2)).2))).mul ?_
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_staircase.comp (contDiff_piLp_apply (p := 2))))).mul
          contDiff_const).cexp.contDiffAt
    have hf0 : ∀ z : R3, z 0 ∈ Ioo (B.ε i / 20) (19 * B.ε i / 20) → z 1 ∈ Ioo (1 / 4 : ℝ) 3 →
        f z ≠ 0 := fun z h1 h2 => mul_ne_zero (div_ne_zero
      ((map_ne_zero (starRingEnd ℂ)).2 (hμ _ (hin z h1 h2)).2) (hμ _ (hin z h1 h2)).2)
      (Complex.exp_ne_zero _)
    obtain ⟨l, hl, hlp⟩ := exists_periodic_log hfsm hf0 (fun δ τ θ _ _ => hfper δ τ θ)
      (δ' := B.ε i / 2) (τ' := 1) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by
        have hstep : Winds (fun θ =>
            Complex.exp ((4 * π * m i * staircase θ : ℝ) * Complex.I)) (2 * m i) := by
          have h1 := staircase_add_int 0 1
          rw [Int.cast_one, one_mul, zero_add] at h1
          refine ⟨fun θ => (4 * π * m i * staircase θ : ℝ) * Complex.I,
            (Complex.continuous_ofReal.comp
              (continuous_const.mul contDiff_staircase.continuous)).mul continuous_const,
            fun _ => rfl, ?_⟩
          simp only [h1]
          push_cast
          ring
        have h := ((winds_conj (hturn i)).mul (winds_zpow (hturn i) (-1))).mul hstep
        rw [show -m i + -1 * m i + 2 * m i = 0 by ring] at h
        refine (congrArg (Winds · 0) (funext fun θ => ?_)).mp h
        simp [f, slabPoint, div_eq_mul_inv])
    obtain ⟨χ₀, hχ₀s, hχ₀1, hχ₀0⟩ := exists_cutoff (a := B.ε i / 20) (a' := B.ε i / 8)
      (b' := 7 * B.ε i / 8) (b := 19 * B.ε i / 20) (by linarith) (by linarith)
    obtain ⟨χ₁, hχ₁s, hχ₁1, hχ₁0⟩ := exists_cutoff (a := 1 / 4) (a' := 7 / 12)
      (b' := 17 / 6) (b := 3) (by norm_num) (by norm_num)
    set O : Set R3 := {z | z 0 ∈ Ioo (B.ε i / 20) (19 * B.ε i / 20) ∧ z 1 ∈ Ioo (1 / 4 : ℝ) 3}
    obtain ⟨c₀, c₁, d₀, d₁, hc₀, hd₀, hc₁, hd₁, hsupp₀, hsupp₁⟩ :
        ∃ c₀ c₁ d₀ d₁ : ℝ, B.ε i / 20 < c₀ ∧ d₀ < 19 * B.ε i / 20 ∧ 1 / 4 < c₁ ∧ d₁ < 3 ∧
          (∀ x, x ∉ Icc c₀ d₀ → χ₀ x = 0) ∧ ∀ x, x ∉ Icc c₁ d₁ → χ₁ x = 0 := by
      obtain ⟨c₀, d₀, h1, h2, h3⟩ := hχ₀0
      obtain ⟨c₁, d₁, h4, h5, h6⟩ := hχ₁0
      exact ⟨c₀, c₁, d₀, d₁, h1, h2, h4, h5, h3, h6⟩
    obtain ⟨R, hR, hRv, hR0⟩ := exists_slab_extension (B := B) (i := i) (O := O)
      (C := {z : R3 | z 0 ∈ Icc c₀ d₀ ∧ z 1 ∈ Icc c₁ d₁})
      (h := fun z => χ₀ (z 0) * χ₁ (z 1) * (l z).im)
      ((isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 0)).inter
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 1)))
      (fun z hz => hstrip z hz.1) (by
        have hbox : slabPoint B i '' {z : R3 | z 0 ∈ Icc c₀ d₀ ∧ z 1 ∈ Icc c₁ d₁} =
            slabPoint B i '' {z : R3 | ∀ k, z k ∈
              Icc ((![c₀, c₁, 0] : Fin 3 → ℝ) k) ((![d₀, d₁, 2 * π] : Fin 3 → ℝ) k)} := by
          refine Subset.antisymm ?_ (image_mono fun z hz => ⟨hz 0, hz 1⟩)
          rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
          obtain ⟨k, hk⟩ : ∃ k : ℤ, z 2 + k * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
            refine ⟨-⌊z 2 / (2 * π)⌋, ?_⟩
            have a1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (z 2 / (2 * π)))
            have a2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (z 2 / (2 * π)))
            push_cast
            exact ⟨by nlinarith, by nlinarith⟩
          refine ⟨!₂[z 0, z 1, z 2 + k * (2 * π)], fun j => ?_, ?_⟩
          · fin_cases j
            exacts [h1, h2, hk]
          · rw [slabPoint_add_int]
            congr 1
            ext j
            fin_cases j <;> simp
        rw [hbox]
        exact (isCompact_image_box (by simp; linarith) (by simp; linarith)).isClosed)
      (fun z hz => ⟨⟨hc₀.trans_le hz.1.1, hz.1.2.trans_lt hd₀⟩,
        ⟨hc₁.trans_le hz.2.1, hz.2.2.trans_lt hd₁⟩⟩)
      (fun z hz z' hz' h => by
        obtain ⟨e0, e1, k, e2⟩ := eq_of_slabPoint (hstrip z hz.1) (hstrip z' hz'.1) h
        have hz2 : z' = !₂[z 0, z 1, z 2 + k * (2 * π)] := by
          ext j
          fin_cases j <;> simp [e0, e1, e2]
        have hz1 : z = !₂[z 0, z 1, z 2] := by
          ext j
          fin_cases j <;> simp
        rw [hz2, hlp _ _ _ hz.1 hz.2 k, ← hz1]
        simp)
      (fun z hz hc => by
        rcases not_and_or.1 hc with h | h
        · simp [hsupp₀ _ h]
        · simp [hsupp₁ _ h])
      (fun z hz => ((hχ₀s.comp (contDiff_piLp_apply (p := 2))).contDiffAt.mul
        (hχ₁s.comp (contDiff_piLp_apply (p := 2))).contDiffAt).mul
          (Complex.imCLM.contDiff.contDiffAt.comp z (hl z hz.1 hz.2).1))
    refine ⟨R, hR, fun q hq => hR0 q ?_, fun z h1 h2 => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact hq (z 2) (z 0) (z 1) (hstrip z ⟨hc₀.trans_le hz.1.1, hz.1.2.trans_lt hd₀⟩) rfl
    · have hzO : z ∈ O := ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
        ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
      rw [hRv z hzO, hχ₀1 _ h1, hχ₁1 _ h2, one_mul, one_mul]
      have hne := (hμ _ (hin z hzO.1 hzO.2)).2
      have habs : (l z).re = 0 := by
        have h := congrArg (fun x : ℂ => ‖x‖) (hl z hzO.1 hzO.2).2
        simp only [f, Complex.norm_exp, norm_mul, norm_div, Complex.norm_conj] at h
        rw [div_self (norm_ne_zero_iff.2 hne)] at h
        simpa using h
      have h := (hl z hzO.1 hzO.2).2
      rw [show l z = ((l z).im : ℂ) * Complex.I by
        apply Complex.ext <;> simp [habs]] at h
      have hc : ∀ a : ℝ, Complex.exp ((-a : ℝ) * Complex.I) * Complex.exp ((a : ℝ) * Complex.I) = 1 :=
        fun a => by rw [← Complex.exp_add]; push_cast; simp
      calc conj (μ (slabPoint B i z)) / μ (slabPoint B i z) *
            Complex.exp ((-(l z).im : ℝ) * Complex.I)
          = f z * Complex.exp ((-(4 * π * m i * staircase (z 2)) : ℝ) * Complex.I) *
              Complex.exp ((-(l z).im : ℝ) * Complex.I) := by
            simp only [f]
            linear_combination -(conj (μ (slabPoint B i z)) / μ (slabPoint B i z) *
              Complex.exp ((-(l z).im : ℝ) * Complex.I)) * hc (4 * π * m i * staircase (z 2))
        _ = _ := by
            rw [← h]
            linear_combination
              Complex.exp ((-(4 * π * m i * staircase (z 2)) : ℝ) * Complex.I) * hc (l z).im
  choose R hR hR0 hRv using hphase
  set φ : M → ℂ := fun x => Complex.exp ((-(∑ i, R i x) / 2 : ℝ) * Complex.I)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff
      ((ContMDiff.neg (contMDiff_finsetSum fun i _ => hR i)).div_const 2)
  refine ⟨U₁, U₂, t₁, fun x => (φ x * (t₂ x).1, φ x * (t₂ x).2), hU₁, hU₂, hKU₁, hKU₂, ht₁, ?_,
    ht₁p, fun x hx => ⟨(ht₂p x hx).1.mul _, fun e => (ht₂p x hx).2 (Prod.ext
      ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (Complex.exp_ne_zero _))
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (Complex.exp_ne_zero _)))⟩, fun i z h1 h2 => ?_⟩
  · exact fun x => ((contDiff_fst.mul contDiff_snd.fst).prodMk
      (contDiff_fst.mul contDiff_snd.snd)).contDiffAt.comp_contMDiffAt
        (f := fun x => (φ x, t₂ x)) ((hφ x).prodMk_space (ht₂ x))
  have he := B.ε_pos i
  have hzs : z ∈ slabStrip B i :=
    show |z 0| < B.ε i from abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  set x := slabPoint B i z
  have hx : x ∈ U₁ ∩ U₂ := by
    have := hslab i (z 0) (z 1) (z 2) hzs.le ⟨by linarith [h2.1], by linarith [h2.2]⟩
    exact ⟨hKU₁ this.1, hKU₂ this.2⟩
  have hsum : ∑ j, R j x = R i x := by
    refine Finset.sum_eq_single i (fun j _ hj => hR0 j x fun θ δ τ hδ e => ?_)
      fun h => absurd (Finset.mem_univ i) h
    have hcr : B.param j (δ, θ) ∈ F.level := F.exit_mem_level (B.crossing j δ θ hδ.le)
    have h3 := congrArg F.exit e
    rw [exit_slabPoint hzs, F.exit_flow (F.mem_crossing_of_level hcr), F.exit_level hcr] at h3
    exact Set.disjoint_left.1 (B.disjoint hj)
      (⟨(δ, θ), ⟨abs_le.1 hδ.le, mem_univ _⟩, rfl⟩ : B.param j (δ, θ) ∈ B.band j)
      (h3 ▸ ⟨(z 0, z 2), ⟨abs_le.1 hzs.le, mem_univ _⟩, rfl⟩)
  have hspin : spinorFactor (φ x * (t₂ x).1, φ x * (t₂ x).2) (t₁ x) = μ x / φ x := by
    conv_lhs => rw [eq_spinorFactor (h0 x) (ht₂p x hx.2).1 (ht₂p x hx.2).2 (ht₁p x hx.1).1]
    rw [spinorFactor_mul_mul (ht₂p x hx.2).2 (Complex.exp_ne_zero _)]
  rw [hspin, ← hRv i z h1 h2, map_div₀]
  have hcφ : conj (φ x) = Complex.exp (((∑ j, R j x) / 2 : ℝ) * Complex.I) := by
    simp only [φ, ← Complex.exp_conj]
    congr 1
    simp [neg_div, map_ofNat]
  have hφ0 : φ x ≠ 0 := Complex.exp_ne_zero _
  have hrot : φ x / conj (φ x) = Complex.exp ((-R i x : ℝ) * Complex.I) := by
    rw [hcφ, ← Complex.exp_sub, hsum]
    congr 1
    push_cast
    ring
  rw [← hrot]
  field_simp
  rfl

end FloerAnalysis.SpinPairing
