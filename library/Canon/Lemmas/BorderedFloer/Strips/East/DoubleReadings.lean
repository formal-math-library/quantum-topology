/-
The readings that a pair of functions gives on two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePairLimit
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleHolomorphic

/-!
# The readings of a pair

A pair of holomorphic functions with the same value at the centre gives on two merging sheets
readings that are the functions themselves where the cut-off is one and, with the cut off small
terms of the double cover, are everywhere those of the function of the pair.  They are smooth,
solve the equations with the terms of the sheets and tend to the limits of the pair.

## Main definitions

* `BorderedFloer.Strips.East.pairReading`: the reading at a point.
* `BorderedFloer.Strips.East.DoublePair.pairValue`: the two readings of a pair.

## Main results

* `BorderedFloer.Strips.East.tendstoUniformlyOn_zero_of_exp`: the logarithm of a uniform limit.
* `BorderedFloer.Strips.East.DoublePair.pairValue_add_correction`: the corrected readings.
* `BorderedFloer.Strips.East.DoublePair.equation_pairValue`: the equations.
* `BorderedFloer.Strips.East.DoublePair.tendstoUniformlyOn_pairValue`: the limit.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

/-- **The logarithm of a uniform limit.**  Continuous functions on a preconnected set whose
exponentials tend to one uniformly and which are real at one point tend to zero uniformly. -/
theorem tendstoUniformlyOn_zero_of_exp {ι : Type*} {l : Filter ι} {S : Set ℂ} {f : ι → ℂ → ℂ}
    {x₀ : ℂ} (hS : IsPreconnected S) (hx₀ : x₀ ∈ S) (hc : ∀ᶠ n in l, ContinuousOn (f n) S)
    (him : ∀ᶠ n in l, (f n x₀).im = 0)
    (h : TendstoUniformlyOn (fun n z => Complex.exp (f n z)) 1 l S) :
    TendstoUniformlyOn f 0 l S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1
    (continuousAt_clog Complex.one_mem_slitPlane) ε hε
  filter_upwards [hc, him, Metric.tendstoUniformlyOn_iff.1 h (min δ (1 / 2))
    (lt_min hδ (by norm_num))] with n hcn himn hn
  have hclose : ∀ z ∈ S, dist (Complex.exp (f n z)) 1 < min δ (1 / 2) := fun z hz => by
    rw [dist_comm]
    exact hn z hz
  have hslit : ∀ z ∈ S, Complex.exp (f n z) ∈ Complex.slitPlane := fun z hz => by
    refine Complex.ball_one_subset_slitPlane ?_
    exact mem_ball.2 ((hclose z hz).trans_le ((min_le_right _ _).trans (by norm_num)))
  set g : ℂ → ℂ := fun z => f n z - Complex.log (Complex.exp (f n z)) with hgdef
  have hg : ContinuousOn g S := hcn.sub ((hcn.cexp).clog hslit)
  have hint : ∀ z, ∃ m : ℤ, g z = m * (2 * Real.pi * Complex.I) := fun z => by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _),
      div_self (Complex.exp_ne_zero _)]
  have h0 : g x₀ = 0 := by
    have hl : Complex.log (Complex.exp (f n x₀)) = f n x₀ :=
      Complex.log_exp (by rw [himn]; linarith [Real.pi_pos]) (by rw [himn]; exact Real.pi_pos.le)
    rw [hgdef]
    exact sub_eq_zero.2 hl.symm
  have hzero : ∀ z ∈ S, g z = 0 := fun z hz => by
    obtain ⟨m, hm⟩ := hint z
    by_contra hne
    have him2 : (g z).im = m * (2 * Real.pi) := by simp [hm]
    have hm0 : m ≠ 0 := fun e => hne (by simp [hm, e])
    have hpre : IsPreconnected ((fun a => (g a).im) '' S) :=
      hS.image _ (Complex.continuous_im.comp_continuousOn hg)
    obtain ⟨a, ha, hav⟩ : ∃ a ∈ S, (g a).im = if 0 < m then Real.pi else -Real.pi := by
      split_ifs with hpos
      · refine (hpre.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨z, hz, rfl⟩ : _) ⟨?_, ?_⟩
        · simp [h0, Real.pi_pos.le]
        · simp only [him2]
          nlinarith [Real.pi_pos, (show (1 : ℝ) ≤ m by exact_mod_cast hpos)]
      · refine (hpre.Icc_subset ⟨z, hz, rfl⟩ ⟨x₀, hx₀, rfl⟩ : _) ⟨?_, ?_⟩
        · simp only [him2]
          have hle : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          nlinarith [Real.pi_pos]
        · simp [h0, Real.pi_pos.le]
    obtain ⟨m', hm'⟩ := hint a
    have h1 : (g a).im = m' * (2 * Real.pi) := by simp [hm']
    rw [hav] at h1
    split_ifs at h1 with hpos <;>
    · rcases le_or_gt m' 0 with h2 | h2
      · have : (m' : ℝ) ≤ 0 := by exact_mod_cast h2
        rcases eq_or_lt_of_le h2 with h3 | h3
        · simp [h3, Real.pi_ne_zero] at h1
        · have : (m' : ℝ) ≤ -1 := by exact_mod_cast (show m' ≤ -1 by omega)
          nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ m' := by exact_mod_cast h2
        nlinarith [Real.pi_pos]
  intro z hz
  rw [Pi.zero_apply, dist_zero_left, sub_eq_zero.1 (hzero z hz)]
  have := hδε ((hclose z hz).trans_le (min_le_left _ _))
  simpa using this

/-- The reading on a sheet of the pair `η`, `η'` with the mixing `m` and the small logarithms
`k`, `k'` under the cut-off `χ`. -/
def pairReading (χ : ℝ) (m k k' η η' : ℂ) : ℂ :=
  η + (1 - χ) * (k + m * ((η - η' - χ * (k - k')) / (1 + 2 * χ * m)))

/-- Where the cut-off is one it is the function of the sheet. -/
@[simp] theorem pairReading_one (m k k' η η' : ℂ) : pairReading 1 m k k' η η' = η := by
  simp [pairReading]

/-- With the cut off small terms it is the value of the pair on the sheet. -/
theorem pairReading_add {χ : ℝ} {m : ℂ} (hne : 1 + 2 * (χ : ℂ) * m ≠ 0) (k k' η η' : ℂ) :
    pairReading χ m k k' η η' +
        χ * (k + m * (pairReading χ m k k' η η' - pairReading χ m k' k η' η)) =
      η + k + m * (η - η') := by
  simp only [pairReading]
  rw [show η' - η - χ * (k' - k) = -(η - η' - χ * (k - k')) by ring, neg_div]
  have h := div_mul_cancel₀ (η - η' - χ * (k - k')) hne
  linear_combination m * (1 - (χ : ℂ)) * h

/-- The denominator of the gain does not vanish. -/
theorem one_add_cut_mixing_ne_zero {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) {p q : ℝ} {w : ℂ}
    (hp : |p| < ‖w‖ / 8) (hq : |q| < ‖w‖ / 8) :
    1 + 2 * (χ : ℂ) * sheetMixing p q w ≠ 0 := fun h0 => by
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_one, norm_neg, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hχ.1] at h1
  nlinarith [norm_sheetMixing_lt hp hq, hχ.1, hχ.2, norm_nonneg (sheetMixing p q w)]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

namespace DoublePair

variable (D : DoublePair M t₀)

/-- The small logarithm of a sheet. -/
def sheetShift (s : ℝ × ℝ) (j : Bool) (w : ℂ) : ℂ :=
  if j then sheetCorrection (D.left + D.right - D.lower) D.left D.right s.1 s.2 w
  else sheetCorrection D.lower D.right D.left s.1 s.2 w

/-- The two readings of a pair. -/
def pairValue (s : ℝ × ℝ) (η : Bool → ℂ → ℂ) (j : Bool) (w : ℂ) : ℂ :=
  pairReading (D.cut w) (sheetMixing s.1 s.2 w) (D.sheetShift s j w) (D.sheetShift s (!j) w)
    (η j w) (η (!j) w)

variable {D} {s : ℝ × ℝ} {η : Bool → ℂ → ℂ}

/-- On the inner disc the readings are the functions. -/
theorem pairValue_of_le (j : Bool) {w : ℂ} (hw : ‖w‖ ≤ D.cut.rIn) :
    D.pairValue s η j w = η j w := by
  rw [pairValue, D.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw), pairReading_one]

/-- Outside the support of the cut-off they are the values of the pair on the sheets. -/
theorem pairValue_of_ge (j : Bool) {w : ℂ} (hw : D.cut.rOut ≤ ‖w‖) :
    D.pairValue s η j w =
      η j w + D.sheetShift s j w + sheetMixing s.1 s.2 w * (η j w - η (!j) w) := by
  rw [pairValue, pairReading, D.cut.zero_of_le_dist (by simpa using hw)]
  simp only [Complex.ofReal_zero]
  ring

/-- **The corrected readings** are the values of the pair on the sheets. -/
theorem pairValue_add_correction (j : Bool) {w : ℂ} (hp : |s.1| < ‖w‖ / 8)
    (hq : |s.2| < ‖w‖ / 8) :
    D.pairValue s η j w + D.cut w * (D.sheetShift s j w + sheetMixing s.1 s.2 w *
        (D.pairValue s η j w - D.pairValue s η (!j) w)) =
      η j w + D.sheetShift s j w + sheetMixing s.1 s.2 w * (η j w - η (!j) w) := by
  simp only [pairValue, Bool.not_not]
  exact pairReading_add (one_add_cut_mixing_ne_zero ⟨D.cut.nonneg, D.cut.le_one⟩ hp hq) _ _ _ _

/-- The small logarithms are holomorphic. -/
theorem differentiableAt_sheetShift (j : Bool) {w : ℂ} (hp : |s.1| < ‖w‖ / 8)
    (hq : |s.2| < ‖w‖ / 8) : DifferentiableAt ℂ (D.sheetShift s j) w := by
  cases j
  · exact (differentiableAt_sheetCorrection hp hq D.lower D.right D.left).1
  · exact (differentiableAt_sheetCorrection hp hq (D.left + D.right - D.lower) D.left D.right).1

section

variable (hs : |s.1| < D.cut.rIn / 8 ∧ |s.2| < D.cut.rIn / 8)
  (hη : ∀ j, DifferentiableOn ℂ (η j) (ball 0 D.radius))
include hs hη

/-- The readings are smooth. -/
theorem contDiffAt_pairValue (j : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius) :
    ContDiffAt ℝ ∞ (D.pairValue s η j) w := by
  have hsm : ∀ {f : ℂ → ℂ} {O : Set ℂ}, IsOpen O → DifferentiableOn ℂ f O → w ∈ O →
      ContDiffAt ℝ ∞ f w := fun hO hf hwO =>
    ((hf.contDiffOn hO).contDiffAt (hO.mem_nhds hwO)).restrict_scalars ℝ
  rcases lt_or_ge ‖w‖ D.cut.rIn with h | h
  · refine (hsm isOpen_ball (hη j) hw).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with z hz
    exact pairValue_of_le j (le_of_lt hz)
  set O : Set ℂ := {z | |s.1| < ‖z‖ / 8 ∧ |s.2| < ‖z‖ / 8}
  have hO : IsOpen O := (isOpen_lt continuous_const (continuous_norm.div_const 8)).inter
    (isOpen_lt continuous_const (continuous_norm.div_const 8))
  have hwO : w ∈ O := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm : ContDiffAt ℝ ∞ (sheetMixing s.1 s.2) w := hsm hO (fun z hz =>
    (differentiableAt_sheetCorrection hz.1 hz.2 0 0 0).2.differentiableWithinAt) hwO
  have hk : ∀ i, ContDiffAt ℝ ∞ (D.sheetShift s i) w := fun i => hsm hO (fun z hz =>
    (differentiableAt_sheetShift i hz.1 hz.2).differentiableWithinAt) hwO
  have hχ : ContDiffAt ℝ ∞ (fun z : ℂ => ((D.cut z : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w D.cut.contDiffAt
  have hn := fun i => hsm isOpen_ball (hη i) hw
  have hden : ContDiffAt ℝ ∞ (fun z => (1 + 2 * (D.cut z : ℂ) * sheetMixing s.1 s.2 z)⁻¹) w :=
    (contDiffAt_const.add ((contDiffAt_const.mul hχ).mul hm)).inv
      (one_add_cut_mixing_ne_zero ⟨D.cut.nonneg, D.cut.le_one⟩ hwO.1 hwO.2)
  refine ((hn j).add (((contDiffAt_const (c := (1 : ℂ))).sub hχ).mul ((hk j).add (hm.mul
    ((((hn j).sub (hn (!j))).sub (hχ.mul ((hk j).sub (hk (!j))))).mul
      hden))))).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [pairValue, pairReading, div_eq_mul_inv]

omit hη in
/-- They are real on the axis for a pair that is. -/
theorem pairValue_im (j : Bool) (hreal : ∀ i, ∀ z ∈ ball (0 : ℂ) D.radius,
      η i (conj z) = conj (η i z)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius) (hi : w.im = 0) :
    (D.pairValue s η j w).im = 0 := by
  have hc : conj w = w := Complex.conj_eq_iff_im.2 hi
  have hn : ∀ i, conj (η i w) = η i w := fun i => by rw [← hreal i w hw, hc]
  rcases lt_or_ge ‖w‖ D.cut.rIn with h | h
  · rw [pairValue_of_le j h.le]
    exact Complex.conj_eq_iff_im.1 (hn j)
  have hp : |s.1| < ‖w‖ / 8 := by linarith [hs.1]
  have hq : |s.2| < ‖w‖ / 8 := by linarith [hs.2]
  have hk : ∀ i, conj (D.sheetShift s i w) = D.sheetShift s i w := fun i => by
    cases i
    · simpa [sheetShift, hc] using (sheetCorrection_conj hp hq D.lower D.right D.left).1.symm
    · simpa [sheetShift, hc] using
        (sheetCorrection_conj hp hq (D.left + D.right - D.lower) D.left D.right).1.symm
  have hm : conj (sheetMixing s.1 s.2 w) = sheetMixing s.1 s.2 w := by
    simpa [hc] using (sheetCorrection_conj hp hq 0 0 0).2.symm
  refine Complex.conj_eq_iff_im.1 ?_
  simp only [pairValue, pairReading, map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, hn, hk, hm]

/-- **The equations.**  With the term of its sheet each reading solves the Cauchy–Riemann
equation in the coordinate. -/
theorem equation_pairValue (j : Bool) {x : ℝ × ℝ} (hx : ‖edgeCoord t₀ x‖ < D.radius) :
    let w := edgeCoord t₀ x
    let F := fun y => D.pairValue s η j (edgeCoord t₀ y)
    fderiv ℝ F x (1, 0) + Complex.I * fderiv ℝ F x (0, 1) +
      cutDerivative D.bump x *
        (coupledShift (D.bump x) (sheetMixing s.1 s.2 w) (D.sheetShift s j w)
            (D.sheetShift s (!j) w) +
          coupledGain (D.bump x) (sheetMixing s.1 s.2 w) *
            (D.pairValue s η j w - D.pairValue s η (!j) w)) = 0 := by
  intro w F
  have hw : w ∈ ball (0 : ℂ) D.radius := mem_ball_zero_iff.2 hx
  have hd : ∀ i, DifferentiableAt ℝ (fun y => D.pairValue s η i (edgeCoord t₀ y)) x := fun i =>
    DifferentiableAt.comp (g := D.pairValue s η i) (f := edgeCoord t₀) x
      ((contDiffAt_pairValue hs hη i hw).differentiableAt (by simp))
      (hasFDerivAt_edgeCoord x).differentiableAt
  have he : ∀ i, DifferentiableAt ℂ (η i) w := fun i =>
    (hη i).differentiableAt (isOpen_ball.mem_nhds hw)
  have hedge : Continuous (edgeCoord t₀) := (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous
  rcases lt_or_ge ‖w‖ D.cut.rIn with h | h
  · have hev : ∀ᶠ y in 𝓝 x, ‖edgeCoord t₀ y‖ < D.cut.rIn :=
      (isOpen_lt hedge.norm continuous_const).mem_nhds h
    have hflat : D.bump =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      hev.mono fun y hy => D.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy.le)
    have hF : F =ᶠ[𝓝 x] fun y => η j (edgeCoord t₀ y) :=
      hev.mono fun y hy => pairValue_of_le j hy.le
    rw [hF.fderiv_eq, equation_comp_edgeCoord (he j)]
    simp [cutDerivative, hflat.fderiv_eq]
  set O : Set (ℝ × ℝ) :=
    {y | |s.1| < ‖edgeCoord t₀ y‖ / 8 ∧ |s.2| < ‖edgeCoord t₀ y‖ / 8}
  have hO : IsOpen O := (isOpen_lt continuous_const (hedge.norm.div_const 8)).inter
    (isOpen_lt continuous_const (hedge.norm.div_const 8))
  have hxO : x ∈ O := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm := (differentiableAt_sheetCorrection hxO.1 hxO.2 0 0 0).2
  have hk := fun i => differentiableAt_sheetShift (D := D) i hxO.1 hxO.2
  refine ((equation_coupled (D.contDiff_bump.1.differentiable (by simp) x) hm (hk j) (hk (!j))
    (hd j) (hd (!j)) (one_add_cut_mixing_ne_zero (D.contDiff_bump.2 x) hxO.1 hxO.2)).1
      ⟨?_, ?_⟩).1
  · have hev : (fun y => D.pairValue s η j (edgeCoord t₀ y) +
        ((D.bump y : ℂ) * D.sheetShift s j (edgeCoord t₀ y) +
          D.bump y * sheetMixing s.1 s.2 (edgeCoord t₀ y) *
            (D.pairValue s η j (edgeCoord t₀ y) - D.pairValue s η (!j) (edgeCoord t₀ y))))
        =ᶠ[𝓝 x] fun y => (fun z => η j z + D.sheetShift s j z +
          sheetMixing s.1 s.2 z * (η j z - η (!j) z)) (edgeCoord t₀ y) := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      rw [← pairValue_add_correction j hy.1 hy.2, bump]
      ring
    simp only [hev.fderiv_eq]
    exact equation_comp_edgeCoord
      (((he j).add (hk j)).add (hm.mul ((he j).sub (he (!j)))))
  · have hev : (fun y => D.pairValue s η (!j) (edgeCoord t₀ y) +
        ((D.bump y : ℂ) * D.sheetShift s (!j) (edgeCoord t₀ y) -
          D.bump y * sheetMixing s.1 s.2 (edgeCoord t₀ y) *
            (D.pairValue s η j (edgeCoord t₀ y) - D.pairValue s η (!j) (edgeCoord t₀ y))))
        =ᶠ[𝓝 x] fun y => (fun z => η (!j) z + D.sheetShift s (!j) z +
          sheetMixing s.1 s.2 z * (η (!j) z - η j z)) (edgeCoord t₀ y) := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      have := pairValue_add_correction (D := D) (η := η) (!j) hy.1 hy.2
      rw [Bool.not_not] at this
      rw [← this, bump]
      ring
    simp only [hev.fderiv_eq]
    exact equation_comp_edgeCoord
      (((he (!j)).add (hk (!j))).add (hm.mul ((he (!j)).sub (he j))))

end

/-- **The limit.**  Where the functions of pairs, shifted by constants, converge uniformly, their
readings converge to the same limits. -/
theorem tendstoUniformlyOn_pairValue {ι : Type*} {l : Filter ι} {σ : ι → ℝ × ℝ}
    {θ : ι → Bool → ℂ → ℂ} {μ : ι → Bool → ℂ} {g : Bool → ℂ → ℂ} {L : Bool → ℂ} {r : ℝ}
    (hσ : Tendsto σ l (𝓝 0)) (hμ : ∀ i, Tendsto (fun n => μ n i) l (𝓝 (L i)))
    (hg : ∀ i, ContinuousOn (g i) (closedBall 0 r))
    (hθ : ∀ i, TendstoUniformlyOn (fun n w => θ n i w + μ n i) (g i) l (closedBall 0 r))
    (j : Bool) :
    TendstoUniformlyOn (fun n w => D.pairValue (σ n) (θ n) j w + μ n j) (g j) l
      (closedBall 0 r) := by
  have hρ : 0 < D.cut.rIn := D.cut.rIn_pos
  choose C hC using fun i => (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hg i)
  set K : Set ℂ := closedBall (0 : ℂ) r \ ball 0 D.cut.rIn
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).diff isOpen_ball
  set B := |C true| + |C false| + ‖L true‖ + ‖L false‖ + 5
  have hB : 0 < B := by positivity
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  set e := min 1 (ε / (16 * B))
  have he : 0 < e := lt_min one_pos (by positivity)
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ w ∈ K, ‖sheetMixing x.1 x.2 w‖ < e ∧
      ∀ i, ‖D.sheetShift x i w‖ < e := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    have hw0 : 0 < ‖w‖ := hρ.trans_le (not_lt.1 fun hlt => hw.2 (mem_ball_zero_iff.2 hlt))
    have hne : w ≠ 0 := norm_pos_iff.1 hw0
    have hc := fun κ a c => contDiffAt_sheetCorrection (p := 0) (q := 0) (w := w)
      (by simpa using hw0) (by simpa using hw0) κ a c (n := 0)
    have hlt : ∀ {f : (ℝ × ℝ) × ℂ → ℂ}, ContinuousAt f ((0, 0), w) → f ((0, 0), w) = 0 →
        ∀ᶠ v in 𝓝 (((0 : ℝ), (0 : ℝ)), w), ‖f v‖ < e := fun {f} hf hf0 =>
      hf.norm.eventually_lt continuousAt_const (by simpa [hf0] using he)
    refine (hlt (hc 0 0 0).2.continuousAt (sheetMixing_zero hne)).and (eventually_all.2 fun i => ?_)
    cases i
    · exact hlt (hc D.lower D.right D.left).1.continuousAt (sheetCorrection_zero _ _ _ hne)
    · exact hlt (hc (D.left + D.right - D.lower) D.left D.right).1.continuousAt
        (sheetCorrection_zero _ _ _ hne)
  filter_upwards [hσ.eventually hsmall,
    eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1 (hθ i) (min (ε / 2) 1)
      (lt_min (half_pos hε) one_pos),
    eventually_all.2 fun i => Metric.tendsto_nhds.1 (hμ i) 1 one_pos,
    hσ.eventually (Metric.ball_mem_nhds (0 : ℝ × ℝ) (show 0 < D.cut.rIn / 8 by positivity))]
    with n hk hn hm hball w hw
  have h0 : dist (g j w) (θ n j w + μ n j) < ε / 2 := (hn j w hw).trans_le (min_le_left _ _)
  rcases le_or_gt ‖w‖ D.cut.rIn with h | h
  · rw [pairValue_of_le j h]
    linarith
  obtain ⟨hm1, hk1⟩ := hk w ⟨hw, fun hb => (mem_ball_zero_iff.1 hb).not_ge h.le⟩
  have hval : ∀ i, ‖θ n i w‖ ≤ |C i| + ‖L i‖ + 2 := fun i => by
    have h1 := hn i w hw
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := hm i
    rw [dist_eq_norm] at h2
    have h3 := norm_le_norm_add_norm_sub' (θ n i w + μ n i) (g i w)
    have h4 := norm_le_norm_add_norm_sub' (μ n i) (L i)
    have h5 : ‖θ n i w‖ ≤ ‖θ n i w + μ n i‖ + ‖μ n i‖ := by
      simpa using norm_sub_le (θ n i w + μ n i) (μ n i)
    have h6 := hC i w hw
    have h7 := min_le_right (ε / 2) 1
    linarith [le_abs_self (C i)]
  have hsig := mem_ball_zero_iff.1 hball
  have hne := one_add_cut_mixing_ne_zero (χ := D.cut w) (p := (σ n).1) (q := (σ n).2) (w := w)
    ⟨D.cut.nonneg, D.cut.le_one⟩
    (by have := norm_fst_le (σ n); rw [Real.norm_eq_abs] at this; linarith)
    (by have := norm_snd_le (σ n); rw [Real.norm_eq_abs] at this; linarith)
  set m := sheetMixing (σ n).1 (σ n).2 w
  set χ := D.cut w
  set k₁ := D.sheetShift (σ n) j w
  set k₂ := D.sheetShift (σ n) (!j) w
  have hχ : 0 ≤ χ ∧ χ ≤ 1 := ⟨D.cut.nonneg, D.cut.le_one⟩
  have hmq : ‖m‖ ≤ 1 / 4 := (norm_sheetMixing_lt
    (by have := norm_fst_le (σ n); rw [Real.norm_eq_abs] at this; linarith)
    (by have := norm_snd_le (σ n); rw [Real.norm_eq_abs] at this; linarith)).le
  have hden : (1 / 2 : ℝ) ≤ ‖1 + 2 * (χ : ℂ) * m‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(2 * (χ : ℂ) * m))
    rw [sub_neg_eq_add, norm_neg, norm_one, norm_mul, norm_mul, RCLike.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hχ.1] at this
    nlinarith [norm_nonneg m]
  have hnum : ‖θ n j w - θ n (!j) w - χ * (k₁ - k₂)‖ ≤ 2 * B := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_sub_le (θ n j w) (θ n (!j) w)
    have h2 : ‖(χ : ℂ) * (k₁ - k₂)‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans ((norm_sub_le _ _).trans ?_)
      linarith [hk1 j, hk1 (!j), min_le_left (1 : ℝ) (ε / (16 * B))]
    have hb : ‖θ n j w‖ + ‖θ n (!j) w‖ + 2 ≤ 2 * B := by
      have h3 := hval j
      have h4 := hval (!j)
      cases j <;> simp only [Bool.not_false, Bool.not_true] at h3 h4 ⊢ <;>
        linarith [abs_nonneg (C true), abs_nonneg (C false), norm_nonneg (L true),
          norm_nonneg (L false)]
    linarith
  have hdiff : ‖D.pairValue (σ n) (θ n) j w - θ n j w‖ ≤ e + e * (4 * B) := by
    rw [pairValue, pairReading, add_sub_cancel_left, norm_mul,
      show ((1 : ℂ) - χ) = ((1 - χ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hχ.2] : (0 : ℝ) ≤ 1 - χ)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ.1])).trans
      ((norm_add_le _ _).trans (add_le_add (hk1 j).le ?_))
    rw [norm_mul, norm_div]
    refine mul_le_mul hm1.le ?_ (by positivity) he.le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hB1 : 1 ≤ B := by
    linarith [abs_nonneg (C true), abs_nonneg (C false), norm_nonneg (L true),
      norm_nonneg (L false)]
  have heε : e + e * (4 * B) ≤ ε / 2 := by
    calc e + e * (4 * B) ≤ e * (8 * B) := by nlinarith
      _ ≤ ε / (16 * B) * (8 * B) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp; ring
  calc dist (g j w) (D.pairValue (σ n) (θ n) j w + μ n j)
      ≤ dist (g j w) (θ n j w + μ n j) +
        dist (θ n j w + μ n j) (D.pairValue (σ n) (θ n) j w + μ n j) := dist_triangle _ _ _
    _ < _ := by
        rw [dist_add_right, dist_eq_norm (θ n j w), norm_sub_rev]
        nlinarith

end DoublePair

end BorderedFloer.Strips.East
