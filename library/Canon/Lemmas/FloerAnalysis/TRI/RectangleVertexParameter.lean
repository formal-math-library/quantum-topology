/-
The parameter of the paths at the two ends of a rectangle of a family with moved coordinates.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily

/-!
# Paths moved by a parameter at the ends of a rectangle

At `±i` a family with moved coordinates is the path of the vertex at the abscissa of
`e^{iπ(s + it)} + σ`, so the path moved by the parameter `u = σ e^{-π|t|}`: the argument of
`e^{iπ s} + u`.  For small `u` the moved paths of a nearly symmetric path give coefficients of the
strip equation in a chart family along a disc, and deep at the end the parameter is small and
Lipschitz in the height (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.movedPathAbscissa`, `FloerAnalysis.movedPath`: the moved abscissa and path.

## Main results

* `FloerAnalysis.MultiAnalyticData.isStripCoeff_movedPath`: the coefficients.
* `FloerAnalysis.IsMovedRectangleFamily.exists_endParameter`: the family deep at the two ends.
-/

open Complex Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The abscissa of `e^{iπ s} + u`. -/
def movedPathAbscissa (u s : ℝ) : ℝ :=
  arg (cexp (π * s * I) + u) / π

/-- The path moved by `u`, at the lower end (`true`) or at the upper end (`false`), which is
turned half around. -/
def movedPath {α : Type*} (lower : Bool) (Jp : ℝ → α) (u : ℝ) : ℝ → α :=
  fun s => Jp (bif lower then movedPathAbscissa u s else 1 - movedPathAbscissa u (1 - s))

/-- It is an abscissa. -/
theorem movedPathAbscissa_mem (u : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    movedPathAbscissa u s ∈ Icc (0 : ℝ) 1 := by
  have h : 0 ≤ arg (cexp (π * s * I) + u) := arg_nonneg_iff.2 (by
    rw [add_im, ofReal_im, add_zero, ← ofReal_mul, exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
      (mul_le_of_le_one_right Real.pi_pos.le hs.2))
  exact ⟨div_nonneg h Real.pi_pos.le, (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩

/-- Without a parameter it is the abscissa itself. -/
theorem movedPathAbscissa_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : movedPathAbscissa 0 s = s := by
  have harg := arg_exp_pi_I_mul (w := (s : ℂ)) (by simp; linarith [hs.1]) (by simpa using hs.2)
  rw [ofReal_re] at harg
  rw [movedPathAbscissa, ofReal_zero, add_zero, mul_right_comm, harg, mul_comm π s,
    mul_div_assoc, div_self Real.pi_ne_zero, mul_one]

/-- The abscissa read by a moved path. -/
theorem movedPath_abscissa_mem (lower : Bool) (u : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (bif lower then movedPathAbscissa u s else 1 - movedPathAbscissa u (1 - s)) ∈
      Icc (0 : ℝ) 1 := by
  cases lower
  · have h := movedPathAbscissa_mem u (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨by simpa using h.2, by simpa using h.1⟩
  · exact movedPathAbscissa_mem u hs

/-- Without a parameter the moved path is the path on the unit interval. -/
theorem movedPath_zero {α : Type*} (lower : Bool) (Jp : ℝ → α) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : movedPath lower Jp 0 s = Jp s := by
  cases lower
  · simp [movedPath, movedPathAbscissa_zero (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  · simp [movedPath, movedPathAbscissa_zero hs]

/-- The argument is smooth on the closed upper half plane without zero. -/
theorem contDiffOn_arg_upperHalfPlane :
    ContDiffOn ℝ ∞ Complex.arg {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} := by
  have h : ContDiffOn ℝ ∞ (fun q : ℂ => Real.pi / 2 + (Complex.log (-Complex.I * q)).im)
      {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} := fun q hq => by
    have hmem : -Complex.I * q ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hq.1.lt_or_eq with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr fun h' => hq.2 (Complex.ext (by simpa using h') h.symm)
    exact (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp q
      (((Complex.contDiffAt_log (n := ∞) hmem).restrict_scalars ℝ).comp q
        (contDiffAt_const.mul contDiffAt_id)))).contDiffWithinAt
  refine h.congr fun q hq => ?_
  have hre : 0 ≤ (-Complex.I * q).re := by simpa using hq.1
  obtain ⟨hlo, hhi⟩ := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  conv_lhs => rw [show q = Complex.I * (-Complex.I * q) by linear_combination q * Complex.I_mul_I]
  rw [Complex.arg_mul Complex.I_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hq.2)
    (by rw [Complex.arg_I, mem_Ioc]; constructor <;> linarith [Real.pi_pos]),
    Complex.arg_I, Complex.log_im]

/-- The moved abscissa is smooth for small parameters. -/
theorem contDiffOn_movedPathAbscissa :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ => movedPathAbscissa a.1 a.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine (contDiffOn_arg_upperHalfPlane.comp
    (((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const).cexp.add (ofRealCLM.contDiff.comp contDiff_fst)).contDiffOn
    fun a ha => ?_).div_const _
  show 0 ≤ (cexp (π * a.2 * I) + a.1).im ∧ cexp (π * a.2 * I) + a.1 ≠ 0
  rw [← ofReal_mul]
  refine ⟨?_, fun h => ?_⟩
  · rw [add_im, ofReal_im, add_zero, exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le ha.2.2)
  · have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_exp_ofReal_mul_I, norm_neg, norm_real, Real.norm_eq_abs] at h1
    linarith [abs_lt.2 ha.1]

/-- The abscissa of a moved path is smooth for small parameters. -/
theorem contDiffOn_movedPath_abscissa (lower : Bool) :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ =>
      bif lower then movedPathAbscissa a.1 a.2 else 1 - movedPathAbscissa a.1 (1 - a.2))
      (Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  cases lower <;> simp only [cond_true, cond_false]
  · have hmap : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ => (a.1, 1 - a.2))
        (Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
    have hmaps : MapsTo (fun a : ℝ × ℝ => (a.1, 1 - a.2)) (Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      fun a ha => ⟨ha.1, by linarith [ha.2.2], by linarith [ha.2.1]⟩
    have hflip : ContDiffOn ℝ ∞ ((fun a : ℝ × ℝ => movedPathAbscissa a.1 a.2) ∘
        fun a : ℝ × ℝ => (a.1, 1 - a.2)) (Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      contDiffOn_movedPathAbscissa.comp hmap hmaps
    simp only [Function.comp_def] at hflip
    exact (contDiffOn_const (c := (1 : ℝ))).sub hflip
  · exact contDiffOn_movedPathAbscissa

/-- The coefficients of a moved almost complex path are smooth for small parameters. -/
theorem contDiffOn_coefficients_movedPath {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (lower : Bool)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJp : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp)
    (x₀ : X) :
    ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (movedPath lower Jp b.1) x₀ b.2)
      (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
  ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJp).2 x₀).comp
    (((contDiffOn_movedPath_abscissa lower).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      fun b hb => ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, hb.2.1⟩).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn)
    fun b hb => ⟨movedPath_abscissa_mem lower _ hb.2.1, hb.2.2⟩

/-- In the coordinates of the strip the coordinate moved by `σ` is the abscissa moved by
`σ e^{π t}`. -/
theorem vertexCoordinate_stripMap (σ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    vertexCoordinate σ (HeegaardFloer.stripMap (s + t * I)) =
      movedPathAbscissa (σ * Real.exp (π * t)) s := by
  rw [vertexCoordinate, movedPathAbscissa, halfPlanePoint_stripMap
    (exp_pi_I_mul_add_I_ne_zero (by simpa using hs.1) (by simpa using hs.2))]
  congr 1
  have he : cexp (π * I * (s + t * I)) + σ =
      (Real.exp (-(π * t)) : ℂ) * (cexp (π * s * I) + (σ * Real.exp (π * t) : ℝ)) := by
    have h1 : (Real.exp (-(π * t)) : ℂ) * (Real.exp (π * t) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add]; simp
    have h2 : cexp (π * I * (s + t * I)) = (Real.exp (-(π * t)) : ℂ) * cexp (π * s * I) := by
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (π * t : ℂ) * I_mul_I
    rw [h2, mul_add, ofReal_mul, mul_left_comm, h1, mul_one]
  rw [he, arg_real_mul _ (Real.exp_pos _)]

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- A path of nearly symmetric structures moved by small parameters gives coefficients of the
strip equation in a chart family along a disc. -/
theorem isStripCoeff_movedPath {i l : Fin N} (hil : i ≠ l) (lower : Bool)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) x y Φ Ψ V W ρ R) :
    TR.IsStripCoeff (Ioo (-(1 / 2) : ℝ) (1 / 2)) ρ (R + 1)
      (TR.chartLead Φ (movedPath lower Jp)) (TR.chartZero Φ (movedPath lower Jp)) := by
  have hsm := contDiffOn_coefficients_movedPath lower hJp.1
  have hpath : ∀ c ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        (movedPath lower Jp c) := by
    intro c hc
    refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2 ⟨?_, fun x₀ => ?_⟩, ?_, ?_⟩
    · exact fun s hs => hJp.1.1 _ (movedPath_abscissa_mem lower c hs)
    · have hin : ContDiffOn ℝ ∞ (fun b : ℝ × (Fin D.d → ℂ) => (c, b))
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target) :=
        (contDiff_prodMk_right c).contDiffOn
      have h2 := (hsm x₀).comp hin fun b hb => ⟨hc, hb⟩
      exact h2
    · exact fun s hs => hJp.2.1 _ (movedPath_abscissa_mem lower c hs)
    · exact fun s hs => hJp.2.2 _ (movedPath_abscissa_mem lower c hs)
  exact TR.isStripCoeff_chart h isOpen_Ioo _ (fun c hc => (hpath c hc).1) hsm
    (fun c hc _ hz => TorusChart.exists_straightening_upper
      (Δ.pairData i l hil).toNearlySymmetricData (hpath c hc) hz)
    fun c hc _ hz => TorusChart.exists_straightening_lower
      (Δ.pairData i l hil).toNearlySymmetricData (hpath c hc) hz

end MultiAnalyticData

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {σ : Fin 4 → ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **A family with moved coordinates deep at an end.**  Near a positive height it is there the
path of the vertex moved by `σ e^{-π|t|}`, which is small and Lipschitz in the height. -/
theorem IsMovedRectangleFamily.exists_endParameter (hJ : IsMovedRectangleFamily V g P σ J)
    {h₀ : ℝ} (h₀pos : 0 < h₀) (lower : Bool) :
    ∃ η > 0, ∃ M > 0, ∃ L : ℝ, ∀ h, |h - h₀| ≤ η →
      |σ (bif lower then 0 else 3) h| ≤ L ∧
      (∀ h', |h' - h₀| ≤ η →
        |σ (bif lower then 0 else 3) h - σ (bif lower then 0 else 3) h'| ≤ L * |h - h'|) ∧
      ∀ q ∈ strip, (bif lower then q.2 < -M else M < q.2) →
        |σ (bif lower then 0 else 3) h * Real.exp (-(π * |q.2|))| ≤ 1 / 4 ∧
        J (h, trianglePoint q) = movedPath lower (P (bif lower then 0 else 3))
          (σ (bif lower then 0 else 3) h * Real.exp (-(π * |q.2|))) q.1 := by
  set k : Fin 4 := bif lower then 0 else 3 with hk
  set K := Icc (h₀ / 2) (3 * h₀ / 2)
  have hKpos : K ⊆ Ioi 0 := fun a ha => lt_of_lt_of_le (half_pos h₀pos) ha.1
  have hσ : ContDiffOn ℝ ∞ (σ k) K := (hJ.shift_smooth k).mono hKpos
  obtain ⟨L₁, hL₁⟩ := hσ.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
  set L := max (L₁ : ℝ) B
  obtain ⟨ε, hε, hcor⟩ := hJ.corners (h₀ / 2) (3 * h₀ / 2) (half_pos h₀pos)
  obtain ⟨Rt, hRt⟩ := StripDisc.exists_forall_stripMap_mem_top (ball_mem_nhds I hε)
  obtain ⟨Rb, hRb⟩ := StripDisc.exists_forall_stripMap_mem_bot (ball_mem_nhds (-I) hε)
  set M := max (max Rt Rb) (max (4 * |L|) (2 * h₀))
  have hM0 : 0 < M := lt_of_lt_of_le (by linarith : 0 < 2 * h₀)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨h₀ / 2, half_pos h₀pos, M, hM0, L, fun h hh => ?_⟩
  have hmemK : ∀ {a : ℝ}, |a - h₀| ≤ h₀ / 2 → a ∈ K := fun {a} ha =>
    ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩
  have hb : |σ k h| ≤ L := (hB h (hmemK hh)).trans (le_max_right _ _)
  refine ⟨hb, fun h' hh' => ?_, fun q hq hdeep => ?_⟩
  · have := hL₁.dist_le_mul h (hmemK hh) h' (hmemK hh')
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have habs : M < |q.2| := by
    cases lower <;> simp only [cond_true, cond_false] at hdeep
    · exact hdeep.trans_le (le_abs_self _)
    · exact (lt_neg.1 hdeep).trans_le (neg_le_abs _)
  have hsmall : |σ k h * Real.exp (-(π * |q.2|))| ≤ 1 / 4 := by
    have h4 : 4 * |L| < |q.2| := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt habs
    have h5 := Real.add_one_le_exp (π * |q.2|)
    have h6 : 4 * |L| ≤ Real.exp (π * |q.2|) := by
      nlinarith [Real.two_le_pi, abs_nonneg q.2]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [hb.trans (le_abs_self L)]
  refine ⟨hsmall, ?_⟩
  have hnot : q.1 = 0 → q.2 ≠ 0 ∧ q.2 ≠ h := fun _ => by
    have h2 : h < M := by
      linarith [(hmemK hh).2, (le_max_right (4 * |L|) (2 * h₀)).trans (le_max_right (max Rt Rb) _)]
    cases lower <;> simp only [cond_true, cond_false] at hdeep
    · exact ⟨(hM0.trans hdeep).ne', (h2.trans hdeep).ne'⟩
    · have hh0 : (0 : ℝ) < h := hKpos (hmemK hh)
      exact ⟨by intro e; linarith, by intro e; linarith⟩
  have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1
  have hdom : (h, trianglePoint q) ∈ rectangleDomain :=
    ⟨hKpos (hmemK hh), mem_closedBall_zero_iff.2 (norm_stripMap_le hre.1 hre.2),
      stripMap_notMem_rectangleCorners hq.1 hnot⟩
  have hnear : ‖trianglePoint q - rectangleCorner h k‖ < ε := by
    cases lower <;> simp only [cond_true, cond_false] at hdeep
    · have h1 : Rt ≤ q.2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hdeep.le
      simpa [hk, rectangleCorner, trianglePoint, dist_eq_norm]
        using hRt _ hre (by simpa using h1)
    · have h1 : Rb ≤ -q.2 :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (lt_neg.1 hdeep).le
      simpa [hk, rectangleCorner, trianglePoint, dist_eq_norm]
        using hRb _ hre (by simpa using h1)
  rw [hcor h (hmemK hh) k _ hdom hnear]
  show P k _ = P k _
  congr 1
  cases lower <;> simp only [cond_true, cond_false] at hdeep hk ⊢ <;> simp only [hk]
  · show 1 - vertexCoordinate (σ 3 h) (-trianglePoint q) = _
    rw [trianglePoint, ← StripDisc.stripMap_one_sub (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2),
      show (1 : ℂ) - (q.1 + q.2 * I) = ((1 - q.1 : ℝ) : ℂ) + ((-q.2 : ℝ) : ℂ) * I by
        push_cast; ring,
      vertexCoordinate_stripMap _ ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩,
      abs_of_pos (hM0.trans hdeep), mul_neg]
  · show vertexCoordinate (σ 0 h) (trianglePoint q) = _
    rw [trianglePoint, vertexCoordinate_stripMap _ hq.1,
      abs_of_neg (by linarith), mul_neg, neg_neg]

end FloerAnalysis
