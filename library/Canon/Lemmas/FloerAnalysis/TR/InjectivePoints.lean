/-
Injective points of solutions of the Cauchy-Riemann equation on the strip.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Coordinates
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Injective points

Let `f` be a smooth map of the open strip `(0, 1) × ℝ` into a manifold, with
`∂f/∂s + J_s ∂f/∂t = 0`, tending to `x` and `y` at the two ends and not constant.  Every non-empty
open subset of the strip contains a non-empty open set of *injective points*: points `(s, t)` with
`∂f/∂t ≠ 0` at which `f` takes a value other than `x`, `y` that it takes at no other point of the
line of the same `s`.

Only unique continuation from an open set is used.  The values at the critical points form a null
set by Sard's theorem in dimension two; if the values near a point were all repeated at regular
points, the category theorem would give a local translation `t ↦ t + c` preserving `f`, so `f`
would be periodic and hence constant.

## Main results

* `FloerAnalysis.IsOpenStripSolution.exists_isOpen_injective`: injective points.
* `FloerAnalysis.IsOpenStripSolution.exists_nhds_preimage_subset`: near an injective point, only
  nearby points of the strip are sent near its pair `(s, f (s, t))`.
* `FloerAnalysis.IsOpenStripSolution.eqOn_of_snd_fderiv_eq_zero`: critical points have empty
  interior.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer.PathCoefficients (coefficients contDiffOn_coefficients)

noncomputable section

namespace FloerAnalysis

/-- The open strip `(0, 1) × ℝ`. -/
def openStrip : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ univ

theorem isOpen_openStrip : IsOpen openStrip := isOpen_Ioo.prod isOpen_univ

theorem isPreconnected_openStrip : IsPreconnected openStrip :=
  ((convex_Ioo 0 1).prod convex_univ).isPreconnected

theorem mk_mem_openStrip {p : ℝ × ℝ} (hp : p ∈ openStrip) (t : ℝ) :
    (p.1, t) ∈ openStrip :=
  ⟨hp.1, mem_univ t⟩

/-! ### Solutions in a vector space -/

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unique continuation on the plane of pairs. -/
theorem eventually_zero_of_dbar_le_prod {J : ℝ × ℝ → E →L[ℝ] E} {w : ℝ × ℝ → E} {z : ℝ × ℝ}
    {C : ℝ} (hJ : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 J x) (hJ2 : ∀ᶠ x in 𝓝 z, ∀ v, J x (J x v) = -v)
    (hw : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 w x)
    (hle : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ w x (1, 0) + J x (fderiv ℝ w x (0, 1))‖ ≤ C * ‖w x‖)
    (hz : z ∈ closure (interior {x | w x = 0})) : ∀ᶠ x in 𝓝 z, w x = 0 := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  have hev : ∀ {P : ℝ × ℝ → Prop}, (∀ᶠ x in 𝓝 z, P x) → ∀ᶠ q in 𝓝 (e.symm z), P (e q) :=
    fun h => (e.continuous.tendsto' (e.symm z) z (e.apply_symm_apply z)).eventually h
  have h := eventually_zero_of_dbar_le (J := J ∘ e) (w := w ∘ e) (C := C)
    ((hev hJ).mono fun q hq => hq.comp q e.contDiff.contDiffAt) (hev hJ2)
    ((hev hw).mono fun q hq => hq.comp q e.contDiff.contDiffAt)
    ((hev hle).mono fun q hq => by
      rw [e.comp_right_fderiv]
      simpa [he, Complex.equivRealProdCLM_apply] using hq)
    (z := e.symm z) (by
      have h1 := e.toHomeomorph.preimage_closure (interior {x | w x = 0})
      rw [e.toHomeomorph.preimage_interior] at h1
      exact h1.subset (show e (e.symm z) ∈ closure (interior {x | w x = 0}) by simpa using hz))
  refine ((e.symm.continuous.tendsto z).eventually h).mono fun x hx => ?_
  simpa using hx

variable {A : ℝ × E → E →L[ℝ] E} {T : Set E}

/-- For a solution of `∂g/∂s + A (s, g) ∂g/∂t = 0` the zeros of `∂g/∂t` near a point are a
neighbourhood of it if their interior accumulates at it. -/
theorem eventually_snd_fderiv_zero (hA : ContDiffOn ℝ ∞ A (Ioo 0 1 ×ˢ T)) (hT : IsOpen T)
    (hA2 : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ T, ∀ v, A q (A q v) = -v) {g : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hg : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ g p ∧ (p.1, g p) ∈ Ioo (0 : ℝ) 1 ×ˢ T ∧
      fderiv ℝ g p (1, 0) + A (p.1, g p) (fderiv ℝ g p (0, 1)) = 0)
    (hz : z ∈ closure (interior {p | fderiv ℝ g p (0, 1) = 0})) :
    ∀ᶠ p in 𝓝 z, fderiv ℝ g p (0, 1) = 0 := by
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hg
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ T) := isOpen_Ioo.prod hT
  have hg' : ∀ p ∈ U, ContDiffAt ℝ 3 (fun p => (p.1, g p)) p := fun p hp =>
    contDiffAt_fst.prodMk ((hU p hp).1.of_le (WithTop.coe_le_coe.2 le_top))
  have hA' : ∀ p ∈ U, ContDiffAt ℝ 3 A (p.1, g p) := fun p hp =>
    (hA.contDiffAt (hopen.mem_nhds (hU p hp).2.1)).of_le (WithTop.coe_le_coe.2 le_top)
  have hJd : ∀ p ∈ U, ContDiffAt ℝ 3 (fun p => A (p.1, g p)) p := fun p hp =>
    (hA' p hp).comp p (hg' p hp)
  have hd : ∀ e : ℝ × ℝ, ∀ p ∈ U, ContDiffAt ℝ 2 (fun p => fderiv ℝ g p e) p := fun e p hp =>
    (((hU p hp).1.of_le (m := 3) (WithTop.coe_le_coe.2 le_top)).fderiv_right
      (m := 2) le_rfl).clm_apply contDiffAt_const
  set w : ℝ × ℝ → E := fun p => fderiv ℝ g p (0, 1) with hw_def
  have hlin : ∀ p ∈ U, fderiv ℝ w p (1, 0) + A (p.1, g p) (fderiv ℝ w p (0, 1)) =
      -(fderiv ℝ A (p.1, g p) (0, w p) (w p)) := by
    intro p hp
    have h0 : (fun q => fderiv ℝ g q (1, 0) + A (q.1, g q) (fderiv ℝ g q (0, 1))) =ᶠ[𝓝 p]
        fun _ => 0 := mem_of_superset (hUo.mem_nhds hp) fun q hq => (hU q hq).2.2
    have h1 := h0.fderiv_eq (𝕜 := ℝ)
    have hgd : DifferentiableAt ℝ g p := (hU p hp).1.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ => A (q.1, g q))
        ((fderiv ℝ A (p.1, g p)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p))) p :=
      ((hA' p hp).differentiableAt (by simp)).hasFDerivAt.comp p
        (hasFDerivAt_fst.prodMk hgd.hasFDerivAt)
    have h2 := ((hd (1, 0) p hp).differentiableAt two_ne_zero).hasFDerivAt.fun_add
      (hcomp.clm_apply ((hd (0, 1) p hp).differentiableAt two_ne_zero).hasFDerivAt)
    rw [h2.fderiv, (hasFDerivAt_const (0 : E) p).fderiv] at h1
    have h3 := DFunLike.congr_fun h1 ((0, 1) : ℝ × ℝ)
    have hsymm : fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) p (0, 1) = fderiv ℝ w p (1, 0) := by
      have hdd : DifferentiableAt ℝ (fderiv ℝ g) p :=
        (((hU p hp).1.of_le (m := 3) (WithTop.coe_le_coe.2 le_top)).fderiv_right
          (m := 2) le_rfl).differentiableAt two_ne_zero
      rw [hw_def, fderiv_clm_apply hdd (differentiableAt_const _),
        fderiv_clm_apply hdd (differentiableAt_const _)]
      simpa using (((hU p hp).1.of_le (m := 3) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
        (by norm_num)).eq (0, 1) (1, 0)
    rw [← hsymm]
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', zero_apply] at h3
    rw [eq_neg_iff_add_eq_zero, ← h3]
    simp only [hw_def]
    abel
  refine eventually_zero_of_dbar_le_prod (J := fun p => A (p.1, g p))
    (C := (‖fderiv ℝ A (z.1, g z)‖ + 1) * (‖w z‖ + 1))
    (mem_of_superset (hUo.mem_nhds hzU) fun p hp =>
      ContDiffAt.of_le (m := 2) (hJd p hp) (by norm_num))
    (mem_of_superset (hUo.mem_nhds hzU) fun p hp => hA2 _ (hU p hp).2.1)
    (mem_of_superset (hUo.mem_nhds hzU) fun p hp => hd _ p hp) ?_ hz
  have hb1 : ∀ᶠ p in 𝓝 z, ‖fderiv ℝ A (p.1, g p)‖ ≤ ‖fderiv ℝ A (z.1, g z)‖ + 1 :=
    (((ContinuousAt.comp (f := fun p => (p.1, g p))
      ((hA' z hzU).fderiv_right (m := 2) le_rfl).continuousAt
          (hg' z hzU).continuousAt)).norm.eventually_lt
        continuousAt_const
        (lt_add_one _)).mono fun p hp => hp.le
  have hb2 : ∀ᶠ p in 𝓝 z, ‖w p‖ ≤ ‖w z‖ + 1 :=
    ((hd (0, 1) z hzU).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)).mono fun p hp => hp.le
  filter_upwards [hb1, hb2, hUo.mem_nhds hzU] with p h1 h2 hp
  rw [hlin p hp, norm_neg]
  refine ((fderiv ℝ A (p.1, g p) (0, w p)).le_opNorm (w p)).trans ?_
  refine mul_le_mul_of_nonneg_right (((fderiv ℝ A (p.1, g p)).le_opNorm _).trans
    (mul_le_mul h1 ?_ (norm_nonneg _) (by positivity))) (norm_nonneg _)
  simpa [Prod.norm_def] using h2

/-- Two solutions of `∂g/∂s + A (s, g) ∂g/∂t = 0` agree near a point if the interior of the set
where they agree accumulates at it. -/
theorem eventually_eq_of_solutions (hA : ContDiffOn ℝ ∞ A (Ioo 0 1 ×ˢ T)) (hT : IsOpen T)
    (hA2 : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ T, ∀ v, A q (A q v) = -v) {g₁ g₂ : ℝ × ℝ → E} {z : ℝ × ℝ}
    (h₁ : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ g₁ p ∧ (p.1, g₁ p) ∈ Ioo (0 : ℝ) 1 ×ˢ T ∧
      fderiv ℝ g₁ p (1, 0) + A (p.1, g₁ p) (fderiv ℝ g₁ p (0, 1)) = 0)
    (h₂ : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ g₂ p ∧ (p.1, g₂ p) ∈ Ioo (0 : ℝ) 1 ×ˢ T ∧
      fderiv ℝ g₂ p (1, 0) + A (p.1, g₂ p) (fderiv ℝ g₂ p (0, 1)) = 0)
    (heq : g₁ z = g₂ z) (hz : z ∈ closure (interior {p | g₁ p = g₂ p})) :
    ∀ᶠ p in 𝓝 z, g₁ p = g₂ p := by
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ T) := isOpen_Ioo.prod hT
  obtain ⟨-, hmem, -⟩ := h₁.self_of_nhds
  obtain ⟨K, S, hS, hK⟩ :=
    ((hA.contDiffAt (hopen.mem_nhds hmem)).of_le (m := 1)
      (WithTop.coe_le_coe.2 le_top)).exists_lipschitzOnWith
  have hS₁ : ∀ᶠ p in 𝓝 z, (p.1, g₁ p) ∈ S :=
    (continuousAt_fst.prodMk h₁.self_of_nhds.1.continuousAt).eventually hS
  have hS₂ : ∀ᶠ p in 𝓝 z, (p.1, g₂ p) ∈ S :=
    (continuousAt_fst.prodMk h₂.self_of_nhds.1.continuousAt).eventually
      (by rw [heq] at hS; exact hS)
  have hb : ∀ᶠ p in 𝓝 z, ‖fderiv ℝ g₂ p (0, 1)‖ ≤ ‖fderiv ℝ g₂ z (0, 1)‖ + 1 :=
    (((h₂.self_of_nhds.1.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1)
      le_rfl).clm_apply contDiffAt_const).continuousAt.norm.eventually_lt continuousAt_const
        (lt_add_one _) |>.mono fun p hp => hp.le
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  suffices ∀ᶠ p in 𝓝 z, g₁ p - g₂ p = 0 from this.mono fun p hp => sub_eq_zero.1 hp
  refine eventually_zero_of_dbar_le_prod (J := fun p => A (p.1, g₁ p))
    (C := K * (‖fderiv ℝ g₂ z (0, 1)‖ + 1))
    (h₁.mono fun p hp => (((hA.contDiffAt (hopen.mem_nhds hp.2.1)).of_le h2le).comp p
      (contDiffAt_fst.prodMk (hp.1.of_le h2le))))
    (h₁.mono fun p hp => hA2 _ hp.2.1)
    ((h₁.and h₂).mono fun p hp => (hp.1.1.of_le h2le).sub (hp.2.1.of_le h2le)) ?_
    (by simpa [sub_eq_zero] using hz)
  filter_upwards [h₁, h₂, hS₁, hS₂, hb] with p hp₁ hp₂ hp₁S hp₂S hpb
  rw [fderiv_fun_sub (hp₁.1.differentiableAt (by simp)) (hp₂.1.differentiableAt (by simp))]
  have h : (fderiv ℝ g₁ p - fderiv ℝ g₂ p) (1, 0) +
      A (p.1, g₁ p) ((fderiv ℝ g₁ p - fderiv ℝ g₂ p) (0, 1)) =
        -((A (p.1, g₁ p) - A (p.1, g₂ p)) (fderiv ℝ g₂ p (0, 1))) := by
    rw [eq_neg_iff_add_eq_zero]
    calc _ = fderiv ℝ g₁ p (1, 0) + A (p.1, g₁ p) (fderiv ℝ g₁ p (0, 1)) -
          (fderiv ℝ g₂ p (1, 0) + A (p.1, g₂ p) (fderiv ℝ g₂ p (0, 1))) := by
          simp only [sub_apply, map_sub]
          abel
      _ = 0 := by rw [hp₁.2.2, hp₂.2.2, sub_zero]
  rw [h, norm_neg]
  refine ((A (p.1, g₁ p) - A (p.1, g₂ p)).le_opNorm _).trans ?_
  calc ‖A (p.1, g₁ p) - A (p.1, g₂ p)‖ * ‖fderiv ℝ g₂ p (0, 1)‖
      ≤ (K * ‖(p.1, g₁ p) - (p.1, g₂ p)‖) * (‖fderiv ℝ g₂ z (0, 1)‖ + 1) :=
        mul_le_mul (hK.norm_sub_le hp₁S hp₂S) hpb (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, sub_self, norm_zero, Prod.snd_sub]
        rw [max_eq_right (norm_nonneg _)]
        ring

/-- The derivative of `q ↦ (q.1, g q)` composed with a left inverse of it at one point is the
identity there, so the composite is a local diffeomorphism. -/
theorem exists_graph_localInverse {g : ℝ × ℝ → E} {p : ℝ × ℝ} (hg : ContDiffAt ℝ ∞ g p)
    (ht : fderiv ℝ g p (0, 1) ≠ 0) :
    ∃ (r : ℝ × E →L[ℝ] ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      p ∈ e.source ∧ (∀ q, e q = r (q.1, g q)) ∧ DifferentiableAt ℝ e.symm (e p) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × E := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p) with hL
  have hinj : LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] ℝ × E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : fderiv ℝ g p v = 0 := congrArg Prod.snd hv
    have hv' : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [h1]) (by simp)
    rw [hv', map_smul, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact Prod.ext h1 h2
    · exact absurd h2 ht
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨r.toContinuousLinearMap, ?_⟩
  have hd : HasStrictFDerivAt (fun q : ℝ × ℝ => r.toContinuousLinearMap (q.1, g q))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)) p := by
    refine (r.toContinuousLinearMap.hasStrictFDerivAt.comp p
      (hasStrictFDerivAt_fst.prodMk (hg.hasStrictFDerivAt (by simp)))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hr v
  exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source, fun q => rfl,
    hd.to_localInverse.hasFDerivAt.differentiableAt⟩

end Model

/-! ### Solutions in a manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The map `f` of the open strip solves `∂f/∂s + J_s ∂f/∂t = 0`, read in every chart, and tends to
`x` and `y` at its two ends. -/
structure IsOpenStripSolution (J : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q)
    (f : ℝ × ℝ → X) (x y : X) : Prop where
  almostComplex : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f openStrip
  equation : ∀ (x₀ : X), ∀ p ∈ openStrip, f p ∈ (extChartAt 𝓘(ℝ, E) x₀).source →
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (1, 0) +
      coefficients J x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (f p))
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (0, 1)) = 0
  bot : ∀ W ∈ 𝓝 x, ∃ R : ℝ, ∀ p ∈ openStrip, R ≤ -p.2 → f p ∈ W
  top : ∀ W ∈ 𝓝 y, ∃ R : ℝ, ∀ p ∈ openStrip, R ≤ p.2 → f p ∈ W

namespace IsOpenStripSolution

variable {J : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q}
  {f : ℝ × ℝ → X} {x y : X}

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- A solution is continuous at the points of the open strip. -/
theorem continuousAt (h : IsOpenStripSolution J f x y) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    ContinuousAt f p :=
  (h.smooth.contMDiffAt (isOpen_openStrip.mem_nhds hp)).continuousAt

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The derivative in `t` in a chart vanishes exactly when it vanishes in the manifold. -/
theorem fderiv_chart_eq_zero_iff (h : IsOpenStripSolution J f x y) {x₀ : X} {p : ℝ × ℝ}
    (hp : p ∈ openStrip) (hx₀ : f p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (0, 1) = 0 ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) = 0 := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p :=
    (h.smooth.contMDiffAt (isOpen_openStrip.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  rw [← mfderiv_eq_fderiv, ← Function.comp_def (extChartAt 𝓘(ℝ, E) x₀) f, mfderiv_comp p hc hf]
  exact ⟨fun h0 => (isInvertible_mfderiv_extChartAt hx₀).injective (h0.trans (map_zero _).symm),
    fun h0 => (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p)) h0).trans
      (map_zero _)⟩

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- In a chart a solution is, near each point, a solution of the equation of the coefficients. -/
theorem eventually_chart (h : IsOpenStripSolution J f x y) {x₀ : X} {p : ℝ × ℝ}
    (hp : p ∈ openStrip) (hx₀ : f p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ∀ᶠ q in 𝓝 p, q ∈ openStrip ∧ f q ∈ (extChartAt 𝓘(ℝ, E) x₀).source ∧
      ContDiffAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) q ∧
      (q.1, extChartAt 𝓘(ℝ, E) x₀ (f q)) ∈
        Ioo (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target ∧
      fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) q (1, 0) +
        coefficients J x₀ (q.1, extChartAt 𝓘(ℝ, E) x₀ (f q))
          (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) q (0, 1)) = 0 := by
  have hc : ContinuousAt f p := h.continuousAt hp
  filter_upwards [isOpen_openStrip.mem_nhds hp,
    hc.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hx₀)] with q hq hq₀
  refine ⟨hq, hq₀, ?_, ⟨hq.1, (extChartAt 𝓘(ℝ, E) x₀).map_source hq₀⟩, h.equation x₀ q hq hq₀⟩
  exact ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp q
    (h.smooth.contMDiffAt (isOpen_openStrip.mem_nhds hq))).contDiffAt

omit [T2Space X] in
/-- The coefficients are smooth on the open parameter interval. -/
theorem contDiffOn_coefficients_Ioo (h : IsOpenStripSolution J f x y) (x₀ : X) :
    ContDiffOn ℝ ∞ (coefficients J x₀) (Ioo (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
  (contDiffOn_coefficients h.almostComplex.2 x₀).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The coefficients square to `-1`. -/
theorem coefficients_sq_Ioo (h : IsOpenStripSolution J f x y) (x₀ : X) :
    ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target, ∀ v,
      coefficients J x₀ q (coefficients J x₀ q v) = -v := fun q hq v =>
  TorusChart.coefficients_sq (h.almostComplex.1 q.1 (Ioo_subset_Icc_self hq.1)) hq.2 v

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The regular points form an open set. -/
theorem eventually_snd_mfderiv_ne_zero (h : IsOpenStripSolution J f x y) {p : ℝ × ℝ}
    (hp : p ∈ openStrip) (ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0) :
    ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) ≠ 0 := by
  have hch := h.eventually_chart (x₀ := f p) hp (mem_extChartAt_source _)
  have hne : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) (f p) (f q)) p (0, 1) ≠ 0 :=
    (h.fderiv_chart_eq_zero_iff hp (mem_extChartAt_source _)).not.2 ht
  filter_upwards [hch,
    (((hch.self_of_nhds.2.2.1.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right
      (m := 0) le_rfl).clm_apply contDiffAt_const).continuousAt.eventually_ne hne] with q hq hq0
  exact (h.fderiv_chart_eq_zero_iff hq.1 hq.2.1).not.1 hq0

/-- Critical points have empty interior: a solution whose derivative in `t` vanishes on a
non-empty open set is constant. -/
theorem eqOn_of_snd_fderiv_eq_zero (h : IsOpenStripSolution J f x y) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUs : U ⊆ openStrip) (hne : U.Nonempty)
    (h0 : ∀ p ∈ U, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) = 0) :
    EqOn f (fun _ => x) openStrip := by
  set C : Set (ℝ × ℝ) := {p | mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) = 0} with hC
  have hall : openStrip ⊆ interior C := by
    obtain ⟨p₀, hp₀⟩ := hne
    refine isPreconnected_openStrip.subset_of_closure_inter_subset isOpen_interior
      ⟨p₀, hUs hp₀, mem_interior.2 ⟨U, h0, hU, hp₀⟩⟩ ?_
    rintro z ⟨hzc, hz⟩
    have hch := h.eventually_chart (x₀ := f z) hz (mem_extChartAt_source _)
    have hev := eventually_snd_fderiv_zero (h.contDiffOn_coefficients_Ioo (f z))
      (isOpen_extChartAt_target (f z)) (h.coefficients_sq_Ioo (f z))
      (hch.mono fun q hq => hq.2.2) ?_
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hev, hch] with q hq hq'
      exact (h.fderiv_chart_eq_zero_iff hq'.1 hq'.2.1).1 hq
    · obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hch
      refine closure_mono ?_ (hNo.inter_closure ⟨hzN, hzc⟩)
      refine interior_maximal (fun q hq => ?_) (hNo.inter isOpen_interior)
      exact (h.fderiv_chart_eq_zero_iff (hN q hq.1).1 (hN q hq.1).2.1).2
        (show q ∈ C from interior_subset hq.2)
  intro p hp
  have hlc : IsLocallyConstant fun t : ℝ => f (p.1, t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have hpt := mk_mem_openStrip hp t
    have hch := h.eventually_chart (x₀ := f (p.1, t)) hpt (mem_extChartAt_source _)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((Continuous.prodMk continuous_const continuous_id).tendsto t |>.eventually hch)
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun t' ht' => ?_⟩
    set c := extChartAt 𝓘(ℝ, E) (f (p.1, t)) with hc
    have hderiv : ∀ r ∈ ball t ε, HasDerivAt (fun r => c (f (p.1, r))) 0 r := fun r hr => by
      have h1 := (hball r hr).2.2.1.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r p.1).prodMk (hasDerivAt_id r))
      have h2 : fderiv ℝ (fun q => c (f q)) (p.1, r) (0, 1) = 0 :=
        (h.fderiv_chart_eq_zero_iff (hball r hr).1 (hball r hr).2.1).2
          (show (p.1, r) ∈ C from interior_subset (hall (hball r hr).1))
      simp only [id_eq] at h1
      rw [h2] at h1
      exact h1
    have hconst : c (f (p.1, t')) = c (f (p.1, t)) :=
      (convex_ball t ε).is_const_of_fderivWithin_eq_zero
        (fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [fderivWithin_of_isOpen isOpen_ball hr]
          ext
          simp [(hderiv r hr).hasFDerivAt.fderiv])
        ht' (mem_ball_self hε)
    exact c.injOn (hball t' ht').2.1 (mem_extChartAt_source _) hconst
  by_contra hne'
  obtain ⟨N, M, hNo, hMo, hpN, hxM, hd⟩ := t2_separation hne'
  obtain ⟨R, hR⟩ := h.bot M (hMo.mem_nhds hxM)
  have h1 := hR (p.1, -R) (mk_mem_openStrip hp _) (by simp)
  rw [show f (p.1, -R) = f p from hlc.apply_eq_of_preconnectedSpace (-R) p.2] at h1
  exact disjoint_left.1 hd hpN h1

/-- Every non-empty open subset of the strip contains a regular point whose value is neither of
the two limits. -/
theorem exists_regular_mem (h : IsOpenStripSolution J f x y) (hnc : ∃ p ∈ openStrip, f p ≠ x)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUs : U ⊆ openStrip) (hne : U.Nonempty) :
    ∃ p ∈ U, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0 ∧ f p ≠ x ∧ f p ≠ y := by
  obtain ⟨p₀, hp₀, ht₀⟩ : ∃ p ∈ U, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0 := by
    by_contra! hall
    obtain ⟨q, hq, hqx⟩ := hnc
    exact hqx (h.eqOn_of_snd_fderiv_eq_zero hU hUs hne hall hq)
  have hconst : ∀ a : X, ∀ p ∈ openStrip, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0 →
      ¬∀ᶠ q in 𝓝 p, f q = a := by
    intro a p hp ht he
    refine (h.fderiv_chart_eq_zero_iff hp (mem_extChartAt_source (f p))).not.2 ht ?_
    have he' : (fun q => extChartAt 𝓘(ℝ, E) (f p) (f q)) =ᶠ[𝓝 p]
        fun _ => extChartAt 𝓘(ℝ, E) (f p) a := he.mono fun q hq => congrArg _ hq
    rw [he'.fderiv_eq, (hasFDerivAt_const _ p).fderiv]
    rfl
  have hcont : ∀ p ∈ openStrip, ContinuousAt f p := fun p hp => h.continuousAt hp
  by_contra! hall
  have h0 := hUs hp₀
  refine hconst y p₀ h0 ht₀ ?_
  by_cases hx : f p₀ = x
  · obtain ⟨q, hq, hqx⟩ : ∃ q, (q ∈ U ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) ≠ 0) ∧
        f q ≠ x := by
      by_contra! hall'
      exact hconst x p₀ h0 ht₀ ((hU.eventually_mem hp₀).and
        (h.eventually_snd_mfderiv_ne_zero h0 ht₀) |>.mono hall')
    exact absurd (((hU.eventually_mem hq.1).and ((h.eventually_snd_mfderiv_ne_zero (hUs hq.1)
      hq.2).and ((hcont q (hUs hq.1)).eventually_ne hqx))).mono fun r hr =>
        hall r hr.1 hr.2.1 hr.2.2) (hconst y q (hUs hq.1) hq.2)
  · exact ((hU.eventually_mem hp₀).and ((h.eventually_snd_mfderiv_ne_zero h0 ht₀).and
      ((hcont p₀ h0).eventually_ne hx))).mono fun r hr => hall r hr.1 hr.2.1 hr.2.2

omit [FiniteDimensional ℝ E] in
/-- The points sent near a value other than the limits lie in a bounded part of the strip. -/
theorem exists_bound (h : IsOpenStripSolution J f x y) {a : X} (hx : a ≠ x) (hy : a ≠ y) :
    ∃ N ∈ 𝓝 a, ∃ R : ℝ, ∀ p ∈ openStrip, f p ∈ N → |p.2| ≤ R := by
  obtain ⟨N₁, M₁, hN₁, hM₁, haN₁, hxM₁, hd₁⟩ := t2_separation hx
  obtain ⟨N₂, M₂, hN₂, hM₂, haN₂, hyM₂, hd₂⟩ := t2_separation hy
  obtain ⟨R₁, hR₁⟩ := h.bot M₁ (hM₁.mem_nhds hxM₁)
  obtain ⟨R₂, hR₂⟩ := h.top M₂ (hM₂.mem_nhds hyM₂)
  refine ⟨N₁ ∩ N₂, inter_mem (hN₁.mem_nhds haN₁) (hN₂.mem_nhds haN₂), max R₁ R₂,
    fun p hp hpN => abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra! hlt
    exact disjoint_left.1 hd₁ hpN.1 (hR₁ p hp (by linarith [le_max_left R₁ R₂]))
  · by_contra! hlt
    exact disjoint_left.1 hd₂ hpN.2 (hR₂ p hp (by linarith [le_max_right R₁ R₂]))

/-- A solution equal on a non-empty open set to its translate by `c ≠ 0` is constant. -/
theorem eqOn_of_shift_eq (h : IsOpenStripSolution J f x y) {c : ℝ} (hc : c ≠ 0) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUs : U ⊆ openStrip) (hne : U.Nonempty)
    (heq : ∀ p ∈ U, f (p.1, p.2 + c) = f p) : EqOn f (fun _ => x) openStrip := by
  set D : Set (ℝ × ℝ) := {p | f (p.1, p.2 + c) = f p} with hD
  have hcont : ∀ p ∈ openStrip, ContinuousAt f p := fun p hp => h.continuousAt hp
  have hshift : ∀ z : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 + c))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := fun z =>
    (hasFDerivAt_fst.prodMk ((hasFDerivAt_snd (p := z)).add_const c)).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hall : openStrip ⊆ interior D := by
    obtain ⟨p₀, hp₀⟩ := hne
    refine isPreconnected_openStrip.subset_of_closure_inter_subset isOpen_interior
      ⟨p₀, hUs hp₀, mem_interior.2 ⟨U, heq, hU, hp₀⟩⟩ ?_
    rintro z ⟨hzc, hz⟩
    have hzc' := mk_mem_openStrip hz (z.2 + c)
    have hfz : f (z.1, z.2 + c) = f z := by
      by_contra hne'
      obtain ⟨N, M, hN, hM, h1, h2, hd⟩ := t2_separation hne'
      obtain ⟨q, hq, hqD⟩ := mem_closure_iff_nhds.1 hzc _ (inter_mem
        (((hcont _ hzc').comp_of_eq (hshift z).continuousAt rfl).preimage_mem_nhds
          (hN.mem_nhds h1))
        ((hcont z hz).preimage_mem_nhds (hM.mem_nhds h2)))
      have hqD' : f (q.1, q.2 + c) = f q := interior_subset (s := D) hqD
      exact disjoint_left.1 hd hq.1 (show f (q.1, q.2 + c) ∈ M from hqD' ▸ hq.2)
    have h1 := h.eventually_chart (x₀ := f z) hz (mem_extChartAt_source _)
    have h2 := ((hshift z).continuousAt.eventually (h.eventually_chart (x₀ := f z) hzc'
      (by rw [hfz]; exact mem_extChartAt_source _)))
    set g := fun q => extChartAt 𝓘(ℝ, E) (f z) (f q) with hg
    have hev := eventually_eq_of_solutions (h.contDiffOn_coefficients_Ioo (f z))
      (isOpen_extChartAt_target (f z)) (h.coefficients_sq_Ioo (f z))
      (g₁ := g) (g₂ := fun q => g (q.1, q.2 + c))
      (h1.mono fun q hq => hq.2.2) (h2.mono fun q hq => ?_) (by simp [hg, hfz])
      (closure_mono (interior_mono fun q hq => congrArg (extChartAt 𝓘(ℝ, E) (f z))
        (show f (q.1, q.2 + c) = f q from hq).symm) hzc)
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hev, h1, h2] with q hq hq1 hq2
      exact ((extChartAt 𝓘(ℝ, E) (f z)).injOn hq2.2.1 hq1.2.1 hq.symm)
    · obtain ⟨-, -, hd, hm, he⟩ := hq
      refine ⟨ContDiffAt.comp (g := g) q hd
        (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const)), hm, ?_⟩
      have hd' : HasFDerivAt (fun q => g (q.1, q.2 + c)) _ q :=
        HasFDerivAt.comp (g := g) q (hd.differentiableAt (by simp)).hasFDerivAt (hshift q)
      rw [hd'.fderiv]
      simpa [hg] using he
  intro p hp
  have hn : ∀ n : ℕ, f (p.1, p.2 + n * c) = f p ∧ f (p.1, p.2 - n * c) = f p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · have h1 : f (p.1, p.2 + n * c + c) = f (p.1, p.2 + n * c) :=
          interior_subset (s := D) (hall (mk_mem_openStrip hp (p.2 + n * c)))
        rw [show p.2 + ((n + 1 : ℕ) : ℝ) * c = p.2 + n * c + c by push_cast; ring, h1, ih.1]
      · have h1 : f (p.1, p.2 - n * c - c + c) = f (p.1, p.2 - n * c - c) :=
          interior_subset (s := D) (hall (mk_mem_openStrip hp (p.2 - n * c - c)))
        rw [show p.2 - ((n + 1 : ℕ) : ℝ) * c = p.2 - n * c - c by push_cast; ring, ← h1,
          sub_add_cancel, ih.2]
  by_contra hne'
  obtain ⟨N, M, hN, hM, h1, h2, hd⟩ := t2_separation hne'
  obtain ⟨R, hR⟩ := h.bot M (hM.mem_nhds h2)
  obtain ⟨n, hn'⟩ := exists_nat_gt ((|R| + |p.2|) / |c|)
  rw [div_lt_iff₀ (abs_pos.2 hc)] at hn'
  have h3 := le_abs_self R
  have h4 := abs_le.1 (le_refl |p.2|)
  rcases le_total 0 c with hc' | hc'
  · rw [abs_of_nonneg hc'] at hn'
    have := hR (p.1, p.2 - n * c) (mk_mem_openStrip hp _)
      (show R ≤ -(p.2 - n * c) by linarith [h4.1, h4.2])
    rw [(hn n).2] at this
    exact disjoint_left.1 hd h1 this
  · rw [abs_of_nonpos hc'] at hn'
    have := hR (p.1, p.2 + n * c) (mk_mem_openStrip hp _)
      (show R ≤ -(p.2 + n * c) by linarith [h4.1, h4.2])
    rw [(hn n).1] at this
    exact disjoint_left.1 hd h1 this

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The values at critical points are rare: near a point where the graph map `e` is a local
diffeomorphism, the points whose value is taken at a critical point of the same line form a set
without interior. -/
theorem interior_critical_repeats_eq_empty (h : IsOpenStripSolution J f x y) {x₀ : X}
    {r : ℝ × E →L[ℝ] ℝ × ℝ} {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (he : ∀ q, e q = r (q.1, extChartAt 𝓘(ℝ, E) x₀ (f q))) :
    interior {p | p ∈ e.source ∧ f p ∈ (extChartAt 𝓘(ℝ, E) x₀).source ∧ ∃ q ∈ openStrip,
      q.1 = p.1 ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) = 0 ∧ f q = f p} = ∅ := by
  set c := extChartAt 𝓘(ℝ, E) x₀ with hc
  set B := {p | p ∈ e.source ∧ f p ∈ c.source ∧ ∃ q ∈ openStrip,
      q.1 = p.1 ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) = 0 ∧ f q = f p} with hB
  set Z : Set (ℝ × ℝ) := {q | q ∈ openStrip ∧ f q ∈ c.source ∧
      fderiv ℝ (fun q => c (f q)) q (0, 1) = 0} with hZ
  set F : ℝ × ℝ → ℝ × ℝ := fun q => r (q.1, c (f q)) with hF
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hnull : volume (F '' Z) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun q =>
      r.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (fun q => c (f q)) q))) ?_ ?_
    · intro q hq
      exact (r.hasFDerivAt.comp q (hasFDerivAt_fst.prodMk
        ((h.eventually_chart hq.1 hq.2.1).self_of_nhds.2.2.1.differentiableAt
          (by simp)).hasFDerivAt)).hasFDerivWithinAt
    · intro q hq
      rw [ContinuousLinearMap.det]
      by_contra hdet
      have h0 := (LinearMap.isUnit_iff_ker_eq_bot _).1
        (LinearMap.isUnit_iff_isUnit_det _ |>.2 (isUnit_iff_ne_zero.2 hdet))
      have : ((0, 1) : ℝ × ℝ) = 0 := LinearMap.ker_eq_bot'.1 h0 _ (by
        show r (0, fderiv ℝ (fun q => c (f q)) q (0, 1)) = 0
        rw [hq.2.2]
        exact map_zero r)
      simp at this
  have hsub : e '' interior B ⊆ F '' Z := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, hpc, q, hq, hq1, hq0, hqf⟩ := interior_subset hp
    refine ⟨q, ⟨hq, hqf ▸ hpc, (h.fderiv_chart_eq_zero_iff hq (hqf ▸ hpc)).2 hq0⟩, ?_⟩
    rw [he p]
    simp only [hF, hq1, hqf]
  have hopen : IsOpen (e '' interior B) :=
    e.isOpen_image_of_subset_source isOpen_interior fun p hp => (interior_subset hp).1
  have hempty := (hopen.measure_eq_zero_iff (μ := volume)).1 (measure_mono_null hsub hnull)
  exact image_eq_empty.1 hempty

/-- On a set where every value is taken again at the points of a compact set on which the graph is
injective, the repeating point depends differentiably on the point and is a translate of it. -/
theorem exists_shift_of_repeats (h : IsOpenStripSolution J f x y)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ openStrip) (hreg : ∀ q ∈ K, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) ≠ 0)
    (hinj : ∀ q ∈ K, ∀ q' ∈ K, q.1 = q'.1 → f q = f q' → q = q') {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hVs : V ⊆ openStrip) (hne : V.Nonempty)
    (hrep : ∀ p ∈ V, ∃ q ∈ K, q.1 = p.1 ∧ f q = f p ∧ q ≠ p) :
    ∃ (c : ℝ) (U : Set (ℝ × ℝ)), c ≠ 0 ∧ IsOpen U ∧ U ⊆ openStrip ∧ U.Nonempty ∧
      ∀ p ∈ U, f (p.1, p.2 + c) = f p := by
  choose! Q hQK hQ1 hQf hQne using hrep
  have hcont : ∀ p ∈ openStrip, ContinuousAt f p := fun p hp => h.continuousAt hp
  have hQc : ∀ p ∈ V, ContinuousAt Q p := by
    intro p hp
    have hmem : ∀ᶠ p' in 𝓝 p, Q p' ∈ K := (hV.eventually_mem hp).mono hQK
    refine hK.tendsto_nhds_of_unique_mapClusterPt hmem fun q hq hcl => ?_
    have h1 : q.1 = p.1 := by
      have hclf : MapClusterPt q.1 (𝓝 p) (Prod.fst ∘ Q) :=
        hcl.continuousAt_comp continuousAt_fst
      have : Tendsto (Prod.fst ∘ Q) (𝓝 p) (𝓝 p.1) :=
        (continuous_fst.tendsto p).congr' ((hV.eventually_mem hp).mono fun p' hp' =>
          (hQ1 p' hp').symm)
      exact eq_of_nhds_neBot (hclf.neBot.mono (inf_le_inf_left _ this))
    have h2 : f q = f p := by
      have hclf : MapClusterPt (f q) (𝓝 p) (f ∘ Q) := hcl.continuousAt_comp (hcont q (hKs hq))
      have : Tendsto (f ∘ Q) (𝓝 p) (𝓝 (f p)) :=
        (hcont p (hVs hp)).tendsto.congr' ((hV.eventually_mem hp).mono fun p' hp' =>
          (hQf p' hp').symm)
      exact eq_of_nhds_neBot (hclf.neBot.mono (inf_le_inf_left _ this))
    exact hinj q hq (Q p) (hQK p hp) (h1.trans (hQ1 p hp).symm) (h2.trans (hQf p hp).symm)
  have hder : ∀ p ∈ V,
      HasFDerivAt (fun p => (Q p).2 - p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    intro p hp
    have hq := hKs (hQK p hp)
    set c := extChartAt 𝓘(ℝ, E) (f p) with hc
    have hpc : f p ∈ c.source := mem_extChartAt_source _
    have hqc : f (Q p) ∈ c.source := (hQf p hp).symm ▸ hpc
    set g : ℝ × ℝ → E := fun q => c (f q) with hg
    have hchp := (h.eventually_chart (hVs hp) hpc).self_of_nhds
    have hchq := (h.eventually_chart hq hqc).self_of_nhds
    have ht : fderiv ℝ g (Q p) (0, 1) ≠ 0 :=
      (h.fderiv_chart_eq_zero_iff hq hqc).not.2 (hreg _ (hQK p hp))
    obtain ⟨r, e, hes, he, hed⟩ := exists_graph_localInverse hchq.2.2.1 ht
    have hval : ∀ᶠ p' in 𝓝 p, Q p' = e.symm (r (p'.1, g p')) := by
      filter_upwards [(hQc p hp).eventually (e.open_source.eventually_mem hes),
        hV.eventually_mem hp] with p' hp' hpV
      conv_lhs => rw [← e.left_inv hp', he]
      simp only [hg, hc, hQ1 p' hpV, hQf p' hpV]
    have hdg : DifferentiableAt ℝ g p := hchp.2.2.1.differentiableAt (by simp)
    have heQ : r (p.1, g p) = e (Q p) := by
      rw [he]
      simp only [hg, hc, hQ1 p hp, hQf p hp]
    have hQd : DifferentiableAt ℝ Q p := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hval
      exact (heQ ▸ hed).comp p (r.differentiableAt.comp p (differentiableAt_fst.prodMk hdg))
    set D := fderiv ℝ Q p with hD
    have hD1 : ∀ v, (D v).1 = v.1 := fun v => by
      have h1 := (hasFDerivAt_fst.comp p hQd.hasFDerivAt).congr_of_eventuallyEq
        (f₁ := Prod.fst) ((hV.eventually_mem hp).mono fun p' hp' => (hQ1 p' hp').symm)
      exact (DFunLike.congr_fun (h1.unique hasFDerivAt_fst) v)
    have hDg : ∀ v, fderiv ℝ g (Q p) (D v) = fderiv ℝ g p v := fun v => by
      have h1 := ((hchq.2.2.1.differentiableAt (by simp)).hasFDerivAt.comp p
        hQd.hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
        ((hV.eventually_mem hp).mono fun p' hp' => by simp [hg, hc, hQf p' hp'])
      exact (DFunLike.congr_fun (h1.unique hdg.hasFDerivAt) v)
    have hsplit : ∀ v : ℝ × ℝ, fderiv ℝ g (Q p) v =
        v.1 • fderiv ℝ g (Q p) (1, 0) + v.2 • fderiv ℝ g (Q p) (0, 1) := fun v => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    set a := fderiv ℝ g (Q p) (0, 1) with ha
    set A := coefficients J (f p) (p.1, g p) with hA
    have hA2 : A (A a) = -a := h.coefficients_sq_Ioo (f p) _ hchp.2.2.2.1 a
    have he1 : fderiv ℝ g p (1, 0) = -A (fderiv ℝ g p (0, 1)) :=
      eq_neg_of_add_eq_zero_left hchp.2.2.2.2
    have he2 : fderiv ℝ g (Q p) (1, 0) = -A a := by
      have := eq_neg_of_add_eq_zero_left hchq.2.2.2.2
      simpa [hg, hc, hA, ha, hQ1 p hp, hQf p hp] using this
    set σ := (D (1, 0)).2
    set ρ := (D (0, 1)).2
    have h01 : fderiv ℝ g p (0, 1) = ρ • a := by
      rw [← hDg, hsplit, hD1]
      simp [ρ, ha]
    have h10 : σ • a + (ρ - 1) • A a = 0 := by
      have := hDg (1, 0)
      rw [hsplit, hD1, he2, he1, h01, map_smul] at this
      simp only [one_smul] at this
      rw [sub_smul, one_smul]
      linear_combination (norm := module) this
    have hsq : (σ ^ 2 + (ρ - 1) ^ 2) • a = 0 := by
      have := congrArg A h10
      rw [map_add, map_smul, map_smul, hA2, map_zero] at this
      linear_combination (norm := module) σ • h10 - (ρ - 1) • this
    have hσρ : σ = 0 ∧ ρ = 1 := by
      rcases smul_eq_zero.1 hsq with h' | h'
      · constructor <;> nlinarith [sq_nonneg σ, sq_nonneg (ρ - 1)]
      · exact absurd h' ht
    refine ((hasFDerivAt_snd.comp p hQd.hasFDerivAt).fun_sub hasFDerivAt_snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    show (D v).2 - v.2 = 0
    rw [hv, map_add, map_smul, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [show (D (1, 0)).2 = σ from rfl, show (D (0, 1)).2 = ρ from rfl, hσρ.1, hσρ.2]
    ring
  obtain ⟨p₁, hp₁⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV p₁ hp₁
  refine ⟨(Q p₁).2 - p₁.2, ball p₁ ε, fun h0 => hQne p₁ hp₁ ?_, isOpen_ball, hball.trans hVs,
    ⟨p₁, mem_ball_self hε⟩, fun p hp => ?_⟩
  · exact Prod.ext (hQ1 p₁ hp₁) (sub_eq_zero.1 h0)
  · have hconst : (Q p).2 - p.2 = (Q p₁).2 - p₁.2 :=
      (convex_ball p₁ ε).is_const_of_fderivWithin_eq_zero
        (fun r hr => (hder r (hball hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [fderivWithin_of_isOpen isOpen_ball hr, (hder r (hball hr)).fderiv])
        hp (mem_ball_self hε)
    have : (p.1, p.2 + ((Q p₁).2 - p₁.2)) = Q p :=
      Prod.ext (hQ1 p (hball hp)).symm (show p.2 + _ = (Q p).2 by linarith)
    rw [this, hQf p (hball hp)]

/-- Every non-empty open subset of the strip contains an injective point. -/
theorem exists_injective_mem (h : IsOpenStripSolution J f x y) (hnc : ∃ p ∈ openStrip, f p ≠ x)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hWs : W ⊆ openStrip) (hne : W.Nonempty) :
    ∃ p ∈ W, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0 ∧ f p ≠ x ∧ f p ≠ y ∧
      ∀ t, f (p.1, t) = f p → t = p.2 := by
  obtain ⟨p₀, hp₀, ht₀, hx₀, hy₀⟩ := h.exists_regular_mem hnc hW hWs hne
  have h0 := hWs hp₀
  have hcont : ∀ p ∈ openStrip, ContinuousAt f p := fun p hp => h.continuousAt hp
  obtain ⟨N, hN, R, hR⟩ := h.exists_bound hx₀ hy₀
  set c := extChartAt 𝓘(ℝ, E) (f p₀) with hc
  have hch := h.eventually_chart h0 (mem_extChartAt_source (f p₀))
  obtain ⟨r, e, hes, he, -⟩ := exists_graph_localInverse hch.self_of_nhds.2.2.1
    ((h.fderiv_chart_eq_zero_iff h0 (mem_extChartAt_source _)).not.2 ht₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_source.eventually_mem hes).and ((hW.eventually_mem hp₀).and
      (((hcont p₀ h0).eventually hN).and ((h.eventually_snd_mfderiv_ne_zero h0 ht₀).and
        (((hcont p₀ h0).eventually_ne hx₀).and (((hcont p₀ h0).eventually_ne hy₀).and hch))))))
  set B := closedBall p₀ (δ / 2) with hB
  have hBb : B ⊆ ball p₀ δ := closedBall_subset_ball (half_lt_self hδ)
  have hBs : B ⊆ openStrip := fun p hp => hWs (hball p (hBb hp)).2.1
  have hs : ∀ q : ℝ × ℝ, q.1 ∈ Icc (p₀.1 - δ / 2) (p₀.1 + δ / 2) → q ∈ openStrip :=
    fun q hq => mk_mem_openStrip (p := (q.1, p₀.2)) (hBs (mem_closedBall.2 (by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _), abs_le]
      constructor <;> linarith [hq.1, hq.2]))) q.2
  set L := Icc (p₀.1 - δ / 2) (p₀.1 + δ / 2) ×ˢ Icc (-R) R with hL
  have hLc : IsCompact L := isCompact_Icc.prod isCompact_Icc
  have hLs : L ⊆ openStrip := fun q hq => hs q hq.1
  have hmemL : ∀ p ∈ B, ∀ q : ℝ × ℝ, q ∈ openStrip → q.1 = p.1 → f q = f p → q ∈ L := by
    intro p hp q hq h1 h2
    refine ⟨?_, abs_le.1 (hR q hq (h2 ▸ (hball p (hBb hp)).2.2.1))⟩
    have := (le_max_left _ _).trans (mem_closedBall.1 hp)
    rw [Real.dist_eq, abs_le] at this
    rw [h1]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- the values repeated at critical points
  have hcrit : interior {p | p ∈ B ∧ ∃ q ∈ L,
      q.1 = p.1 ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) = 0 ∧ f q = f p} = ∅ := by
    refine subset_empty_iff.1 (Subset.trans (interior_mono ?_)
      (h.interior_critical_repeats_eq_empty (x₀ := f p₀) he).subset)
    rintro p ⟨hp, q, hq, hq'⟩
    obtain ⟨hps, -, -, -, -, -, -, hpc, -⟩ := hball p (hBb hp)
    exact ⟨hps, hpc, q, hLs hq, hq'⟩
  have hclosed : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ openStrip →
      IsClosed {p | p ∈ B ∧ ∃ q ∈ K, q.1 = p.1 ∧ f q = f p} := by
    intro K hK hKs
    have hcl : IsClosed {a ∈ B ×ˢ K | a.2.1 = a.1.1 ∧ f a.2 = f a.1} := by
      have hBK : IsClosed (B ×ˢ K) := isClosed_closedBall.prod hK.isClosed
      have h1 : ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.2.1, f a.2), (a.1.1, f a.1)))
          (B ×ˢ K) := fun a ha =>
        ((continuous_fst.continuousAt.comp continuous_snd.continuousAt).prodMk
          ((hcont _ (hKs ha.2)).comp continuous_snd.continuousAt)).prodMk
          ((continuous_fst.continuousAt.comp continuous_fst.continuousAt).prodMk
            ((hcont _ (hBs ha.1)).comp continuous_fst.continuousAt)) |>.continuousWithinAt
      rw [show {a ∈ B ×ˢ K | a.2.1 = a.1.1 ∧ f a.2 = f a.1} = B ×ˢ K ∩
          (fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.2.1, f a.2), (a.1.1, f a.1))) ⁻¹' diagonal (ℝ × X) from
        Set.ext fun a => and_congr_right fun _ => (Prod.ext_iff (x := (a.2.1, f a.2))
          (y := (a.1.1, f a.1))).symm]
      exact h1.preimage_isClosed_of_isClosed hBK isClosed_diagonal
    have hcpt := (((isCompact_closedBall p₀ (δ / 2)).prod hK).of_isClosed_subset hcl
      fun a ha => ha.1).image continuous_fst
    refine (congrArg IsClosed (Set.ext fun p => ⟨?_, ?_⟩)).mpr hcpt.isClosed
    · rintro ⟨hp, q, hq, hq'⟩
      exact ⟨(p, q), ⟨⟨hp, hq⟩, hq'⟩, rfl⟩
    · rintro ⟨⟨p', q⟩, ⟨⟨hp, hq⟩, hq'⟩, rfl⟩
      exact ⟨hp, q, hq, hq'⟩
  set Crit := {q ∈ L | mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) = 0} with hCrit
  have hCritc : IsCompact Crit := by
    refine hLc.of_isClosed_subset ?_ (fun q hq => hq.1)
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq
    by_cases hqL : q ∈ L
    · exact mem_of_superset (h.eventually_snd_mfderiv_ne_zero (hLs hqL) fun h0 => hq ⟨hqL, h0⟩)
        fun q' hq' h' => hq' h'.2
    · exact mem_of_superset (hLc.isClosed.isOpen_compl.mem_nhds hqL) fun q' hq' h' => hq' h'.1
  set Bad := {p | p ∈ B ∧ ∃ q ∈ Crit, q.1 = p.1 ∧ f q = f p} with hBad
  have hBadI : interior Bad = ∅ := by
    refine subset_empty_iff.1 (Subset.trans (interior_mono ?_) hcrit.subset)
    rintro p ⟨hp, q, ⟨hq, hq0⟩, hq1, hqf⟩
    exact ⟨hp, q, hq, hq1, hq0, hqf⟩
  obtain ⟨p₁, hp₁b, hp₁⟩ : (ball p₀ (δ / 2) \ Bad).Nonempty := by
    refine sdiff_nonempty.2 fun hsub => ?_
    have := interior_maximal hsub isOpen_ball (mem_ball_self (half_pos hδ))
    rw [hBadI] at this
    exact this
  set B₁ := ball p₀ (δ / 2) \ Bad
  have hB₁o : IsOpen B₁ := isOpen_ball.sdiff (hclosed Crit hCritc fun q hq => hLs hq.1)
  by_contra! hall
  -- every value is repeated at a regular point outside the chart of the local diffeomorphism
  have hrep : ∀ p ∈ B₁, ∃ q ∈ openStrip, q.1 = p.1 ∧ f q = f p ∧ q ∉ e.source ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) ≠ 0 := by
    intro p hp
    have hpB : p ∈ B := ball_subset_closedBall hp.1
    obtain ⟨hps, hpW, -, hpt, hpx, hpy, -, hpc, -⟩ := hball p (hBb hpB)
    obtain ⟨t, htf, htne⟩ := hall p hpW hpt hpx hpy
    have hq : (p.1, t) ∈ openStrip := mk_mem_openStrip (hBs hpB) t
    refine ⟨(p.1, t), hq, rfl, htf, fun hqs => htne ?_, fun h0 => hp.2 ?_⟩
    · exact congrArg Prod.snd (e.injOn hqs hps (by rw [he, he, htf]))
    · exact ⟨hpB, (p.1, t), ⟨hmemL p hpB _ hq rfl htf, h0⟩, rfl, htf⟩
  set G := {q ∈ openStrip | mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q (0, 1) ≠ 0} with hG
  have hnb : ∀ q ∈ G, ∃ K ∈ 𝓝 q, IsCompact K ∧ K ⊆ G ∧
      ∀ a ∈ K, ∀ b ∈ K, a.1 = b.1 → f a = f b → a = b := by
    rintro q ⟨hq, hqt⟩
    obtain ⟨r', e', hes', he', -⟩ := exists_graph_localInverse
      (h.eventually_chart hq (mem_extChartAt_source (f q))).self_of_nhds.2.2.1
      ((h.fderiv_chart_eq_zero_iff hq (mem_extChartAt_source _)).not.2 hqt)
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
      ((e'.open_source.eventually_mem hes').and ((isOpen_openStrip.eventually_mem hq).and
        (h.eventually_snd_mfderiv_ne_zero hq hqt)))
    have hsub : closedBall q (ε / 2) ⊆ ball q ε := closedBall_subset_ball (half_lt_self hε)
    refine ⟨closedBall q (ε / 2), closedBall_mem_nhds q (half_pos hε), isCompact_closedBall _ _,
      fun a ha => (hεb a (hsub ha)).2, fun a ha b hb h1 h2 => ?_⟩
    exact e'.injOn (hεb a (hsub ha)).1 (hεb b (hsub hb)).1 (by rw [he', he', h1, h2])
  choose! K hKn hKc hKG hKi using hnb
  obtain ⟨T, hTG, hTc, hTcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := G) fun q hq => mem_nhdsWithin_of_mem_nhds (hKn q hq)
  have : Countable T := hTc.to_subtype
  let A : Option T → Set (ℝ × ℝ) := fun i => i.elim B₁ᶜ fun q =>
    {p | p ∈ B ∧ ∃ q' ∈ K q ∩ e.sourceᶜ, q'.1 = p.1 ∧ f q' = f p}
  have hAc : ∀ i, IsClosed (A i) := by
    rintro (_ | q)
    · exact hB₁o.isClosed_compl
    · exact hclosed _ ((hKc q (hTG q.2)).inter_right e.open_source.isClosed_compl)
        fun a ha => (hKG q (hTG q.2) ha.1).1
  have hAU : ⋃ i, A i = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ B₁
    · obtain ⟨q, hq, h1, h2, hqe, hqt⟩ := hrep p hp
      obtain ⟨q₀, hq₀, hqK⟩ := mem_iUnion₂.1 (hTcov ⟨hq, hqt⟩)
      exact mem_iUnion.2 ⟨some ⟨q₀, hq₀⟩, ball_subset_closedBall hp.1, q, ⟨hqK, hqe⟩, h1, h2⟩
    · exact mem_iUnion.2 ⟨none, hp⟩
  obtain ⟨p₂, hp₂B, hp₂⟩ := (dense_iUnion_interior_of_closed hAc hAU).inter_open_nonempty B₁ hB₁o
    ⟨p₁, hp₁b, hp₁⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp₂
  obtain _ | q := i
  · exact (interior_subset (s := B₁ᶜ) hi) hp₂B
  have hqG := hTG q.2
  obtain ⟨c', U, hc', hUo, hUs, hUne, hUf⟩ := h.exists_shift_of_repeats
    (K := K q ∩ e.sourceᶜ) ((hKc q hqG).inter_right e.open_source.isClosed_compl)
    (fun a ha => (hKG q hqG ha.1).1) (fun a ha => (hKG q hqG ha.1).2)
    (fun a ha b hb => hKi q hqG a ha.1 b hb.1) (V := interior (A (some q)) ∩ B₁)
    (isOpen_interior.inter hB₁o) (fun p hp => hBs (ball_subset_closedBall hp.2.1))
    ⟨p₂, hi, hp₂B⟩
    (fun p hp => by
      obtain ⟨hpB, a, ha, h1, h2⟩ := interior_subset hp.1
      exact ⟨a, ha, h1, h2, fun hap => ha.2 (hap ▸ (hball p (hBb hpB)).1)⟩)
  obtain ⟨p₃, hp₃, hp₃x⟩ := hnc
  exact hp₃x (h.eqOn_of_shift_eq hc' hUo hUs hUne hUf hp₃)

omit [FiniteDimensional ℝ E] in
/-- Near an injective point only nearby points of the strip are sent near its pair
`(s, f (s, t))`. -/
theorem exists_nhds_preimage_subset (h : IsOpenStripSolution J f x y) {p : ℝ × ℝ}
    (hp : p ∈ openStrip) (hx : f p ≠ x) (hy : f p ≠ y) (hinj : ∀ t, f (p.1, t) = f p → t = p.2)
    {B : Set (ℝ × ℝ)} (hB : B ∈ 𝓝 p) :
    ∃ O ∈ 𝓝 (p.1, f p), ∀ q ∈ openStrip, (q.1, f q) ∈ O → q ∈ B := by
  obtain ⟨N, hN, R, hR⟩ := h.exists_bound hx hy
  obtain ⟨B', hB'B, hB'o, hpB'⟩ := _root_.mem_nhds_iff.1 hB
  have hnear : ∀ t ∈ Icc (-R) R, ∀ᶠ a : (ℝ × X) × ℝ in 𝓝 ((p.1, f p), t),
      (a.1.1, a.2) ∈ B' ∨ f (a.1.1, a.2) ≠ a.1.2 := by
    intro t _
    have hpair : Continuous fun a : (ℝ × X) × ℝ => (a.1.1, a.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    by_cases hB' : (p.1, t) ∈ B'
    · exact ((hpair.tendsto ((p.1, f p), t)).eventually (hB'o.eventually_mem hB')).mono
        fun a ha => Or.inl ha
    have hne : f (p.1, t) ≠ f p := fun h' => hB' (by rw [hinj t h']; exact hpB')
    have h1 : ContinuousAt (fun a : (ℝ × X) × ℝ => (f (a.1.1, a.2), a.1.2)) ((p.1, f p), t) :=
      ((h.continuousAt (mk_mem_openStrip hp t)).comp_of_eq hpair.continuousAt rfl).prodMk
        (continuous_snd.comp continuous_fst).continuousAt
    exact (h1.eventually (isClosed_diagonal.isOpen_compl.eventually_mem
      (show (f (p.1, t), f p) ∈ (diagonal X)ᶜ from hne))).mono fun a ha => Or.inr ha
  refine ⟨_, inter_mem (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun a t => (a.1, t) ∈ B' ∨ f (a.1, t) ≠ a.2) hnear)
    ((continuous_snd.tendsto (p.1, f p)).eventually hN), ?_⟩
  rintro q hq ⟨h1, h2⟩
  exact hB'B ((h1 q.2 (abs_le.1 (hR q hq h2))).resolve_right fun hne => hne rfl)

/-- **Injective points**: every non-empty open subset of the strip contains a non-empty open set
of them. -/
theorem exists_isOpen_injective (h : IsOpenStripSolution J f x y) (hnc : ∃ p ∈ openStrip, f p ≠ x)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hWs : W ⊆ openStrip) (hne : W.Nonempty) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ ∀ p ∈ W',
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0 ∧ f p ≠ x ∧ f p ≠ y ∧
        ∀ t, f (p.1, t) = f p → t = p.2 := by
  obtain ⟨p₀, hp₀, ht, hx, hy, hinj⟩ := h.exists_injective_mem hnc hW hWs hne
  have h0 := hWs hp₀
  have hch := h.eventually_chart h0 (mem_extChartAt_source (f p₀))
  obtain ⟨r, e, hes, he, -⟩ := exists_graph_localInverse hch.self_of_nhds.2.2.1
    ((h.fderiv_chart_eq_zero_iff h0 (mem_extChartAt_source _)).not.2 ht)
  obtain ⟨O, hO, hOs⟩ := h.exists_nhds_preimage_subset h0 hx hy hinj (e.open_source.mem_nhds hes)
  have hev : ∀ᶠ p in 𝓝 p₀, p ∈ W ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1) ≠ 0 ∧ f p ≠ x ∧
      f p ≠ y ∧ ∀ t, f (p.1, t) = f p → t = p.2 := by
    filter_upwards [hW.eventually_mem hp₀, h.eventually_snd_mfderiv_ne_zero h0 ht,
      (h.continuousAt h0).eventually_ne hx, (h.continuousAt h0).eventually_ne hy,
      (continuousAt_fst.prodMk (h.continuousAt h0)).eventually hO,
      e.open_source.eventually_mem hes] with p hpW hpt hpx hpy hpO hps
    refine ⟨hpW, hpt, hpx, hpy, fun t htf => ?_⟩
    have hts : (p.1, t) ∈ e.source :=
      hOs _ (mk_mem_openStrip (hWs hpW) t) (by rw [htf]; exact hpO)
    exact congrArg Prod.snd (e.injOn hts hps (by rw [he, he, htf]))
  obtain ⟨W', hW', hW'o, hp₀'⟩ := _root_.eventually_nhds_iff.1 hev
  exact ⟨W', fun p hp => (hW' p hp).1, hW'o, ⟨p₀, hp₀'⟩, fun p hp => (hW' p hp).2⟩

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- A holomorphic Whitney disc, read on the strip, is a solution. -/
theorem of_isHolomorphicDisk (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    {Tα Tβ : Set X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : HeegaardFloer.IsWhitneyDisk Tα Tβ x y u)
    (hh : HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J u) :
    IsOpenStripSolution J (stripForm u) x y where
  almostComplex := hJ
  smooth := StripDisc.contMDiffOn_stripForm hh.1
  equation x₀ p hp hx₀ := by
    have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    refine StripDisc.stripForm_equation hJ.1 hh (isOpen_extChartAt_source x₀)
      (φ := extChartAt 𝓘(ℝ, E) x₀) (contMDiffOn_extChartAt.mono fun q hq => by
        rwa [← extChartAt_source 𝓘(ℝ, E)])
      (A := fun s y => coefficients J x₀ (s, y)) (fun s _ q hq v => ?_) hp.1 hx₀
    have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E))
      ((extChartAt 𝓘(ℝ, E) x₀).map_source hq)
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h1
    have hq' := (extChartAt 𝓘(ℝ, E) x₀).left_inv hq
    have h2 := DFunLike.congr_fun h1
    simp only [coefficients]
    revert h2
    rw [hq']
    intro h2
    exact (congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) q (J s q w))
      (h2 v)).symm
  bot W hW := by
    obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hW
    exact ⟨R, fun p hp hpR => by
      simpa using hR (show ((p.1, -p.2) : ℝ × ℝ) ∈ halfStrip R from
        ⟨Ioo_subset_Icc_self hp.1, hpR⟩)⟩
  top W hW := by
    obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hW
    exact ⟨R, fun p hp hpR => hR ⟨Ioo_subset_Icc_self hp.1, hpR⟩⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- A non-constant disc takes a value other than `x` on the open strip. -/
theorem exists_ne_of_nonconstant {u : C(closedBall (0 : ℂ) 1, X)}
    (hne : ∃ z, u z ≠ x) : ∃ p ∈ openStrip, stripForm u p ≠ x := by
  obtain ⟨z, hz⟩ := hne
  by_contra! hall
  have heq : EqOn (HeegaardFloer.diskExtension u) (fun _ => x) (ball 0 1) := fun w hw => by
    have hwI : w ≠ Complex.I := fun h => by simp [h] at hw
    have hwI' : w ≠ -Complex.I := fun h => by simp [h] at hw
    have hre := StripDisc.re_stripInv_mem (ball_subset_closedBall hw)
    have h0 := HeegaardFloer.norm_stripMap_of_re_eq_zero (w := HeegaardFloer.stripInv w)
    have h1 := HeegaardFloer.norm_stripMap_of_re_eq_one (w := HeegaardFloer.stripInv w)
    rw [StripDisc.stripMap_stripInv hwI hwI'] at h0 h1
    have hw' : ‖w‖ ≠ 1 := (mem_ball_zero_iff.1 hw).ne
    have := hall ((HeegaardFloer.stripInv w).re, (HeegaardFloer.stripInv w).im)
      ⟨⟨lt_of_le_of_ne hre.1 fun h => hw' (h0 h.symm), lt_of_le_of_ne hre.2 fun h => hw' (h1 h)⟩,
        mem_univ _⟩
    rw [stripForm, Complex.re_add_im, StripDisc.stripMap_stripInv hwI hwI'] at this
    exact this
  have hcl := heq.of_subset_closure (t := closedBall 0 1) StripDisc.continuousOn_diskExtension
    continuousOn_const ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).symm.subset z.2
  rw [StripDisc.diskExtension_apply z.2] at hcl
  exact hz hcl

end IsOpenStripSolution

end FloerAnalysis
