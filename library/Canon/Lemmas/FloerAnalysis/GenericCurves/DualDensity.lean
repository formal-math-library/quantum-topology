/-
The values of the adjoint of the linearised equation of a disc are dense.
-/
import Canon.Lemmas.Analysis.PointCapacity
import Canon.Lemmas.FloerAnalysis.GenericCurves.WeakKernel

/-!
# Density for the adjoint of the linearised equation

The values of the adjoint of the linearised equation of a disc, at the forms that are zero near
finitely many points, span a dense space together with finitely many forms that see the kernel.

## Main result

* `FloerAnalysis.GenericCurves.exists_isAdjointTest_sub_le`
-/

open FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The values of a field of linear forms at a vector. -/
private theorem memLp_apply {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} {w : α → E →L[ℝ] ℝ} (hw : MemLp w q μ)
    (v : E) : MemLp (fun x => w x v) q μ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hw

/-- A field of forms on the dual space is the evaluation at a field of vectors. -/
private theorem exists_apply_eq {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : ℝ≥0∞}
    {w : α → (V →L[ℝ] ℝ) →L[ℝ] ℝ} (hw : MemLp w q μ) :
    ∃ v : α → V, MemLp v q μ ∧ ∀ x l, w x l = l (v x) := by
  let b := Module.finBasis ℝ V
  let c (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨fun x => ∑ i, w x (c i) • b i, memLp_finsetSum _ fun i _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp' (memLp_apply hw (c i)), fun x l => ?_⟩
  have h1 : l = ∑ i, l (b i) • c i := ContinuousLinearMap.ext fun v => by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  conv_lhs => rw [h1]
  simp [mul_comm]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : StripSections d p}

/-- **Density for the adjoint**: the values of the adjoint of the linearised equation of a disc, at
the forms that are zero near finitely many points, and forms `ψ i` that see the kernel span a dense
space. -/
theorem exists_isAdjointTest_sub_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    {ι : Type*} [Fintype ι] {ψ : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hψ : ∀ i, Continuous (ψ i) ∧ HasCompactSupport (ψ i))
    (hker : ∀ η : StripSections d p, linearisation Φ J ξ η = 0 →
      (∀ i, ∫ q in strip, ψ i q (CR.rep η q) = 0) → η = 0) {Z : Set (ℝ × ℝ)} (hZ : Z.Finite)
    {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : ι → ℝ) (w g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ),
      Transverse.IsAdjointTest (linearExpr Φ J (CR.rep ξ)) w g ∧
      (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, w q' = 0) ∧
      ∫ q in strip, ‖g q + ∑ i, c i • ψ i q - f q‖ ^ 2 ≤ ε := by
  obtain ⟨A, B, hA, hB, -, -, -, hD⟩ :=
    exists_linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  have hA1 : ContDiffOn ℝ 1 A strip := (hA.1 ()).of_le (by simp)
  have hA' := (hA1.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl).clm_apply
    (continuousOn_const (c := (0, 1)))
  have hBc := (hB.1 ()).continuousOn
  let L := (ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) ℝ).flip
  let N : Submodule ℝ (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ) :=
    { carrier := {w | ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        ∀ t : ℝ, ∀ v ∈ realVectors d, w (0, t) v = 0 ∧ w (1, t) v = 0}
      zero_mem' := ⟨contDiff_const, .zero, fun t v hv => ⟨rfl, rfl⟩⟩
      add_mem' := fun {w w'} h1 h2 => ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun t v hv =>
        ⟨by simp [(h1.2.2 t v hv).1, (h2.2.2 t v hv).1],
          by simp [(h1.2.2 t v hv).2, (h2.2.2 t v hv).2]⟩⟩
      smul_mem' := fun c w h1 => ⟨h1.1.const_smul c, h1.2.1.smul_left (f := fun _ => c),
        fun t v hv => ⟨by simp [(h1.2.2 t v hv).1], by simp [(h1.2.2 t v hv).2]⟩⟩ }
  have hN : ∀ w ∈ N, ContDiff ℝ ∞ w ∧ HasCompactSupport w := fun w hw => ⟨hw.1, hw.2.1⟩
  have hNβ : ∀ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β → ∀ w ∈ N, (fun q => β q • w q) ∈ N :=
    fun β hβ w hw => ⟨hβ.smul hw.1, hw.2.1.smul_left (f := β), fun t v hv =>
      ⟨by simp [(hw.2.2 t v hv).1], by simp [(hw.2.2 t v hv).2]⟩⟩
  have hval (w : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ) (q : ℝ × ℝ) :
      (-.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ) : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ)
        (fderiv ℝ w q (1, 0)) + L (-A q) (fderiv ℝ w q (0, 1)) +
        L (B q - fderivWithin ℝ A strip q (0, 1)) (w q) = Transverse.adjointValue A B w q := by
    ext v
    simp [L, Transverse.adjointValue]
    ring
  have htest (w) (hw : w ∈ N) : Transverse.IsAdjointTest (linearExpr Φ J (CR.rep ξ)) w
      (Transverse.adjointValue A B w) :=
    (Transverse.isAdjointTest_adjointValue hA1 hBc hw.1 hw.2.1 hw.2.2).congr hD
  have hs : IsClosed (strip : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_univ
  obtain ⟨w, hw, hwZ, c, hle⟩ := exists_integral_firstOrder_sub_sq_le hs
    (P := fun _ => -.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)) (P' := fun q => L (-A q))
    (Q := fun q => L (B q - fderivWithin ℝ A strip q (0, 1))) continuousOn_const
    (L.continuous.comp_continuousOn hA1.continuousOn.neg)
    (L.continuous.comp_continuousOn (hBc.sub hA')) hN hNβ
    (fun i => ((hψ i).1.memLp_of_hasCompactSupport (hψ i).2).restrict strip) hZ
    (fun w hw h1 h2 => by
      obtain ⟨y, hy, hwy⟩ := exists_apply_eq hw
      obtain ⟨η, hη, hyη⟩ := exists_linearisation_eq_zero hp hp' hJ h hab hsm hends hξ hy
        fun w' g hg => by
          have hw' : w' ∈ N := ⟨hg.contDiff, hg.hasCompactSupport, hg.apply_eq_zero⟩
          refine (setIntegral_congr_fun hs.measurableSet fun q hq => ?_).trans (h1 w' hw')
          simp only [hval, hwy, hg.eqOn (htest w' hw') hq]
      have h3 : η = 0 := hker η hη fun i => by
        refine (integral_congr_ae (hyη.mono fun q hq => ?_)).trans
          (h2 i)
        simp only [hwy, hq]
      filter_upwards [hyη] with q hq
      ext l
      rw [hwy, hq, h3]
      simp)
    ((hf.memLp_of_hasCompactSupport hfc).restrict strip) hε
  refine ⟨c, w, _, htest w hw, hwZ, ?_⟩
  simpa only [hval] using hle

end FloerAnalysis.GenericCurves
