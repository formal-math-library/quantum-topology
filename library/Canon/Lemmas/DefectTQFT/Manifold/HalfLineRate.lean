/-
Rates along the half line of functions on a product with the half line.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Rates along the half line

For a smooth function `g` on `[0, ∞) × N` the rate `dg (1, 0)` along the half line is continuous
and is the derivative of `s ↦ g (s, y)`.  So if it is positive on the bottom and `N` is compact,
`g` is strictly increasing in a strip above the bottom.

## Main results

* `Manifold.continuous_halfLineRate`: continuity.
* `Manifold.exists_strictMonoOn_halfLine`: monotonicity in a strip.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {g : EuclideanHalfSpace 1 × N → ℝ}

/-- The unit velocity of the half line, as a tangent vector of the product. -/
def halfLineUnit (p : EuclideanHalfSpace 1 × N) : TangentSpace ((𝓡∂ 1).prod I) p :=
  ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E))

/-- The rate of `g` along the half line. -/
def halfLineRate (g : EuclideanHalfSpace 1 × N → ℝ) (p : EuclideanHalfSpace 1 × N) : ℝ :=
  mfderiv ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) g p (halfLineUnit p)

omit [IsManifold I ∞ N] in
/-- The curve `s ↦ (s, y)` has the unit velocity. -/
theorem hasMFDerivWithinAt_halfLineMk_prod {s : ℝ} (hs : 0 ≤ s) (y : N) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod I) (fun t => (halfLineMk t, y)) (Ici 0) s
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod 0) := by
  refine HasMFDerivWithinAt.prodMk ⟨continuous_halfLineMk.continuousWithinAt, ?_⟩
    (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) y (Ici 0) s)
  have h : ∀ t : ℝ, 0 ≤ t → writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 1) s halfLineMk t =
      t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun t ht => by
    ext i
    rw [Subsingleton.elim i 0]
    simp [writtenInExtChartAt, extChartAt, chartAt_self_eq, halfLineMk, ht,
      modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact (((hasFDerivAt_id s).smul_const
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivWithinAt).congr
    (fun t ht => h t ht) (h s hs)

/-- The rate along the half line is continuous. -/
theorem continuous_halfLineRate (hg : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) ∞ g) :
    Continuous (halfLineRate (I := I) g) := by
  have hA : Continuous fun p : EuclideanHalfSpace 1 × N =>
      (⟨p.1, EuclideanSpace.single 0 1⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have hB : Continuous fun p : EuclideanHalfSpace 1 × N => (⟨p.2, 0⟩ : TangentBundle I N) :=
    (Bundle.contMDiff_zeroSection (IB := I) ℝ (TangentSpace I : N → Type _)
      (n := 0)).continuous.comp
      continuous_snd
  have hsec : Continuous fun p : EuclideanHalfSpace 1 × N =>
      (⟨p, halfLineUnit p⟩ : TangentBundle ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × N)) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp (hA.prodMk hB)
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
    ((hg.continuous_tangentMap (by simp)).comp hsec))

omit [IsManifold I ∞ N] in
/-- The rate is the derivative along the half line. -/
theorem hasDerivWithinAt_halfLine (hg : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) ∞ g) {s : ℝ}
    (hs : 0 ≤ s) (y : N) :
    HasDerivWithinAt (fun t => g (halfLineMk t, y))
      (halfLineRate (I := I) g (halfLineMk s, y))
      (Ici 0) s := by
  have h := (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt s
    (hasMFDerivWithinAt_halfLineMk_prod (I := I) hs y)
  let L : ℝ →L[ℝ] ℝ := (mfderiv ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) g (halfLineMk s, y)).comp
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod 0)
  have h' : HasFDerivWithinAt (fun t => g (halfLineMk t, y)) L (Ici 0) s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  refine (h'.hasDerivWithinAt).congr_deriv ?_
  show mfderiv ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) g (halfLineMk s, y) _ = _
  congr 1
  exact Prod.ext (one_smul ℝ _) rfl

/-- If the rate is positive on the bottom, `g` increases strictly in a strip. -/
theorem exists_strictMonoOn_halfLine [CompactSpace N]
    (hg : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) ∞ g)
    (hpos : ∀ y, 0 < halfLineRate (I := I) g (halfLineMk 0, y)) :
    ∃ η > (0 : ℝ), ∀ y, StrictMonoOn (fun t => g (halfLineMk t, y)) (Icc 0 η) := by
  have hc := continuous_halfLineRate hg
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := N))
    (n := {q : ℝ × N | 0 < halfLineRate (I := I) g (halfLineMk q.1, q.2)})
    (isOpen_lt continuous_const
      (hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)))
    (fun q hq => by rw [mem_ofPred_eq, mem_singleton_iff.1 hq.1]; exact hpos _)
  obtain ⟨η, hη, hηu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  refine ⟨η / 2, half_pos hη, fun y => strictMonoOn_of_deriv_pos (convex_Icc 0 _)
    (fun t ht => ((hasDerivWithinAt_halfLine hg ht.1 y).continuousWithinAt).mono
      Icc_subset_Ici_self) fun t ht => ?_⟩
  rw [interior_Icc] at ht
  rw [((hasDerivWithinAt_halfLine hg ht.1.le y).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
  refine huv (a := (t, y)) ⟨hηu ?_, hv (mem_univ y)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  linarith [ht.2]

end Manifold

end
