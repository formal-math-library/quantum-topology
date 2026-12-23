/-
The conditions on the parts of the boundary, on vectors and in charts.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.LocalCohomology.ProductConditions

/-!
# The conditions on the parts of the boundary in charts

A form on pairs of points pulls back to zero over a part of the boundary exactly when it vanishes
there on the vectors whose component at that point has first coordinate zero; in a product chart
these are the vectors with that coordinate zero.

## Main results

* `BVBFV.vanishesOnParts_iff`: the conditions on vectors.
* `BVBFV.VanishesOnParts.formInChartB_apply_eq_zero`,
  `BVBFV.vanishesOnParts_of_formInChartB`: the conditions in a chart.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {O : Set (P.M × P.M)} {η : P.PairForm q}

/-- **The conditions on vectors.** -/
theorem vanishesOnParts_iff :
    VanishesOnParts P O η ↔
      (∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → (P.incl z, y) ∈ O →
        ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          (∀ i, (v i).1 0 = 0) → η (P.incl z, y) v = 0) ∧
      ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → (x, P.incl z) ∈ O →
        ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          (∀ i, (v i).2 0 = 0) → η (x, P.incl z) v = 0 := by
  have hd : ∀ z, MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) P.incl z := fun z =>
    P.smooth_incl.mdifferentiableAt (by simp)
  have hb : ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint (P.incl z) := isBoundaryPoint_incl P
  have hinj := P.isBoundary.2.2.2.1
  refine and_congr (forall₂_congr fun z _ => forall₂_congr fun y _ => forall_congr' fun _ => ?_)
    (forall₂_congr fun z _ => forall₂_congr fun x _ => forall_congr' fun _ => ?_)
  · refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · choose w hw using fun i => Manifold.LocalCohomology.exists_mfderiv_eq_of_apply_zero (hd z)
        (hb z) (hinj z) (hv i)
      have h1 := DFunLike.congr_fun h (show Fin q → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) (z, y)
        from fun i => ((w i, (v i).2) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))))
      rw [Manifold.pullback_apply] at h1
      refine Eq.trans (congrArg (η (P.incl z, y)) (funext fun i => ?_)) h1
      rw [mfderiv_prodMap (hd z) mdifferentiableAt_id, mfderiv_id]
      exact Prod.ext (hw i).symm rfl
    · ext v
      rw [Manifold.pullback_apply]
      refine h _ fun i => ?_
      rw [mfderiv_prodMap (hd z) mdifferentiableAt_id]
      exact Manifold.mfderiv_apply_zero_eq_zero (hd z) BoundarylessManifold.isInteriorPoint (hb z)
        (v i).1
  · refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · choose w hw using fun i => Manifold.LocalCohomology.exists_mfderiv_eq_of_apply_zero (hd z)
        (hb z) (hinj z) (hv i)
      have h1 := DFunLike.congr_fun h (show Fin q → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, z)
        from fun i => (((v i).1, w i) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)))
      rw [Manifold.pullback_apply] at h1
      refine Eq.trans (congrArg (η (x, P.incl z)) (funext fun i => ?_)) h1
      rw [mfderiv_prodMap mdifferentiableAt_id (hd z), mfderiv_id]
      exact Prod.ext rfl (hw i).symm
    · ext v
      rw [Manifold.pullback_apply]
      refine h _ fun i => ?_
      rw [mfderiv_prodMap mdifferentiableAt_id (hd z)]
      exact Manifold.mfderiv_apply_zero_eq_zero (hd z) BoundarylessManifold.isInteriorPoint (hb z)
        (v i).2

variable {x₀ : P.M} {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}

/-- A change to coordinates of a chart keeps the vectors with first coordinate zero at the points
of the boundary. -/
theorem tangentCoordChange_symm_apply_zero {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hb : (extChartAt (𝓡∂ (n + 1)) x₀).symm a ∈ range P.incl)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 = 0) :
    tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm a)
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) v 0 = 0 := by
  refine Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero ?_ (mem_chart_source _ _)
    ?_ hv
  · rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
    exact (extChartAt (𝓡∂ (n + 1)) x₀).map_target ha
  · obtain ⟨y, hy⟩ := hb
    exact hy ▸ isBoundaryPoint_incl P y

/-- **The conditions read in a chart.** -/
theorem VanishesOnParts.formInChartB_apply_eq_zero (h : VanishesOnParts P O η)
    (hz₁ : z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hz₂ : z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hmem : ((extChartAt (𝓡∂ (n + 1)) x₀).symm z.1, (extChartAt (𝓡∂ (n + 1)) x₀).symm z.2) ∈ O)
    (hne : z.1 ≠ z.2) :
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm z.1 ∈ P.incl '' P.aPart →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, (v i).1 0 = 0) →
        Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η z v = 0) ∧
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm z.2 ∈ P.incl '' P.bPart →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, (v i).2 0 = 0) →
        Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η z v = 0) := by
  have hne' : (extChartAt (𝓡∂ (n + 1)) x₀).symm z.1 ≠ (extChartAt (𝓡∂ (n + 1)) x₀).symm z.2 :=
    fun e => hne ((extChartAt (𝓡∂ (n + 1)) x₀).symm.injOn hz₁ hz₂ e)
  constructor
  · rintro ⟨y, hy, hyz⟩ v hv
    rw [Manifold.LocalCohomology.formInChartB_prod_apply η hz₁ hz₂]
    rw [← hyz] at hne' hmem ⊢
    refine (vanishesOnParts_iff.1 h).1 y hy _ hne' hmem _ fun i => ?_
    rw [hyz]
    exact tangentCoordChange_symm_apply_zero hz₁ ⟨y, hyz⟩ (hv i)
  · rintro ⟨y, hy, hyz⟩ v hv
    rw [Manifold.LocalCohomology.formInChartB_prod_apply η hz₁ hz₂]
    rw [← hyz] at hne' hmem ⊢
    refine (vanishesOnParts_iff.1 h).2 y hy _ hne' hmem _ fun i => ?_
    rw [hyz]
    exact tangentCoordChange_symm_apply_zero hz₂ ⟨y, hyz⟩ (hv i)

/-- **Conversely**, over the domain of the chart. -/
theorem vanishesOnParts_of_formInChartB
    (hsrc : ∀ p ∈ O, p.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
      p.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hA : ∀ p ∈ O, p.1 ≠ p.2 → p.1 ∈ P.incl '' P.aPart →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, (v i).1 0 = 0) → Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
          (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2) v = 0)
    (hB : ∀ p ∈ O, p.1 ≠ p.2 → p.2 ∈ P.incl '' P.bPart →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, (v i).2 0 = 0) → Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
          (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2) v = 0) :
    VanishesOnParts P O η := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set e := extChartAt II (x₀, x₀)
  -- the value at a pair in terms of the reading
  have key : ∀ p ∈ O, ∀ v, η p v = Manifold.formInChartB II (x₀, x₀) η
      (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2)
      fun i => tangentCoordChange II p (x₀, x₀) p (v i) := by
    intro p hp v
    have hps : p ∈ e.source := by
      rw [show e = extChartAt II (x₀, x₀) from rfl, extChartAt_prod]
      exact hsrc p hp
    rw [show (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2) = e p by
      rw [show e = extChartAt II (x₀, x₀) from rfl, extChartAt_prod]
      rfl]
    exact (DFunLike.congr_fun (Manifold.LocalCohomology.chartForm_formInChartB (I := II) (x₀, x₀)
      η hps) v).symm
  have hz : ∀ x : P.M, x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source → x ∈ range P.incl →
      ∀ w : EuclideanSpace ℝ (Fin (n + 1)), w 0 = 0 →
        tangentCoordChange (𝓡∂ (n + 1)) x x₀ x w 0 = 0 := by
    rintro x hx ⟨y, rfl⟩ w hw
    refine Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero
      (mem_chart_source _ _) ?_ (isBoundaryPoint_incl P y) hw
    rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]
  have hT : ∀ p ∈ O, ∀ w : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      tangentCoordChange II p (x₀, x₀) p w =
        (tangentCoordChange (𝓡∂ (n + 1)) p.1 x₀ p.1 w.1,
          tangentCoordChange (𝓡∂ (n + 1)) p.2 x₀ p.2 w.2) := by
    intro p hp w
    have := congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => T w)
      (tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := p) (q := (x₀, x₀))
        (z := p) ⟨mem_extChartAt_source _, (hsrc p hp).1⟩
          ⟨mem_extChartAt_source _, (hsrc p hp).2⟩)
    exact this
  refine vanishesOnParts_iff.2 ⟨fun y hy x hne hp v hv => ?_, fun y hy x hne hp v hv => ?_⟩
  · rw [key _ hp v]
    refine hA _ hp hne ⟨y, hy, rfl⟩ _ fun i => ?_
    rw [hT _ hp]
    exact hz _ (hsrc _ hp).1 (mem_range_self y) _ (hv i)
  · rw [key _ hp v]
    refine hB _ hp hne ⟨y, hy, rfl⟩ _ fun i => ?_
    rw [hT _ hp]
    exact hz _ (hsrc _ hp).2 (mem_range_self y) _ (hv i)

end BVBFV
