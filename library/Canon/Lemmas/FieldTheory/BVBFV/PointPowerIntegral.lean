/-
Integrals over the powers of a finite boundary of dimension zero.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.Integral

/-!
# Powers of a finite boundary

Over all tuples of points of a finite manifold of dimension zero the integral is the sum of the
values with the products of the signs of the points; on the two ends of the interval these are
`-1` and `1`.

## Main definitions

* `BVBFV.pointSign`: the sign of a point.

## Main results

* `BVBFV.finsum_setIntegral_powers_of_dim_zero`: the sum formula.
* `BVBFV.pointSign_neg`: reversing the orientation.
* `BVBFV.IntervalModel.pointSign_left`, `BVBFV.IntervalModel.pointSign_right`: the ends.
* `BVBFV.wedgeValue_cons_scalar`: a factor of degree zero multiplies.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]

/-- The sign of a point of an oriented manifold of dimension zero. -/
def pointSign (o : Manifold.Orientation (𝓡 0) N) (y : N) : ℝ :=
  Manifold.frameSign (o.toFun y) fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0

/-- Over all tuples of points the integral is the signed sum of the values. -/
theorem finsum_setIntegral_powers_of_dim_zero [Fintype N]
    (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) N) {m : ℕ}
    (F : (Fin 0 → M) → (Fin m → N) →
      (Fin (0 * (0 + 1) + m * 0) → ConfigurationVector 0 0 m) → ℂ) :
    (∑ᶠ ce : (Fin 0 → M) × (Fin m → N),
      ∫ u in {u : (Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) × (Fin m → EuclideanSpace ℝ (Fin 0)) |
          ∀ v, u.2 v ∈ (extChartAt (𝓡 0) (ce.2 v)).target},
        configurationIntegrand oM oN F ce.1 ce.2 u) =
      ∑ e : Fin m → N, ((∏ v, pointSign oN (e v) : ℝ) : ℂ) * F Fin.elim0 e 0 := by
  classical
  rw [finsum_eq_sum_of_support_subset _
    (s := ({Fin.elim0} : Finset (Fin 0 → M)) ×ˢ (Finset.univ : Finset (Fin m → N)))
    fun ce _ => Finset.mem_coe.2 (Finset.mem_product.2
      ⟨Finset.mem_singleton.2 (Subsingleton.elim _ _), Finset.mem_univ _⟩),
    Finset.sum_product, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsymm : ∀ (c : N) (z : EuclideanSpace ℝ (Fin 0)), (extChartAt (𝓡 0) c).symm z = c :=
    fun c z => by
      rw [Subsingleton.elim z (extChartAt (𝓡 0) c c)]
      exact (extChartAt (𝓡 0) c).left_inv (mem_extChartAt_source c)
  have hρ : ∀ c : N, (Manifold.chartPartition (𝓡 0) N).1 c c = 1 := by
    intro c
    have hsum := (Manifold.chartPartition (𝓡 0) N).1.sum_eq_one (Set.mem_univ c)
    rw [finsum_eq_single _ c] at hsum
    · exact hsum
    intro x hx
    by_contra hne
    have hs : c ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) x).source :=
      (Manifold.chartPartition (𝓡 0) N).2 x (subset_tsupport _ hne)
    exact hx ((chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn (mem_chart_source _ x) hs
      (Subsingleton.elim _ _))
  have htarget : {u : (Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) ×
      (Fin m → EuclideanSpace ℝ (Fin 0)) | ∀ v, u.2 v ∈ (extChartAt (𝓡 0) (e v)).target} = univ :=
    eq_univ_of_forall fun u v =>
      Subsingleton.elim (extChartAt (𝓡 0) (e v) (e v)) (u.2 v) ▸ mem_extChartAt_target (e v)
  have hpoint : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h
    rw [h]
    simp [volume_pi]
  have hconst : ∀ u, configurationIntegrand oM oN F Fin.elim0 e u =
      ((∏ v, pointSign oN (e v) : ℝ) : ℂ) * F Fin.elim0 e 0 := by
    intro u
    simp only [configurationIntegrand, configurationSign, hsymm, hρ, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.prod_const_one, one_mul, pointSign]
    congr 1
    · push_cast
      refine Finset.prod_congr rfl fun v _ => ?_
      generalize hy : (extChartAt (𝓡 0) (e v)).symm (u.2 v) = y
      rw [hsymm] at hy
      subst hy
      congr 2
      funext a
      exact (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0
    · congr 1
      · exact Subsingleton.elim _ _
      · funext a
        exact (Fin.cast (by simp) a : Fin 0).elim0
  simp only [htarget, hconst, integral_const]
  rw [Measure.real, Measure.restrict_univ, Measure.volume_eq_prod, ← univ_prod_univ,
    Measure.prod_prod, volume_pi,
    Measure.pi_univ, volume_pi, Measure.pi_univ]
  simp [hpoint]

/-- A factor of degree zero multiplies. -/
theorem wedgeValue_cons_scalar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 0]→L[ℝ] ℝ) (l : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (⟨0, a⟩ :: l) w = a ![] * wedgeValue l w := by
  by_cases h : degreeSum l = N
  · subst h
    rw [wedgeValue_cons_wedgeForm _ l rfl (Nat.zero_add _),
      Manifold.LocalCohomology.wedgeAt_degree_zero, wedgeForm_apply]
    rfl
  · rw [wedgeValue_of_degreeSum_ne h,
      wedgeValue_of_degreeSum_ne (show degreeSum (⟨0, a⟩ :: l) ≠ N by simpa [degreeSum] using h),
      mul_zero]

omit [T2Space N] [CompactSpace N] in
/-- Reversing the orientation reverses the sign of a point. -/
theorem pointSign_neg (o : Manifold.Orientation (𝓡 0) N) (y : N) :
    pointSign (-o) y = -pointSign o y := by
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) y) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin 0))
  have hv : (fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0) = ⇑b :=
    funext isEmptyElim
  exact ((congrArg _ hv).trans (Manifold.frameSign_neg_basis _ b)).trans
    (congrArg (fun v => -Manifold.frameSign (o.toFun y) v) hv.symm)

namespace IntervalModel

/-- The sign of a point for the standard orientation. -/
theorem pointSign_euclidean (z : EuclideanSpace ℝ (Fin 0)) :
    pointSign (Manifold.Orientation.euclidean 0) z = 1 := by
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  refine if_pos ⟨finBasis ℝ (EuclideanSpace ℝ (Fin 0)), funext isEmptyElim, ?_⟩
  show (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation =
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 0))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
      (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation
  rw [← Basis.orientation_reindex, Basis.orientation_isEmpty, Basis.orientation_isEmpty]

/-- The right end is positive. -/
theorem pointSign_right (s : Set Ends) (z : EuclideanSpace ℝ (Fin 0)) :
    pointSign (interval s).boundaryOrientation (Sum.inr z : Ends) = 1 :=
  pointSign_euclidean z

/-- The left end is negative. -/
theorem pointSign_left (s : Set Ends) (z : EuclideanSpace ℝ (Fin 0)) :
    pointSign (interval s).boundaryOrientation (Sum.inl z : Ends) = -1 :=
  (pointSign_neg (Manifold.Orientation.euclidean 0) z).trans
    (congrArg Neg.neg (pointSign_euclidean z))

end IntervalModel

end BVBFV

end
