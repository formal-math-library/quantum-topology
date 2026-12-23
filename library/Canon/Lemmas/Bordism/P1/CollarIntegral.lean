/-
The integral of a four-form carried by a collar.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Integral

/-!
# The integral of a four-form carried by a collar

Let a four-form on a bounding manifold vanish off the part `(0, δ) × M` of the collar and be there
`f (t) dt ∧ η` for a function `f` and a three-form `η` on the boundary `M`.  Its integral is minus
the integral of `f` times that of `η`, as the boundary has the outward normal first.

## Main results

* `BordismB.integral_of_collar`: the integral.
-/

open Set Filter Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)

/-- The part of a four-form over the chart of the boundary at `c`. -/
def collarPiece (Δ : (q : W.carrier) → TangentSpace boundingCorners q [⋀^Fin 4]→L[ℝ] ℝ) (c : M)
    (q : W.carrier) : TangentSpace boundingCorners q [⋀^Fin 4]→L[ℝ] ℝ :=
  collarLift W (fun p => (chartPartition (𝓡 3) M).1 c p.2) q • Δ q

variable {W} {Δ : (q : W.carrier) → TangentSpace boundingCorners q [⋀^Fin 4]→L[ℝ] ℝ}
  (hΔ : ContinuousInCharts boundingCorners Δ) {δ : ℝ}
  (hzero : ∀ q, (∀ p : EuclideanHalfSpace 1 × M, 0 < p.1.1 0 → p.1.1 0 < δ → W.collar p ≠ q) →
    Δ q = 0)

include hΔ hzero

/-- Each part is continuous in charts. -/
theorem continuousInCharts_collarPiece (c : M) :
    ContinuousInCharts boundingCorners (collarPiece W Δ c) := by
  intro d v x hx
  have hD := hΔ d v x hx
  by_cases hx' : x ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hx'
    exact (((contMDiffAt_collarLift W (f := fun p => (chartPartition (𝓡 3) M).1 c p.2)
      ((((chartPartition (𝓡 3) M).1 c).contMDiff.comp
        contMDiff_snd) p)).continuousAt).continuousWithinAt).mul hD
  · have hz : ∀ᶠ y in 𝓝 x, Δ y = 0 := by
      filter_upwards [(isCompact_collar_le W δ).isClosed.isOpen_compl.mem_nhds
        (fun h => hx' (image_subset_range _ _ h))] with y hy
      exact hzero y fun p _ hp he => hy ⟨p, hp.le, he⟩
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      ((hz.filter_mono nhdsWithin_le_nhds).mono fun y hy => ?_) ?_
    · show collarPiece W Δ c y _ = 0
      rw [collarPiece, hy, smul_zero]
      rfl
    · show collarPiece W Δ c x _ = 0
      rw [collarPiece, hz.self_of_nhds, smul_zero]
      rfl

omit hΔ in
/-- Only finitely many parts are nonzero, and they add up to the form. -/
theorem sum_collarPiece (S : Finset M)
    (hS : ∀ c x, (chartPartition (𝓡 3) M).1 c x ≠ 0 → c ∈ S) (q : W.carrier) :
    ∑ c ∈ S, collarPiece W Δ c q = Δ q := by
  by_cases hq : q ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hq
    simp only [collarPiece, collarLift_collar, ← Finset.sum_smul]
    have h1 : ∑ c ∈ S, (chartPartition (𝓡 3) M).1 c p.2 = 1 := by
      rw [← (chartPartition (𝓡 3) M).1.sum_eq_one (mem_univ p.2)]
      exact (finsum_eq_sum_of_support_subset _ fun c hc => hS c p.2 hc).symm
    rw [h1, one_smul]
  · have hz : Δ q = 0 := hzero q fun p _ _ he => hq ⟨p, he⟩
    simp [collarPiece, hz]

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] (hδ : 0 < δ) {f : ℝ → ℝ}
  {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
  (hval : ∀ p : EuclideanHalfSpace 1 × M, 0 < p.1.1 0 → p.1.1 0 < δ → ∀ u : Fin 4 → BoundingModel,
    (u 0).1 0 = 1 → (∀ k : Fin 3, (u k.succ).1 0 = 0) →
    Δ (W.collar p) (fun i => mfderiv boundingCorners boundingCorners W.collar p (u i)) =
      f (p.1.1 0) * η p.2 fun k => (u k.succ).2)

include hδ hval

/-- **The integral of one part.** -/
theorem integral_collarPiece (c : M) :
    Manifold.integral boundingCorners W.orientation (collarPiece W Δ c) =
      -(∫ t in (0 : ℝ)..δ, f t) * ∫ y in (extChartAt (𝓡 3) c).target,
        ((chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm y) *
          frameSign (o.toFun ((extChartAt (𝓡 3) c).symm y))
            (fun i => tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)
              ((extChartAt (𝓡 3) c).symm y) (spaceBasis i))) •
        η ((extChartAt (𝓡 3) c).symm y) (fun i => tangentCoordChange (𝓡 3) c
          ((extChartAt (𝓡 3) c).symm y) ((extChartAt (𝓡 3) c).symm y)
            (spaceBasis (Fin.cast finrank_euclideanSpace_fin.symm i))) := by
  obtain rfl : ‹MeasurableSpace BoundingModel› = Prod.instMeasurableSpace :=
    (BorelSpace.measurable_eq).trans BorelSpace.measurable_eq.symm
  have h4 : 4 = finrank ℝ BoundingModel := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  set U : Set BoundingModel :=
    {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0 ∧ v 0 < δ} ×ˢ (extChartAt (𝓡 3) c).target
  have hUm : MeasurableSet U :=
    (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)).measurableSet).prod
      (isOpen_extChartAt_target c).measurableSet
  have hinj : InjOn (collarParam W c) U := by
    intro z hz w hw h
    have h' := W.injective_collar h
    refine Prod.ext ?_ ((extChartAt (𝓡 3) c).symm.injOn hz.2 hw.2 (congrArg Prod.snd h'))
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    have := congrArg (fun t : EuclideanHalfSpace 1 => t.1 0) (congrArg Prod.fst h')
    simpa only [collarParam_time hz.1.1.le, collarParam_time hw.1.1.le] using this
  rw [integral_eq_setIntegral_of_null boundingCorners W.orientation
    (continuousInCharts_collarPiece hΔ hzero c) h4 collarBasis hUm
    (fun z hz => (hasMFDerivAt_collarParam W hz.1.1 hz.2).1) hinj fun x => ?_]
  · rw [addHaar_collarBasis]
    set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun v => -f (v 0)
    set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
      ((chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm y) *
        frameSign (o.toFun ((extChartAt (𝓡 3) c).symm y))
          (fun i => tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)
            ((extChartAt (𝓡 3) c).symm y) (spaceBasis i))) •
      η ((extChartAt (𝓡 3) c).symm y) (fun i => tangentCoordChange (𝓡 3) c
        ((extChartAt (𝓡 3) c).symm y) ((extChartAt (𝓡 3) c).symm y)
          (spaceBasis (Fin.cast finrank_euclideanSpace_fin.symm i)))
    rw [setIntegral_congr_fun hUm (g := fun z => F z.1 * G z.2) fun z hz => ?_]
    · rw [setIntegral_prod_mul, setIntegral_line hδ.le fun t => -f t, intervalIntegral.integral_neg]
    · obtain ⟨⟨ht, htδ⟩, hy⟩ := hz
      simp only [collarPiece, F, G]
      rw [frameSign_collarParam W ht hy, ContinuousAlternatingMap.smul_apply,
        show collarLift W (fun p => (chartPartition (𝓡 3) M).1 c p.2) (collarParam W c z) =
        (chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm z.2) from collarLift_collar W _ _]
      set t := (𝓡∂ 1).symm z.1
      set x := (extChartAt (𝓡 3) c).symm z.2
      have htime : t.1 0 = z.1 0 := collarParam_time ht.le
      set u : Fin 4 → BoundingModel := fun i => ((collarBasis (Fin.cast h4 i)).1,
        tangentCoordChange (𝓡 3) c x x (collarBasis (Fin.cast h4 i)).2)
      have h0 : (u 0).1 0 = 1 := by simp [u, collarBasis_zero h4]
      have hs : ∀ k : Fin 3, (u k.succ).1 0 = 0 := fun k => by simp [u, collarBasis_succ h4]
      have hv : ∀ k : Fin 3, (u k.succ).2 = tangentCoordChange (𝓡 3) c x x
          (spaceBasis (Fin.cast finrank_euclideanSpace_fin.symm k)) := fun k => by
        simp [u, collarBasis_succ h4, spaceBasis]
      have hform : Δ (collarParam W c z) (fun i => mfderiv 𝓘(ℝ, BoundingModel) boundingCorners
          (collarParam W c) z (collarBasis (Fin.cast h4 i))) = f (z.1 0) *
          η x fun k => tangentCoordChange (𝓡 3) c x x
            (spaceBasis (Fin.cast finrank_euclideanSpace_fin.symm k)) := by
        refine Eq.trans (congrArg (Δ (W.collar (t, x)))
          (funext fun i => (hasMFDerivAt_collarParam W ht hy).2 _)) ?_
        refine (hval (t, x) (by rw [htime]; exact ht) (by rw [htime]; exact htδ) u h0 hs).trans ?_
        simp only [htime, hv]
      rw [hform]
      simp only [smul_eq_mul]
      ring
  · refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := collarBasis.addHaar))
    obtain ⟨-, hne, hmiss⟩ := hy
    apply hne
    set q := (extChartAt boundingCorners x).symm y
    by_cases hq : ∀ p : EuclideanHalfSpace 1 × M, 0 < p.1.1 0 → p.1.1 0 < δ → W.collar p ≠ q
    · rw [collarPiece, hzero q hq, smul_zero]
    push Not at hq
    obtain ⟨p, hp, hpδ, hpq⟩ := hq
    by_cases hc : p.2 ∈ (extChartAt (𝓡 3) c).source
    · refine absurd ⟨(p.1.1, extChartAt (𝓡 3) c p.2),
        ⟨⟨hp, hpδ⟩, (extChartAt (𝓡 3) c).map_source hc⟩, ?_⟩ hmiss
      rw [← hpq]
      show W.collar ((𝓡∂ 1).symm p.1.1, (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c p.2)) = _
      rw [(extChartAt (𝓡 3) c).left_inv hc,
        show (𝓡∂ 1).symm p.1.1 = p.1 from (𝓡∂ 1).left_inv p.1]
    · have h0 : (chartPartition (𝓡 3) M).1 c p.2 = 0 := by
        by_contra h
        exact hc ((chartPartition_isSubordinate (𝓡 3)) c (subset_tsupport _ h))
      rw [collarPiece, ← hpq, collarLift_collar, h0, zero_smul]

/-- **The integral of a four-form carried by a collar.** -/
theorem integral_of_collar :
    Manifold.integral boundingCorners W.orientation Δ =
      -(∫ t in (0 : ℝ)..δ, f t) * Manifold.integral (𝓡 3) o η := by
  classical
  have h4 : 4 = finrank ℝ BoundingModel := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  set S := ((chartPartition (𝓡 3) M).1.locallyFinite.finite_nonempty_of_compact).toFinset
  have hS : ∀ c x, (chartPartition (𝓡 3) M).1 c x ≠ 0 → c ∈ S := fun c x h => by
    simp only [S, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨x, h⟩
  have hsum : ∀ T : Finset M,
      ContinuousInCharts boundingCorners (fun q => ∑ c ∈ T, collarPiece W Δ c q) ∧
      Manifold.integral boundingCorners W.orientation (fun q => ∑ c ∈ T, collarPiece W Δ c q) =
        ∑ c ∈ T, Manifold.integral boundingCorners W.orientation (collarPiece W Δ c) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun d v => continuousOn_const.congr fun x _ => rfl, ?_⟩
      simp only [Finset.sum_empty, Manifold.integral]
      rw [dif_pos h4]
      exact finsum_eq_zero_of_forall_eq_zero fun c =>
        setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
    | insert a T ha ih =>
      have ha' := continuousInCharts_collarPiece hΔ hzero a
      simp only [Finset.sum_insert ha]
      exact ⟨ha'.add boundingCorners ih.1, by
        rw [integral_add_of_continuousInCharts boundingCorners W.orientation ha' ih.1 h4, ih.2]⟩
  rw [← funext (sum_collarPiece hzero S hS), (hsum S).2,
    Finset.sum_congr rfl fun c _ => integral_collarPiece hΔ hzero hδ hval c, ← Finset.mul_sum]
  congr 1
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have h := chartSum_basis (𝓡 3) o η h3 (finBasis ℝ _) spaceBasis
    (fun c => ⇑((chartPartition (𝓡 3) M).1 c)) id
  rw [Manifold.integral, dif_pos h3]
  refine Eq.trans ?_ h
  rw [chartSum, finsum_eq_sum_of_support_subset (s := S) _ ?_]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [spaceBasis, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]
    rfl
  · intro c hc
    by_contra hcS
    apply hc
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
    have : (chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm y) = 0 := by
      by_contra h'
      exact hcS (hS c _ h')
    simp only [id_eq, this, zero_mul, zero_smul]

end BordismB

end
