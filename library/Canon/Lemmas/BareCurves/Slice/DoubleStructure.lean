/-
Lemmas only: smooth fields on the double of a surface with boundary.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Slice.Double
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Dolbeault.RealChange

/-!
# Smooth fields on the double

In the charts of the double of a surface with boundary the surface is a half-plane, so fields of
tangent vectors of the surface are smooth if they are so in the double.

## Main results

* `BareCurves.Double.isFlatSet_seam`: the seam is flat in charts.
* `BareCurves.Double.contMDiffAt_upper_iff`: fields of tangent vectors of the surface.
* `BareCurves.Double.isSmoothFamily_upperStructure`: families of complex structures of the surface
  that do not move near the boundary.
-/

open Filter Manifold Set SkeinCount Topology
open StatementNotions.OpenModuli (toComplex toComplex_apply toComplex_symm_apply)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The charts of the double on the first copy. -/
theorem extChartAt_upper (s t : S) :
    extChartAt 𝓘(ℝ, ℂ) (upper s) (upper t) = toComplex (extChartAt (𝓡∂ 2) s t) :=
  coord_upper _ t

/-- The changes of charts of the double on tangent vectors of the first copy. -/
theorem tangentCoordChange_upper {s t : S} (ht : t ∈ (chartAt (EuclideanHalfSpace 2) s).source)
    (v : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange 𝓘(ℝ, ℂ) (upper t) (upper s) (upper t) (toComplex v) =
      toComplex (tangentCoordChange (𝓡∂ 2) t s t v) := by
  have ht' : upper t ∈ (chartAt ℂ (upper s)).source := ht
  rw [← mfderiv_extChartAt_eq_tangentCoordChange ht,
    ← mfderiv_extChartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) ht']
  have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ℂ)) ht').hasMFDerivAt.comp t
    (hasMFDerivAt_upper t)
  have h2 := (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp t
    (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) ht).hasMFDerivAt
  have h3 : (extChartAt 𝓘(ℝ, ℂ) (upper s) : Double S → ℂ) ∘ upper =
      (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) ∘ extChartAt (𝓡∂ 2) s :=
    funext (extChartAt_upper s)
  rw [h3] at h1
  exact congrArg (· v) (hasMFDerivAt_unique h1 h2)

/-- A map to the surface is smooth if it is so as a map to the double. -/
theorem contMDiffAt_upper_comp_iff {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → S} {q : N} :
    ContMDiffAt K 𝓘(ℝ, ℂ) ∞ (fun q => upper (f q)) q ↔ ContMDiffAt K (𝓡∂ 2) ∞ f q := by
  refine ⟨fun h => ?_, fun h => (isHalf_upper.contMDiff (f q)).comp q h⟩
  obtain ⟨h1, h2⟩ := contMDiffAt_iff_target.1 h
  refine contMDiffAt_iff_target.2 ⟨isClosedEmbedding_upper.isInducing.continuousAt_iff.2 h1, ?_⟩
  refine (toComplex.symm.contDiff.contMDiff.contMDiffAt.comp q h2).congr_of_eventuallyEq
    (.of_forall fun r => ?_)
  exact ((congrArg toComplex.symm (extChartAt_upper (f q) (f r))).trans
    (toComplex.symm_apply_apply _)).symm

/-- Fields of tangent vectors of the surface are smooth if they are so in the double. -/
theorem contMDiffAt_upper_iff {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → S} {η : N → EuclideanSpace ℝ (Fin 2)} {q : N} :
    ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun q => (⟨f q, η q⟩ : TangentBundle (𝓡∂ 2) S)) q ↔
      ContMDiffAt K 𝓘(ℝ, ℂ).tangent ∞
        (fun q => (⟨upper (f q), toComplex (η q)⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double S))) q := by
  rw [Bundle.contMDiffAt_totalSpace, Bundle.contMDiffAt_totalSpace]
  refine (and_congr_left' contMDiffAt_upper_comp_iff.symm).trans (and_congr_right fun h => ?_)
  have h0 := (contMDiffAt_upper_comp_iff.1 h).continuousAt.preimage_mem_nhds
    ((chartAt (EuclideanHalfSpace 2) (f q)).open_source.mem_nhds (mem_chart_source _ _))
  have h1 : ∀ᶠ r in 𝓝 q, tangentCoordChange 𝓘(ℝ, ℂ) (upper (f r)) (upper (f q)) (upper (f r))
      (toComplex (η r)) = toComplex (tangentCoordChange (𝓡∂ 2) (f r) (f q) (f r) (η r)) := by
    filter_upwards [h0] with r hr using tangentCoordChange_upper hr _
  constructor <;> intro h2
  · exact (toComplex.contDiff.contMDiff.contMDiffAt.comp q h2).congr_of_eventuallyEq h1
  · refine (toComplex.symm.contDiff.contMDiff.contMDiffAt.comp q h2).congr_of_eventuallyEq ?_
    filter_upwards [h1] with r hr
    exact ((congrArg toComplex.symm hr).trans (toComplex.symm_apply_apply _)).symm

/-- The seam is the real line in the charts of the double. -/
theorem isFlatSet_seam : IsFlatSet (seam S) fun _ => {e : ℂ | e.im = 0} := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨chartAt ℂ (upper s), IsManifold.chart_mem_maximalAtlas _, mem_chart_source _ _,
    LinearMap.ker Complex.imLm, ?_⟩
  have h0 : (chartAt ℂ (upper s) (upper s)).im = 0 := by
    refine (congrArg Complex.im (coord_upper _ s)).trans ?_
    exact (im_toComplex_eq_zero (chart_mem_atlas _ s) (mem_chart_source _ s)).2 hs
  have h1 (y : Double S) : chartAt ℂ (upper s) y - chartAt ℂ (upper s) (upper s) ∈
      LinearMap.ker Complex.imLm ↔ (chartAt ℂ (upper s) y).im = 0 := by
    rw [LinearMap.mem_ker, Complex.imLm_coe, Complex.sub_im, h0, sub_zero]
  filter_upwards [(chartAt ℂ (upper s)).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  constructor
  · rw [h1]
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := upper_or_lower y
    · have h2 : (chartAt ℂ (upper s) (upper t)).im = 0 ↔ t ∈ (𝓡∂ 2).boundary S :=
        (congrArg (fun z : ℂ => z.im = 0) (coord_upper _ t)).to_iff.trans
          (im_toComplex_eq_zero (chart_mem_atlas _ s) hy)
      rw [h2]
      exact isClosedEmbedding_upper.injective.mem_set_image
    · have h2 : (chartAt ℂ (upper s) (lower t)).im = 0 ↔ t ∈ (𝓡∂ 2).boundary S := by
        refine Iff.trans (congrArg (fun z : ℂ => z.im = 0)
          (coord_lower (chart_mem_atlas _ s) hy)).to_iff ?_
        rw [Complex.conj_im, neg_eq_zero]
        exact im_toComplex_eq_zero (chart_mem_atlas _ s) hy
      rw [h2]
      refine ⟨?_, fun h => ⟨t, h, upper_eq_lower_iff.2 ⟨rfl, h⟩⟩⟩
      rintro ⟨r, hr, h⟩
      exact (upper_eq_lower_iff.1 h).1 ▸ hr
  · rintro ⟨t, ht, rfl⟩ e
    have h2 : t ∈ (chartAt (EuclideanHalfSpace 2) s).source := hy
    have h3 := mfderiv_extChartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) hy
    have h4 := tangentCoordChange_upper h2 (toComplex.symm e)
    rw [toComplex.apply_symm_apply] at h4
    have h5 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (upper s)) (upper t) e : ℂ) =
        toComplex (tangentCoordChange (𝓡∂ 2) t s t (toComplex.symm e)) :=
      (congrArg (· e) h3).trans h4
    have h6 := mem_chart_source (EuclideanHalfSpace 2) t
    have h7 := mem_extChartAt_source (I := 𝓡∂ 2) t
    have h8 : t ∈ (extChartAt (𝓡∂ 2) s).source := by rwa [extChartAt_source]
    have h9 : e.im = 0 ↔ tangentCoordChange (𝓡∂ 2) t s t (toComplex.symm e) 0 = 0 := by
      refine ⟨fun h => BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero h6 h2 ht
        (show toComplex.symm e 0 = 0 from h), fun h => ?_⟩
      have h10 := BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero h2 h6 ht h
      rwa [tangentCoordChange_comp ⟨⟨h7, h8⟩, h7⟩, tangentCoordChange_self h7] at h10
    exact h9.trans (congrArg (fun z : ℂ => z.im = 0) h5).symm.to_iff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The complex structure of the surface is multiplication by `i`. -/
theorem toComplex_turn (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (turn v) = Complex.I • toComplex v := by
  apply Complex.ext <;> simp [toComplex_apply, turn]

/-- The structure of the double at points of the first copy. -/
theorem upperStructure_upper (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : S) (e : ℂ) : (upperStructure j (upper s) e : ℂ) = toComplex (j s (toComplex.symm e)) :=
  congrArg (fun A : ℂ →L[ℝ] ℂ => A e) (if_pos (mem_range_self s))

/-- The structure of the double where that of the surface is the given one. -/
theorem upperStructure_eq_smul {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {x : Double S} (h : ∀ s, upper s = x → j s = turn) (e : ℂ) :
    (upperStructure j x e : ℂ) = Complex.I • e := by
  by_cases hx : x ∈ range upper
  · obtain ⟨s, rfl⟩ := hx
    rw [upperStructure_upper, h s rfl, toComplex_turn, toComplex.apply_symm_apply]
  · exact congrArg (fun A : ℂ →L[ℝ] ℂ => A e) (if_neg hx)

/-- The structures of the double are complex structures. -/
theorem upperStructure_upperStructure
    {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hj : ∀ p b, j p (j p b) = -b)
    (x : Double S) (e : ℂ) : (upperStructure j x (upperStructure j x e : ℂ) : ℂ) = -e := by
  by_cases hx : x ∈ range upper
  · obtain ⟨s, rfl⟩ := hx
    rw [upperStructure_upper, upperStructure_upper, toComplex.symm_apply_apply, hj, map_neg,
      toComplex.apply_symm_apply]
  · have h (e : ℂ) : (upperStructure j x e : ℂ) = Complex.I • e :=
      upperStructure_eq_smul (fun s hs => (hx ⟨s, hs⟩).elim) e
    rw [h, h, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Multiplication by `i` keeps fields of tangent vectors of the double smooth. -/
theorem contMDiffAt_I_smul {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → Double S} {w : N → ℂ} {q : N} (h : ContMDiffAt K 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double S))) q) :
    ContMDiffAt K 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨f q, Complex.I • w q⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double S))) q := by
  obtain ⟨h1, h2⟩ := contMDiffAt_field_iff.1 h
  refine contMDiffAt_field_iff.2 ⟨h1, ((Complex.I • ContinuousLinearMap.id ℝ ℂ :
    ℂ →L[ℝ] ℂ).contDiff.contMDiff.contMDiffAt.comp q h2).congr_of_eventuallyEq ?_⟩
  filter_upwards [h1.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (f q)).open_source.mem_nhds (mem_chart_source _ _))] with r hr
  have h3 := tangentCoordChange_real (E := ℂ) (z := f r) (mem_extChartAt_source (f r))
    (show f r ∈ (extChartAt 𝓘(ℂ, ℂ) (f q)).source by rwa [extChartAt_source])
  exact (congrArg (fun A : ℂ →L[ℝ] ℂ => A (Complex.I • w r)) h3).trans
    ((map_smul (tangentCoordChange 𝓘(ℂ, ℂ) (f r) (f q) (f r)) Complex.I (w r)).trans
      (congrArg (fun A : ℂ →L[ℝ] ℂ => Complex.I • A (w r)) h3).symm)

variable (hj : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
    fun x : V × TangentBundle (𝓡∂ 2) S =>
      (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
  (hj' : ∀ m p b, j m p (j m p b) = -b)
  (hb : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ m, j m p = turn)

include hj hb in
/-- The structures of the double carry smooth fields to smooth fields. -/
theorem contMDiffAt_upperStructure_apply {x : V × Double S} {w : V × Double S → ℂ}
    (hw : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨q.2, w q⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double S))) x) :
    ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨q.2, upperStructure (j q.1) q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double S)))
      x := by
  by_cases hx : ∃ s ∉ (𝓡∂ 2).boundary S, upper s = x.2
  · obtain ⟨s, hs, h⟩ := hx
    have h0 : range (upper : S → Double S) ∈ 𝓝 x.2 := by
      refine mem_of_superset (isClosedEmbedding_lower.isClosed_range.isOpen_compl.mem_nhds ?_)
        fun y hy => ?_
      · rw [← h]
        rintro ⟨t, ht⟩
        exact hs (upper_eq_lower_iff.1 ht.symm).2
      · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := upper_or_lower y
        exacts [mem_range_self t, (hy (mem_range_self t)).elim]
    have h1 : ∀ᶠ q in 𝓝 x, upper (fold q.2) = q.2 := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds h0] with q ⟨t, ht⟩
      rw [← ht]
      rfl
    have h2 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, ℂ)) (𝓡∂ 2).tangent ∞ (fun q : V × Double S =>
        (⟨fold q.2, toComplex.symm (w q)⟩ : TangentBundle (𝓡∂ 2) S)) x := by
      refine contMDiffAt_upper_iff.2 (hw.congr_of_eventuallyEq ?_)
      filter_upwards [h1] with q hq
      rw [toComplex.apply_symm_apply, hq]
    have h3 := contMDiffAt_upper_iff.1 ((hj _).comp x (contMDiffAt_fst.prodMk h2))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h1] with q hq
    have h4 := upperStructure_upper (j q.1) (fold q.2) (w q)
    rw [hq] at h4
    rw [h4, hq]
  · have h1 : ∀ᶠ y in 𝓝 x.2, ∀ m s, upper s = y → j m s = turn := by
      by_cases h : x.2 ∈ range upper
      · obtain ⟨s, hs⟩ := h
        have h2 := hb.filter_mono (nhds_le_nhdsSet (x := s) (by
          by_contra h
          exact hx ⟨s, h, hs⟩))
        rw [isClosedEmbedding_upper.isInducing.nhds_eq_comap, hs, eventually_comap] at h2
        exact h2.mono fun y hy m s hs => hy s hs m
      · filter_upwards [isClosedEmbedding_upper.isClosed_range.isOpen_compl.mem_nhds h] with
          y hy m s hs using (hy ⟨s, hs⟩).elim
    refine (contMDiffAt_I_smul hw).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually h1] with q hq
    rw [upperStructure_eq_smul (hq q.1)]

include hj hj' hb in
/-- The structures of the double are a smooth family. -/
theorem isSmoothFamily_upperStructure (m : V) :
    IsSmoothFamily (fun m => upperStructure (j m)) m := by
  have h1 (x : V × Double S) : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞
      (fun q : V × Double S => Bundle.TotalSpace.mk' (E := fun x : Double S =>
        TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (ℂ →L[ℝ] ℂ) q.2
        (upperStructure (j q.1) q.2)) x := by
    refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ?_⟩
    refine (contMDiffAt_inChart_of_forall (f := Prod.snd) (g := Prod.snd)
      (I := fun q : V × Double S => upperStructure (j q.1) q.2) contMDiffAt_snd fun w hw =>
        contMDiffAt_upperStructure_apply hj hb hw).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((chartAt ℂ x.2).open_source.mem_nhds (mem_chart_source _ _))] with q hq
    exact inTangentCoordinates_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) Prod.snd Prod.snd
      (fun q : V × Double S => upperStructure (j q.1) q.2) hq hq
  refine ⟨univ, univ_mem, fun m _ => ⟨fun x => ?_, fun x => ?_⟩, fun x _ =>
    (h1 x).contMDiffWithinAt⟩
  · exact ContinuousLinearMap.ext (upperStructure_upperStructure (hj' m) x)
  · exact (h1 (m, x)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

end BareCurves.Double
