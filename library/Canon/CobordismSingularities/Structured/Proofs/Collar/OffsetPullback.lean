import Canon.CobordismSingularities.Structured.Proofs.Collar.DoubleChart
import Canon.CobordismSingularities.Structured.Proofs.Collar.GraphPullback
import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbedding
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongFst
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates

/-!
# Offsets pulled back to a chart

Along the retraction of a chart of the doubles of a class configuration, offsets become an
embedding of the banded family of the doubles of the strata of the links, whose images are smooth
along the coordinates and times of the chart.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.isSmoothAlongFst_pullback`: the images.
* `CobordismSingularities.Collar.IsOffsetData.exists_bandedEmbedding`: the embedding.
-/

open Set Filter Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape)
open CobordismSingularities.StrataSmoothing
open HigherBord (extendZero)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M N N' r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {Q : Set (Canon.TopologicalSimplex a.len)}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}
  {D U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ))}
  {π : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
  {u : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → FrameClass X}

/-- Over a point of the chart the doubles of the links are those of the foot. -/
theorem IsDoubleChart.mem_linkFamily_iff (hch : IsDoubleChart σ D π u) (hUD : U ⊆ D)
    {q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)} (hq : q ∈ U) {j : Fin (k + 1)}
    {e : Fin M → ℝ} :
    (e, q) ∈ linkFamily X u U M j ↔ e ∈ pointLink σ j M (chartPoint (π q, q.2)) := by
  simp [linkFamily, pointLink, hch.classes q (hUD hq), hq]

/-- The foot of a point of the chart over the parameters of `Q` is a point of a double there. -/
theorem IsDoubleChart.foot_mem_doubleOn (hch : IsDoubleChart σ D π u) (hUD : U ⊆ D)
    (hQ : ∀ q ∈ U, simplexRetract q.2 ∈ Q) :
    MapsTo (fun q ↦ chartPoint (π q, q.2)) U (doubleOn σ Q) :=
  fun q hq ↦ ⟨hQ q hq, (hch.foot_mem q (hUD hq)).2⟩

/-- **The images of the offsets are smooth along the chart.** -/
theorem IsOffsetData.isSmoothAlongFst_pullback (hσ : IsClassConfig σ) (hk : k ≤ n)
    (hch : IsDoubleChart σ D π u) (H : IsOffsetData σ Q ι h hM hr) (hU : IsOpen U) (hUD : U ⊆ D)
    (hQ : ∀ q ∈ U, simplexRetract q.2 ∈ Q) (j : Fin (k + 1)) :
    IsSmoothAlongFst (k - (j : ℕ))
      (embImage (fun j z ↦ ι j (chartPoint (π z.2, z.2.2)) z.1) (linkFamily X u U M) j) := by
  set ft := fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) ↦
    chartPoint (a := a) (π q, q.2)
  set R := offsetImages σ univ ι j
  obtain ⟨N₀, hN₀⟩ := (H.family j).exists_chart_le
  obtain ⟨N₁, hN₁⟩ := (hσ.isBordismFamilyOfDim_doubleOn hk).exists_chart_le
  set L := max N (max N₀ N₁)
  have hbase : ∀ w ∈ doubleOn σ univ, ∀ i, L ≤ i → w.1.1 i = 0 :=
    fun w hw i hi ↦ hch.base w hw i ((le_max_left _ _).trans hi)
  have hRbase : ∀ x ∈ R, ∀ i, L ≤ i → x.1.1.1 i = 0 := fun x hx ↦ hbase _ hx.1
  let Mf : Set (((Fin L → ℝ) × (Fin n → ℝ)) × Q) :=
    {z | inclPoint L (z.1, z.2.1) ∈ doubleOn σ univ}
  have hMf : IsFibrewiseSubmanifold (n - k) Mf :=
    (hN₁ L ((le_max_right _ _).trans (le_max_right _ _))).2.preimage continuous_subtype_val
  have hK := (hN₀ L ((le_max_left _ _).trans (le_max_right _ _))).2
  have hsub : ∀ q ∈ totalChartOn L R Q, (q.1.1, q.2) ∈ Mf :=
    fun q hq ↦ (H.family j).mem _ hq q.2.2
  have hlift : ∀ p ∈ totalChartOn L R Q, ∀ v ∈ fibreSpan Mf (p.1.1, p.2),
      ∃ y ∈ fibreSpan (totalChartOn L R Q) p, y.1 = v := by
    intro p hp v hv
    have hv' : inclLinear n L v ∈
        verticalTangent (doubleOn σ univ) (inclPoint L (p.1.1, p.2.1)) := by
      rw [verticalTangent_inclPoint hbase]
      exact ⟨v, hv, rfl⟩
    obtain ⟨_, hy, hyv⟩ := (H.family j).lift _ hp p.2.2 _ hv'
    rw [overTangent_inclPair hRbase] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    refine ⟨y, hy, ?_⟩
    have hv'' : inclLinear n L y.1 = inclLinear n L v := hyv
    rw [← projLinear_inclLinear y.1, hv'', projLinear_inclLinear]
  -- the pairs over the chart
  let K' : Set ((((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) × (Fin a.len → ℝ)) :=
    {q | (q.1.1, q.2) ∈ U ∧ (ft (q.1.1, q.2), q.1.2) ∈ R}
  have hU' : IsFibrewiseSubmanifold (Module.finrank ℝ ((Fin N → ℝ) × (Fin n → ℝ))) U := fun q hq ↦
    ⟨OpenPartialHomeomorph.ofSet U hU, ⊤, hq, finrank_top ℝ _, fun _ _ ↦ rfl,
      .of_contDiff contDiff_id, .of_contDiff contDiff_id, fun _ hq' ↦ iff_of_true hq' trivial⟩
  have hgraph : ∀ p ∈ K', HasGraphAt (k - (j : ℕ)) U K' p := by
    intro p hp
    -- near the parameter, a map of all parameters to those of `Q`
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpenMap_snd U hU).mem_nhds ⟨(p.1.1, p.2), hp.1, rfl⟩)
    let ρ : (Fin a.len → ℝ) → (Fin a.len → ℝ) :=
      fun t i ↦ max (p.2 i - δ) (min (p.2 i + δ) (t i))
    have hρ : ∀ t, ρ t ∈ Metric.closedBall p.2 δ := fun t ↦ by
      refine (dist_pi_le_iff hδ.le).2 fun i ↦ ?_
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor
      · have : ρ t i ≤ p.2 i + δ := max_le (by linarith) (min_le_left _ _)
        linarith
      · have : p.2 i - δ ≤ ρ t i := le_max_left _ _
        linarith
    let g : (Fin a.len → ℝ) → Q := fun t ↦ ⟨simplexRetract (ρ t), by
      obtain ⟨q, hq, he⟩ := hball (hρ t)
      rw [← he]
      exact hQ q hq⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuous_simplexRetract.comp (by fun_prop)) _
    let f : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) →
        (Fin L → ℝ) × (Fin n → ℝ) :=
      fun q ↦ projLinear n L (inclLinear n N (π q))
    let U₀ := U ∩ Prod.snd ⁻¹' Metric.ball p.2 δ
    have hU₀ : IsOpen U₀ := hU.inter (Metric.isOpen_ball.preimage continuous_snd)
    have hf : IsSmoothAlongFibres f U₀ :=
      (hch.smooth.mono (inter_subset_left.trans hUD)).comp_left
        ((projLinear n L).comp (inclLinear n N))
    have key : ∀ q ∈ U₀, inclPoint L (f q, (g q.2).1) = ft q := by
      intro q hq
      have hρq : ρ q.2 = q.2 := funext fun i ↦ by
        have h := abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt
          ((dist_le_pi_dist q.2 p.2 i).trans_lt hq.2))
        show max (p.2 i - δ) (min (p.2 i + δ) (q.2 i)) = q.2 i
        rw [min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]
      have hft : ft q = (inclLinear n N (π q), simplexRetract q.2) := inclPoint_eq _
      show inclPoint L (projLinear n L (inclLinear n N (π q)), simplexRetract (ρ q.2)) = ft q
      rw [hρq, hft]
      exact inclPoint_projLinear (p := ((inclLinear n N (π q), simplexRetract q.2) :
        Point n a.len)) (hft ▸ hbase _ (hch.foot_mem q (hUD hq.1)))
    have hfM : ∀ q ∈ U₀, q ∈ U → (f q, g q.2) ∈ Mf := fun q hq _ ↦ by
      show inclPoint L (f q, (g q.2).1) ∈ doubleOn σ univ
      rw [key q hq]
      exact hch.foot_mem q (hUD hq.1)
    have hp₀ : (p.1.1, p.2) ∈ U₀ := ⟨hp.1, Metric.mem_ball_self hδ⟩
    have hK' : ∀ q : (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) × (Fin a.len → ℝ),
        (q.1.1, q.2) ∈ U₀ →
        (q ∈ K' ↔ (q.1.1, q.2) ∈ U ∧
          ((f (q.1.1, q.2), q.1.2), g q.2) ∈ totalChartOn L R Q) := fun q hq ↦ by
      show _ ∧ _ ↔ _ ∧ (inclPoint L (f (q.1.1, q.2), (g q.2).1), q.1.2) ∈ R
      rw [key _ hq]
    have hpK := ((hK' p hp₀).1 hp).2
    exact (hasGraphAt_of_submersion hMf hK hsub hpK (hlift _ hpK)).comap hg hU₀ hf hfM hK' hp₀
  obtain ⟨hfam, hlifts⟩ := isFibrewiseSubmanifold_graphOver hU' (K := K') (fun q hq ↦ hq.1) hgraph
  let sw : ((Fin r → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ))) ≃L[ℝ]
      ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ) := ContinuousLinearEquiv.prodComm ℝ _ _
  have hset : overSnd (embImage (fun j z ↦ ι j (chartPoint (π z.2, z.2.2)) z.1)
      (linkFamily X u U M) j) = Prod.map sw id ⁻¹' K' := by
    ext ⟨⟨f, v⟩, t⟩
    constructor
    · rintro ⟨⟨e, q⟩, he, heq⟩
      obtain ⟨hf, rfl⟩ := Prod.mk.inj heq
      have hq : (v, t) ∈ U := he.1
      exact ⟨hq, hch.foot_mem _ (hUD hq), e, (hch.mem_linkFamily_iff hUD hq).1 he, hf.symm⟩
    · rintro ⟨hq, -, e, he, hfe⟩
      exact ⟨(e, (v, t)), (hch.mem_linkFamily_iff hUD hq).2 he, Prod.ext hfe.symm rfl⟩
  refine ⟨?_, fun q hq ↦ eq_top_iff.2 fun v _ ↦ ?_⟩
  · rw [hset, Nat.add_comm]
    exact IsFibrewiseSubmanifold.preimage_continuousLinearEquiv hfam sw
  · rw [hset] at hq ⊢
    obtain ⟨y, hy, hyv⟩ := hlifts _ hq v (by
      rw [tangentConeAt_of_mem_nhds (s := {x | (x, (Prod.map sw id q).2) ∈ U})
        ((hU.preimage (Continuous.prodMk_left _)).mem_nhds hq.1), Submodule.span_univ]
      trivial)
    refine ⟨sw.symm y, ?_, hyv⟩
    refine (Submodule.span_le (p := (Submodule.span ℝ (tangentConeAt ℝ
      {x | (x, q.2) ∈ Prod.map sw id ⁻¹' K'} q.1)).comap sw.symm.toLinearMap)).2
      (fun z hz ↦ Submodule.subset_span ?_) hy
    have := Canon.Bordism.mapsTo_tangentConeAt sw.symm.toContinuousLinearMap
      (T := {x | (x, q.2) ∈ Prod.map sw id ⁻¹' K'}) (fun x hx ↦ by
        show (sw (sw.symm x), q.2) ∈ K'
        rw [sw.apply_symm_apply]
        exact hx) (sw q.1) hz
    simpa using this

/-- **Offsets give an embedding in a chart** of the doubles of the links, with images smooth along
the coordinates and times. -/
theorem IsOffsetData.exists_bandedEmbedding (hσ : IsClassConfig σ) (hk : k ≤ n)
    (hch : IsDoubleChart σ D π u) (H : IsOffsetData σ Q ι h hM hr) (hU : IsOpen U) (hUD : U ⊆ D)
    (hQ : ∀ q ∈ U, simplexRetract q.2 ∈ Q) :
    ∃ w, (linkStrataCoords hM).IsBandedEmbedding (linkStrataCoords hr) (linkFamily X u U M) U w
        (fun j z ↦ ι j (chartPoint (π z.2, z.2.2)) z.1) ∧
      ∀ j : Fin (k + 1), IsSmoothAlongFst (k - (j : ℕ))
        (embImage (fun j z ↦ ι j (chartPoint (π z.2, z.2.2)) z.1) (linkFamily X u U M) j) := by
  obtain ⟨ε, hεc, hεpos, hb⟩ := H.bands
  set ft := fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) ↦
    chartPoint (a := a) (π q, q.2)
  have hft : MapsTo ft U (doubleOn σ Q) := hch.foot_mem_doubleOn hUD hQ
  have hftc : ContinuousOn ft U := continuous_chartPoint.comp_continuousOn
    ((hch.smooth.continuousOn.mono hUD).prodMk continuousOn_snd)
  have hmem : ∀ {j : Fin (k + 1)} {e : Fin M → ℝ} {q}, (e, q) ∈ linkFamily X u U M j →
      ft q ∈ doubleOn σ Q ∧ e ∈ pointLink σ j M (ft q) := fun hq ↦
    ⟨hft hq.1, (hch.mem_linkFamily_iff hUD hq.1).1 hq⟩
  refine ⟨fun q ↦ ε (ft q), ⟨hεc.comp hftc hft, fun q hq ↦ hεpos _ (hft hq), fun j ↦ ?_,
    fun j q hq ↦ ?_, fun j q hq ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    H.isSmoothAlongFst_pullback hσ hk hch hU hUD hQ⟩
  · exact ⟨fun z hz ↦ ((H.smooth j).1 _ (hft hz)).contDiffAt, fun i ↦
      ((H.smooth j).2 i).comp ((hftc.comp continuousOn_snd fun z hz ↦ hz).prodMk continuousOn_fst)
        fun z hz ↦ ⟨hft hz, trivial⟩⟩
  · exact (H.injOn j _ (hft hq)).mono fun e he ↦ (hmem he).2
  · obtain ⟨e, q⟩ := q
    have htan : StrataCoords.tangent (linkFamily X u U M j) (e, q) =
        Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M (ft q)) e) := by
      rw [StrataCoords.tangent, show {x | (x, (e, q).2) ∈ linkFamily X u U M j} =
        pointLink σ j M (ft q) from Set.ext fun x ↦ hch.mem_linkFamily_iff hUD hq.1]
    rw [htan]
    intro v hv w hw he
    refine sub_eq_zero.1 (H.immersive j _ (hft hq.1) e (hmem hq).2 (v - w)
      (Submodule.sub_mem _ hv hw) ?_)
    rw [map_sub, sub_eq_zero]
    exact he
  · exact fun j q hq ↦ (H.support j _ (hmem hq).1 _ (hmem hq).2).1
  · exact fun i j hij q hq ↦ (H.flip i j hij _ (hmem hq).1 _ (hmem hq).2).1
  · exact fun i j hij q hq ↦ H.sign i j hij _ (hmem hq).1 _ (hmem hq).2
  · exact fun i j hij q hq ↦ (hb i j hij _ (hmem hq).1 _ (hmem hq).2).1
  · exact fun i j hij q hq hlt c hc ↦
      (((hb i j hij _ (hmem hq).1 _ (hmem hq).2).2 hlt).2.2.1 c hc).2.1
  · exact fun i j hij q hq hlt ↦ ((hb i j hij _ (hmem hq).1 _ (hmem hq).2).2 hlt).2.1

end CobordismSingularities.Collar
