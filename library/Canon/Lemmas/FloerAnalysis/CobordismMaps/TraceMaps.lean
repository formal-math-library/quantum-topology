/-
The maps of the cylinder and of the handle into the trace of a tube.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceGluing
import Canon.Lemmas.Manifold.IccCurve

/-!
# The cylinder and the handle in the trace of a tube

The handle goes into the trace by the rounding map, the cylinder by the inclusion off the
attaching region and by the rounding map in handle coordinates near it.  The first is a closed
embedding, both are smooth with injective differentials off the corners, and they cover the
trace and meet exactly in the attaching region.

## Main definitions

* `FloerAnalysis.traceHandle T`, `FloerAnalysis.traceCylinder T`.

## Main results

* `FloerAnalysis.isClosedEmbedding_traceCylinder`, `FloerAnalysis.range_traceCylinder_union`.
* `FloerAnalysis.contMDiffAt_traceCylinder`, `FloerAnalysis.contMDiffWithinAt_traceHandlePair`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

/-- If the composite `g ∘ f` agrees near `x` with a map of injective differential at `x`, then
`f` has injective differential at `x`. -/
theorem Manifold.injective_mfderiv_of_comp_eventuallyEq {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {I'' : ModelWithCorners ℝ E'' H''} {M M' M'' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace M'']
    [ChartedSpace H'' M''] {f : M → M'} {g : M' → M''} {Φ : M → M''} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] Φ) (hΦ : Function.Injective (mfderiv I I'' Φ x)) :
    Function.Injective (mfderiv I I' f x) := by
  intro v w hvw
  refine hΦ ?_
  rw [← h.mfderiv_eq, mfderiv_comp x hg hf]
  exact congrArg (mfderiv I' I'' g (f x)) hvw

namespace FloerAnalysis

open Kirby Kirby.HandleRounding

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The handle coordinates that round into the rounded region: the slab without the complement of
the handle. -/
def traceCornerDomain : Set (ℂ × ℂ) := {q | ‖q.1‖ < 5 / 4 ∧ (1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1)}

/-- The map of the handle coordinates into the trace. -/
def traceHandle (q : ℂ × ℂ) : traceSpace T := (traceGluing T).inl (toRegion (roundCorner q))

/-- The coordinates `(s, y)` of a point `(y, s)` of `Y × [0, 1]`. -/
def timePoint (z : X.carrier × unitInterval) : ℝ × X.carrier := ((z.2 : ℝ), z.1)

/-- A point of the cylinder with the interval second. -/
def cylSwap (z : X.carrier × unitInterval) : cylinderSpace X := cylMk (z.2 : ℝ) z.1

open Classical in
/-- A point of the cylinder part, with a default value. -/
def toCylRegion (z : cylinderSpace X) : cylRegion T :=
  if h : z ∈ cylRegion T then ⟨z, h⟩ else ⟨_, cylMk_zero_mem T X.basepoint⟩

/-- The part of `Y × [0, 1]` near the attaching region. -/
def nearAttaching : Set (X.carrier × unitInterval) :=
  {z | 3 / 4 < (z.2 : ℝ) ∧ z.1 ∈ range (T 0)}

open Classical in
/-- The map of the cylinder into the trace. -/
def traceCylinder (z : X.carrier × unitInterval) : traceSpace T :=
  if z ∈ nearAttaching T then traceHandle T (toHandle T (timePoint z))
  else (traceGluing T).inr (toCylRegion T (cylSwap z))

/-- On the part of the cylinder the default is not used. -/
theorem val_toCylRegion {z : cylinderSpace X} (h : z ∈ cylRegion T) :
    (toCylRegion T z : cylinderSpace X) = z := by
  rw [toCylRegion, dif_pos h]

/-- The time of a point of the cylinder with the interval second. -/
@[simp]
theorem cylTime_cylSwap (z : X.carrier × unitInterval) : cylTime (cylSwap z) = z.2 :=
  cylTime_cylMk z.2.2 z.1

/-- The part near the attaching region is open. -/
theorem isOpen_nearAttaching : IsOpen (nearAttaching T) :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    ((T.isOpenMap 0).isOpen_range.preimage continuous_fst)

/-- Near the attaching region the handle coordinates round into the rounded region. -/
theorem toHandle_mem_traceCornerDomain {z : X.carrier × unitInterval} (hz : z ∈ nearAttaching T) :
    toHandle T (timePoint z) ∈ traceCornerDomain := by
  have hle : (z.2 : ℝ) ≤ 1 := z.2.2.2
  have h : ‖(toHandle T (timePoint z)).1‖ = 2 - (z.2 : ℝ) :=
    norm_toHandle_fst T (show (z.2 : ℝ) ≤ 2 by linarith) hz.2
  have h1 : 3 / 4 < (z.2 : ℝ) := hz.1
  exact ⟨by rw [h]; linarith, Or.inl (by rw [h]; linarith)⟩

/-- The rounding map carries the corner domain into the rounded region. -/
theorem roundCorner_mem_region {q : ℂ × ℂ} (hq : q ∈ traceCornerDomain) : roundCorner q ∈ region :=
  (roundCorner_mem_region_iff q).2 hq

/-- The value of the rounding map as a point of the rounded region. -/
theorem val_toRegion_roundCorner {q : ℂ × ℂ} (hq : q ∈ traceCornerDomain) :
    (toRegion (roundCorner q) : ℂ × ℂ) = roundCorner q :=
  val_toRegion (roundCorner_mem_region hq)

/-- The map of the handle is injective on the corner domain. -/
theorem injOn_traceHandle : InjOn (traceHandle T) traceCornerDomain := by
  intro q hq q' hq' h
  have h1 := congrArg Subtype.val ((traceGluing T).inl_injective h)
  rw [val_toRegion_roundCorner hq, val_toRegion_roundCorner hq'] at h1
  exact injective_roundCorner h1

/-- On the part of the cylinder the map of the cylinder is the inclusion. -/
theorem traceCylinder_eq_inr {z : X.carrier × unitInterval} (hz : cylSwap z ∈ cylRegion T) :
    traceCylinder T z = (traceGluing T).inr (toCylRegion T (cylSwap z)) := by
  by_cases h : z ∈ nearAttaching T
  · have hv := val_toCylRegion T hz
    have hV : toCylRegion T (cylSwap z) ∈ (traceGluing T).V := by
      show _ < cylTime (toCylRegion T (cylSwap z) : cylinderSpace X) ∧ _
      rw [hv, cylTime_cylSwap]
      exact h
    obtain ⟨hr, hU⟩ := toHandle_mem T hV
    have hpt : toHandle T (cylTime (toCylRegion T (cylSwap z) : cylinderSpace X),
        cylPoint (toCylRegion T (cylSwap z) : cylinderSpace X)) = toHandle T (timePoint z) := by
      rw [hv, cylTime_cylSwap]
      rfl
    have hk : roundCorner (toHandle T (timePoint z)) = toHandle T (timePoint z) := by
      rw [← hpt]
      refine roundCorner_eq_self ?_
      rcases hU.2 with h' | h'
      · exact push_eq_zero (Or.inr (Or.inl (le_of_lt ((show (109 : ℝ) / 100 < 11 / 10 by
          norm_num).trans h'))))
      · exact push_eq_zero (Or.inr (Or.inr (Or.inr (le_of_lt ((show (109 : ℝ) / 100 < 11 / 10 by
          norm_num).trans h')))))
    rw [traceCylinder, if_pos h, (traceGluing T).inr_of_mem hV, traceHandle, hk, ← hpt]
    rfl
  · rw [traceCylinder, if_neg h]

/-- Every point of the cylinder is near the attaching region or in the part of the cylinder. -/
theorem nearAttaching_or_mem_cylRegion (z : X.carrier × unitInterval) :
    z ∈ nearAttaching T ∨ cylSwap z ∈ cylRegion T := by
  by_cases h : cylSwap z ∈ cylRegion T
  · exact Or.inr h
  · obtain ⟨h1, h2⟩ := not_not.1 h
    rw [cylTime_cylSwap] at h1
    exact Or.inl ⟨by linarith, ((mem_torusOfRadius_iff T).1 h2).1⟩

/-- The swap of the factors is a diffeomorphism onto the cylinder. -/
theorem cylSwap_eq :
    cylSwap = ⇑(BordismB.cylinderDiffeomorphSwap X.toClosedOrientedManifold).symm :=
  funext fun z => Prod.ext (projIcc_val zero_le_one z.2) rfl

/-- The swap of the factors is smooth. -/
theorem contMDiff_cylSwap :
    ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ (cylSwap : X.carrier × unitInterval → _) := by
  rw [cylSwap_eq]
  exact (BordismB.cylinderDiffeomorphSwap X.toClosedOrientedManifold).symm.contMDiff

/-- The coordinates are smooth. -/
theorem contMDiff_timePoint :
    ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (timePoint : X.carrier × unitInterval → _) :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst

/-- The coordinates have injective differential. -/
theorem injective_mfderiv_timePoint (z : X.carrier × unitInterval) :
    Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) timePoint z) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) z.2 :=
    (contMDiff_subtypeVal_Icc (n := 1) z.2).mdifferentiableAt one_ne_zero
  have h1 : HasMFDerivAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun w : X.carrier × unitInterval => (w.2 : ℝ)) z
      ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) z.2).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 3) z.1) (TangentSpace (𝓡∂ 1) z.2))) :=
    hval.hasMFDerivAt.comp z (hasMFDerivAt_snd z)
  have h := h1.prodMk (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡∂ 1) z)
  rw [show timePoint = fun y : X.carrier × unitInterval => ((y.2 : ℝ), y.1) from rfl, h.mfderiv]
  intro v w hvw
  refine Prod.ext ((Prod.mk.inj hvw).2) (Manifold.injective_mfderiv_subtypeVal_Icc z.2 ?_)
  exact (Prod.mk.inj hvw).1

/-- The map of the cylinder is continuous. -/
theorem continuous_traceCylinder : Continuous (traceCylinder T) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases nearAttaching_or_mem_cylRegion T z with hz | hz
  · refine ContinuousAt.congr ?_ (Filter.mem_of_superset
      ((isOpen_nearAttaching T).mem_nhds hz) fun w hw => (if_pos hw).symm)
    refine (traceGluing T).continuous_inl.continuousAt.comp ?_
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have hc : ContinuousAt (fun w => roundCorner (toHandle T (timePoint w))) z :=
      continuous_roundCorner.continuousAt.comp
        ((contMDiffAt_toHandle T (z := timePoint z) hz.2).continuousAt.comp
          contMDiff_timePoint.continuous.continuousAt)
    exact hc.congr (Filter.mem_of_superset ((isOpen_nearAttaching T).mem_nhds hz) fun w hw =>
      (val_toRegion_roundCorner (toHandle_mem_traceCornerDomain T hw)).symm)
  · have hopen : cylSwap ⁻¹' (cylRegion T : Set (cylinderSpace X)) ∈ 𝓝 z :=
      ((cylRegion T).isOpen.preimage contMDiff_cylSwap.continuous).mem_nhds hz
    refine ContinuousAt.congr ?_ (Filter.mem_of_superset hopen fun w hw =>
      (traceCylinder_eq_inr T hw).symm)
    refine (traceGluing T).continuous_inr.continuousAt.comp ?_
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact contMDiff_cylSwap.continuous.continuousAt.congr (Filter.mem_of_superset hopen
      fun w hw => (val_toCylRegion T hw).symm)

/-- Off the attaching coordinates the cylinder misses the handle. -/
theorem inr_ne_traceHandle {z : X.carrier × unitInterval} (hz : z ∉ nearAttaching T)
    (q : ℂ × ℂ) : (traceGluing T).inr (toCylRegion T (cylSwap z)) ≠ traceHandle T q := by
  intro h
  obtain ⟨hU, hσ⟩ := (traceGluing T).inl_eq_inr_iff.1 h.symm
  have hmem : cylSwap z ∈ cylRegion T := (nearAttaching_or_mem_cylRegion T z).resolve_left hz
  have hV : toCylRegion T (cylSwap z) ∈ cylOverlap T := hσ ▸ (traceGluing T).σ_mem _ hU
  have hV' : 3 / 4 < cylTime (toCylRegion T (cylSwap z) : cylinderSpace X) ∧
      cylPoint (toCylRegion T (cylSwap z) : cylinderSpace X) ∈ range (T 0) := hV
  rw [val_toCylRegion T hmem, cylTime_cylSwap] at hV'
  exact hz hV'

/-- The map of the cylinder is injective. -/
theorem injective_traceCylinder : Injective (traceCylinder T) := by
  intro z z' h
  by_cases hz : z ∈ nearAttaching T <;> by_cases hz' : z' ∈ nearAttaching T
  · rw [traceCylinder, traceCylinder, if_pos hz, if_pos hz'] at h
    have h1 := injOn_traceHandle T (toHandle_mem_traceCornerDomain T hz)
      (toHandle_mem_traceCornerDomain T hz') h
    have hs : (z.2 : ℝ) = z'.2 := by
      have h2 := congrArg (fun q : ℂ × ℂ => ‖q.1‖) h1
      have hle : (z.2 : ℝ) ≤ 1 := z.2.2.2
      have hle' : (z'.2 : ℝ) ≤ 1 := z'.2.2.2
      rw [norm_toHandle_fst T (show (z.2 : ℝ) ≤ 2 by linarith) hz.2,
        norm_toHandle_fst T (show (z'.2 : ℝ) ≤ 2 by linarith) hz'.2] at h2
      exact sub_right_injective h2
    have h2 := congrArg (attach T) h1
    rw [attach_toHandle T (show (z.2 : ℝ) < 2 from lt_of_le_of_lt z.2.2.2 one_lt_two) hz.2,
      attach_toHandle T (show (z'.2 : ℝ) < 2 from lt_of_le_of_lt z'.2.2.2 one_lt_two) hz'.2] at h2
    exact Prod.ext h2 (Subtype.ext hs)
  · rw [traceCylinder, traceCylinder, if_pos hz, if_neg hz'] at h
    exact absurd h.symm (inr_ne_traceHandle T hz' _)
  · rw [traceCylinder, traceCylinder, if_neg hz, if_pos hz'] at h
    exact absurd h (inr_ne_traceHandle T hz _)
  · rw [traceCylinder, traceCylinder, if_neg hz, if_neg hz'] at h
    have h1 := congrArg Subtype.val ((traceGluing T).inr_injective h)
    rw [val_toCylRegion T ((nearAttaching_or_mem_cylRegion T z).resolve_left hz),
      val_toCylRegion T ((nearAttaching_or_mem_cylRegion T z').resolve_left hz'), cylSwap_eq] at h1
    exact (BordismB.cylinderDiffeomorphSwap X.toClosedOrientedManifold).symm.injective h1

/-- The map of the cylinder is a closed embedding. -/
theorem isClosedEmbedding_traceCylinder : Topology.IsClosedEmbedding (traceCylinder T) :=
  (continuous_traceCylinder T).isClosedEmbedding (injective_traceCylinder T)

/-- On the attaching region the handle meets the top of the cylinder. -/
theorem traceHandle_eq_traceCylinder {q : ℂ × ℂ} (hq : ‖q.1‖ = 1) :
    traceHandle T q = traceCylinder T (attach T q, 1) := by
  rw [traceCylinder, if_pos ⟨show (3 : ℝ) / 4 < 1 by norm_num, attach_mem_range T q⟩]
  refine congrArg (traceHandle T) ((toHandle_attach T q).symm.trans ?_)
  rw [hq]
  norm_num [timePoint]

/-- The cylinder meets the handle only at the attaching region. -/
theorem norm_fst_eq_one_of_traceCylinder_eq {z : X.carrier × unitInterval} {q : ℂ × ℂ}
    (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) (h : traceCylinder T z = traceHandle T q) : ‖q.1‖ = 1 := by
  by_cases hz : z ∈ nearAttaching T
  · rw [traceCylinder, if_pos hz] at h
    have h1 := injOn_traceHandle T (toHandle_mem_traceCornerDomain T hz)
      ⟨by linarith, Or.inr hb⟩ h
    have hle : (z.2 : ℝ) ≤ 1 := z.2.2.2
    have h2 : ‖q.1‖ = 2 - (z.2 : ℝ) :=
      h1 ▸ norm_toHandle_fst T (show (z.2 : ℝ) ≤ 2 by linarith) hz.2
    linarith
  · rw [traceCylinder, if_neg hz] at h
    exact absurd h (inr_ne_traceHandle T hz q)

/-- The cylinder and the bidisc of the handle cover the trace. -/
theorem range_traceCylinder_union :
    range (traceCylinder T) ∪
      traceHandle T '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p | z, rfl⟩ := (traceGluing T).surjective_proj x
  · obtain ⟨q, hq⟩ := surjective_roundCorner (p : ℂ × ℂ)
    have hq' : q ∈ traceCornerDomain := (roundCorner_mem_region_iff q).1 (hq ▸ p.2)
    have hp : traceHandle T q = (traceGluing T).inl p :=
      congrArg (traceGluing T).inl (Subtype.ext ((val_toRegion_roundCorner hq').trans hq))
    rcases le_or_gt 1 ‖q.1‖ with h1 | h1
    · refine Or.inl ⟨(attach T q, ⟨2 - ‖q.1‖, by linarith [hq'.1], by linarith⟩), ?_⟩
      rw [traceCylinder, if_pos ⟨show 3 / 4 < 2 - ‖q.1‖ by linarith [hq'.1], attach_mem_range T q⟩,
        timePoint, toHandle_attach]
      exact hp
    · refine Or.inr ⟨q, ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 ?_⟩, hp⟩
      rcases hq'.2 with h | h
      · exact absurd h (not_le.2 h1)
      · exact h
  · refine Or.inl ⟨(cylPoint (z : cylinderSpace X),
      ⟨cylTime (z : cylinderSpace X), cylTime_mem _⟩), ?_⟩
    have he : cylSwap (cylPoint (z : cylinderSpace X),
        (⟨cylTime (z : cylinderSpace X), cylTime_mem _⟩ : unitInterval)) = z :=
      cylMk_cylTime_cylPoint _
    rw [traceCylinder_eq_inr T (he.symm ▸ z.2)]
    exact congrArg (traceGluing T).inr (Subtype.ext (by rw [he, val_toCylRegion T z.2]))

/-- Off the corner the map of the cylinder is smooth with injective differential. -/
theorem contMDiffAt_traceCylinder {z : X.carrier × unitInterval}
    (hz : ¬((z.2 : ℝ) = 1 ∧ z.1 ∈ range (T 0) ∧ ‖(handleCoord T z.1).2‖ = 1)) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ (traceCylinder T) z ∧
      Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) (traceCylinder T) z) := by
  rcases nearAttaching_or_mem_cylRegion T z with hn | hn
  · set F : X.carrier × unitInterval → ℂ × ℂ := fun w => toHandle T (timePoint w) with hF
    have hFs : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ × ℂ) ∞ F z :=
      (contMDiffAt_toHandle T (z := timePoint z) hn.2).comp z contMDiff_timePoint.contMDiffAt
    have hle : (z.2 : ℝ) ≤ 1 := z.2.2.2
    have hfst : ‖(F z).1‖ = 2 - (z.2 : ℝ) :=
      norm_toHandle_fst T (show (z.2 : ℝ) ≤ 2 by linarith) hn.2
    have hcor : ¬(‖(F z).1‖ = 1 ∧ ‖(F z).2‖ = 1) := fun h =>
      hz ⟨by linarith [h.1], hn.2, h.2⟩
    have hne : (F z).1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hfst]; linarith)
    have hrs := (contDiffAt_roundCorner hcor).contMDiffAt.comp z hFs
    have hev := (isOpen_nearAttaching T).mem_nhds hn
    set G : X.carrier × unitInterval → region := fun w => toRegion (roundCorner (F w)) with hG
    have hGv : (fun w => (G w : ℂ × ℂ)) =ᶠ[𝓝 z] roundCorner ∘ F :=
      Filter.mem_of_superset hev fun w hw =>
        val_toRegion_roundCorner (toHandle_mem_traceCornerDomain T hw)
    have hGs : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ G z :=
      Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart _ _ _
        (hrs.congr_of_eventuallyEq hGv)
    have hFi : Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ × ℂ) F z) := by
      refine Manifold.injective_mfderiv_of_comp_eventuallyEq
        (g := fun q : ℂ × ℂ => (2 - ‖q.1‖, attach T q)) (Φ := timePoint)
        (I'' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (hFs.mdifferentiableAt (by simp)) ?_ ?_
        (injective_mfderiv_timePoint z)
      · exact MDifferentiableAt.prodMk
          (((contDiffAt_const (c := (2 : ℝ))).sub
            (contDiffAt_norm_fst hne)).contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
          ((contMDiffAt_attach T hne).mdifferentiableAt (by simp))
      · filter_upwards [hev] with w hw
        have hwle : (w.2 : ℝ) ≤ 1 := w.2.2.2
        refine Prod.ext ?_
          (attach_toHandle T (show (w.2 : ℝ) < 2 by linarith) hw.2)
        show 2 - ‖(toHandle T (timePoint w)).1‖ = (w.2 : ℝ)
        rw [norm_toHandle_fst T (show (w.2 : ℝ) ≤ 2 by linarith) hw.2]
        exact sub_sub_cancel 2 _
    have hGi : Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) G z) := by
      refine Manifold.injective_mfderiv_of_comp_eventuallyEq (g := Subtype.val)
        (I'' := 𝓘(ℝ, ℂ × ℂ)) (hGs.mdifferentiableAt (by simp))
        ((Manifold.DomainChart.contMDiff_val exists_domainChart _).mdifferentiableAt (by simp))
        hGv ?_
      have h1 := mfderiv_comp z ((contDiffAt_roundCorner hcor).contMDiffAt.mdifferentiableAt
        (n := ∞) (by simp)) (hFs.mdifferentiableAt (by simp))
      rw [h1, mfderiv_eq_fderiv]
      exact (bijective_fderiv_roundCorner hcor).1.comp hFi
    have hinl := Manifold.OpenGluing.isLocalDiffeomorphAt_inl (traceGluing_isSmooth T) (G z)
    have he : (traceGluing T).inl ∘ G =ᶠ[𝓝 z] traceCylinder T :=
      Filter.mem_of_superset hev fun w hw => (if_pos hw).symm
    refine ⟨(hinl.contMDiffAt.comp z hGs).congr_of_eventuallyEq he.symm, ?_⟩
    rw [← he.mfderiv_eq, mfderiv_comp z (hinl.mdifferentiableAt (by simp))
      (hGs.mdifferentiableAt (by simp))]
    exact (hinl.mfderivToContinuousLinearEquiv (by simp)).injective.comp hGi
  · have hopen : cylSwap ⁻¹' (cylRegion T : Set (cylinderSpace X)) ∈ 𝓝 z :=
      ((cylRegion T).isOpen.preimage contMDiff_cylSwap.continuous).mem_nhds hn
    set G : X.carrier × unitInterval → cylRegion T := fun w => toCylRegion T (cylSwap w) with hG
    have hGv : (fun w => (G w : cylinderSpace X)) =ᶠ[𝓝 z] cylSwap :=
      Filter.mem_of_superset hopen fun w hw => val_toCylRegion T hw
    have hGs : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ G z :=
      (ContMDiffAt.subtypeVal_comp_iff (cylRegion T) G z).1
        (contMDiff_cylSwap.contMDiffAt.congr_of_eventuallyEq hGv)
    have hGi : Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) G z) := by
      refine Manifold.injective_mfderiv_of_comp_eventuallyEq (g := Subtype.val) (I'' := 𝓡∂ 4)
        (hGs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hGv ?_
      rw [cylSwap_eq]
      exact (((BordismB.cylinderDiffeomorphSwap
        X.toClosedOrientedManifold).symm.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv
          (by simp)).injective
    have hinr := Manifold.OpenGluing.isLocalDiffeomorphAt_inr (traceGluing_isSmooth T) (G z)
    have he : (traceGluing T).inr ∘ G =ᶠ[𝓝 z] traceCylinder T :=
      Filter.mem_of_superset hopen fun w hw => (traceCylinder_eq_inr T hw).symm
    refine ⟨(hinr.contMDiffAt.comp z hGs).congr_of_eventuallyEq he.symm, ?_⟩
    rw [← he.mfderiv_eq, mfderiv_comp z (hinr.mdifferentiableAt (by simp))
      (hGs.mdifferentiableAt (by simp))]
    exact (hinr.mfderivToContinuousLinearEquiv (by simp)).injective.comp hGi

/-- The identification of the plane with `ℂ`. -/
abbrev planeIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The map of the handle in Euclidean coordinates. -/
def traceHandlePair (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : traceSpace T :=
  traceHandle T (planeIso q.1, planeIso q.2)

/-- The bidisc of the Euclidean coordinates. -/
abbrev bidisc : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

/-- Points of the bidisc have both radii at most one. -/
theorem norm_planeIso_le {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ bidisc) : ‖planeIso q.1‖ ≤ 1 ∧ ‖planeIso q.2‖ ≤ 1 :=
  ⟨(LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 hq.1),
    (LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 hq.2)⟩

/-- Off the corner the map of the handle is smooth with injective differential on the bidisc. -/
theorem contMDiffWithinAt_traceHandlePair
    {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hq : q ∈ bidisc)
    (hc : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) ∞
        (traceHandlePair T) bidisc q ∧
      Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4)
        (traceHandlePair T) bidisc q) := by
  set L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ × ℂ :=
    planeIso.toContinuousLinearEquiv.prodCongr planeIso.toContinuousLinearEquiv
  have hu : UniqueDiffWithinAt ℝ bidisc q := by
    refine uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_ q hq
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
    exact (Metric.nonempty_ball.2 one_pos).prod (Metric.nonempty_ball.2 one_pos)
  have hcor : ¬(‖(L q).1‖ = 1 ∧ ‖(L q).2‖ = 1) := fun h =>
    hc ⟨(LinearIsometryEquiv.norm_map planeIso q.1).symm.trans h.1,
      (LinearIsometryEquiv.norm_map planeIso q.2).symm.trans h.2⟩
  have hd : ∀ x ∈ bidisc, L x ∈ traceCornerDomain := fun x hx =>
    ⟨lt_of_le_of_lt (norm_planeIso_le hx).1 (by norm_num), Or.inr (norm_planeIso_le hx).2⟩
  obtain ⟨hs, A, hA, hAb⟩ := Kirby.isLocalDiffeomorphWithinAt_of_factor exists_domainChart
    (by rw [finrank_prod, finrank_euclideanSpace_fin])
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (traceGluing_isSmooth T))
    (f := traceHandlePair T) (G := fun x => toRegion (roundCorner (L x)))
    (F := fun x => roundCorner (L x)) hu (Eventually.of_forall fun _ => rfl) rfl
    (eventually_nhdsWithin_of_forall fun x hx => val_toRegion_roundCorner (hd x hx))
    (val_toRegion_roundCorner (hd q hq))
    ((contDiffAt_roundCorner hcor).comp q L.contDiff.contDiffAt)
    (by
      rw [show (fun x => roundCorner (L x)) = roundCorner ∘ L from rfl,
        L.comp_right_fderiv]
      exact (bijective_fderiv_roundCorner hcor).1.comp L.injective)
  refine ⟨hs, ?_⟩
  rw [hA.mfderivWithin hu.uniqueMDiffWithinAt]
  exact hAb.1

/-- The map of the handle is continuous on the bidisc. -/
theorem continuousOn_traceHandlePair : ContinuousOn (traceHandlePair T) bidisc := by
  refine (traceGluing T).continuous_inl.comp_continuousOn ?_
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr ((continuous_roundCorner.comp ((planeIso.continuous.comp
    continuous_fst).prodMk (planeIso.continuous.comp continuous_snd))).continuousOn) fun x hx => ?_
  exact val_toRegion_roundCorner
    ⟨lt_of_le_of_lt (norm_planeIso_le hx).1 (by norm_num), Or.inr (norm_planeIso_le hx).2⟩

/-- The map of the handle is injective on the bidisc. -/
theorem injOn_traceHandlePair : InjOn (traceHandlePair T) bidisc := by
  intro x hx y hy h
  have h1 := injOn_traceHandle T
    (show (planeIso x.1, planeIso x.2) ∈ traceCornerDomain from
      ⟨lt_of_le_of_lt (norm_planeIso_le hx).1 (by norm_num), Or.inr (norm_planeIso_le hx).2⟩)
    (show (planeIso y.1, planeIso y.2) ∈ traceCornerDomain from
      ⟨lt_of_le_of_lt (norm_planeIso_le hy).1 (by norm_num), Or.inr (norm_planeIso_le hy).2⟩) h
  exact Prod.ext (planeIso.injective (congrArg Prod.fst h1))
    (planeIso.injective (congrArg Prod.snd h1))

end FloerAnalysis

end
