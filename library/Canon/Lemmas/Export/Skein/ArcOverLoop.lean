/-
An arc of the half-plane over a closed curve, as a stated tangle.
-/
import Canon.Lemmas.Export.Skein.ArcAroundPuncture
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.Skein.HalfPlaneDiagramLoops
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Skein.SimpleTangleDiagram

/-!
# An arc over a closed component

In the half-plane the arch with ends `(0, -5)` and `(0, 5)` and top `(6, 0)` encloses the closed
curve of the exchange loop, which passes through `(4, 0)`.  The two curves are disjoint, and the
arch cannot be pushed into the boundary line in the complement of the closed curve: halving the
first coordinate and dividing the second by five gives the arch round the puncture `(2, 0)`.

## Main definitions

* `Export.ArcOverLoop.tangle μ ν`: the vertical bands over the closed curve and the arch.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Export.ArcOverLoop

open Skein

attribute [local instance] Skein.SurfaceDiagram.PuncturedPlane.t2Space_halfSpace

/-- The second coordinate of the arch. -/
def coord (t : ℝ) : ℝ := 10 * t - 5

/-- The arch over the closed curve. -/
def curve (t : ℝ) : EuclideanHalfSpace 2 := scaledArch 24 coord t

/-- The first coordinate of a point of the arch. -/
theorem curve_val_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curve t).1 0 = 24 * (t * (1 - t)) :=
  scaledArch_val_zero_of_mem (by norm_num) _ ht

/-- The second coordinate of a point of the arch. -/
theorem curve_val_one (t : ℝ) : (curve t).1 1 = 10 * t - 5 := rfl

theorem contDiff_coord : ContDiff ℝ ∞ coord := by
  unfold coord
  fun_prop

theorem deriv_coord (t : ℝ) : deriv coord t = 10 := by
  have h : HasDerivAt coord (10 * 1) t := ((hasDerivAt_id t).const_mul 10).sub_const 5
  simpa using h.deriv

/-- The arch does not cross itself. -/
theorem injOn_curve : InjOn curve (Icc 0 1) := fun t _ t' _ e => by
  have h : (curve t).1 1 = (curve t').1 1 := by rw [e]
  rw [curve_val_one, curve_val_one] at h
  linarith

theorem continuousOn_curve : ContinuousOn curve (Icc 0 1) :=
  (contMDiffOn_scaledArch (by norm_num) contDiff_coord).continuousOn

/-- The arch does not meet the closed curve. -/
theorem curve_ne_loopCurve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) : curve t ≠ loopCurve u := by
  intro e
  have h0 : (curve t).1 0 = (loopCurve u).1 0 := by rw [e]
  have h1 : (curve t).1 1 = (loopCurve u).1 1 := by rw [e]
  rw [curve_val_zero ht, loopCurve_val_zero] at h0
  rw [curve_val_one] at h1
  have hq : (loopCurve u, (0 : ℝ)) ∈ (exchangeLoop Unit).1.1 :=
    mem_exchangeLoop_bands_param _ |>.2
      ⟨2 * Real.pi * u, loopCurve_val_zero u, loopCurve_val_one u, by norm_num⟩
  have hsq := (mem_exchangeLoop_bands _).1 hq |>.1
  rw [← h1] at hsq
  have a1 := capProfile_le_one ((loopCurve u).1 0 - 3 / 2)
  have a2 := neg_one_le_capProfile ((loopCurve u).1 0 - 3 / 2)
  have b1 := capProfile_le_one (4 - (loopCurve u).1 0)
  have b2 := neg_one_le_capProfile (4 - (loopCurve u).1 0)
  have hc := Real.neg_one_le_cos (2 * Real.pi * u)
  nlinarith

/-- The two bands parametrise a boundary tangle. -/
theorem isTangleParam_bands :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
      (fun _ : Fin 1 => verticalBand curve (fun t => 2 - t) (1 / 4)) := by
  have h24 : (0 : ℝ) < 24 := by norm_num
  refine isTangleParam_verticalArcs (γ := fun _ : Fin 1 => curve)
    (η := fun _ t => 2 - t) (r := fun _ => 1 / 4) isBandFamily_exchangeLoop ?_
    (fun _ => contMDiffOn_scaledArch h24.le contDiff_coord)
    (fun _ t ht => mfderivWithin_scaledArch_ne_zero h24 contDiff_coord ht
      (Or.inr (by rw [deriv_coord]; norm_num)))
    (fun _ => by fun_prop) (fun _ => by norm_num)
    (fun j j' t ht t' ht' e => Or.inl ⟨Subsingleton.elim _ _, injOn_curve ht ht' e⟩)
    (fun _ t ht => scaledArch_mem_boundary_iff h24 _ ht)
    (fun _ => ⟨(scaledArch_mem_boundary_iff h24 _ (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (scaledArch_mem_boundary_iff h24 _ (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩) ?_
  · rw [bandSet_verticalBand_fin_one]
    refine Set.disjoint_left.2 ?_
    rintro p ⟨u, hu, -⟩ hp
    obtain ⟨j, ⟨t, s⟩, ⟨ht, -⟩, rfl⟩ := mem_iUnion.1 hp
    exact curve_ne_loopCurve ht u hu
  · intro j j' t ht t' ht' _
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · exact Or.inr (by norm_num)
    · exact Or.inr (by norm_num)
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

/-- The arch over the closed curve as a stated tangle. -/
def tangle (μ ν : ℤˣ) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ :=
  ⟨(bandSystemSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
      (fun _ : Fin 1 => verticalBand curve (fun t => 2 - t) (1 / 4)),
    bandEnds (fun _ : Fin 1 => verticalBand curve (fun t => 2 - t) (1 / 4))
      (fun _ b => bif b then ν else μ)),
    ⟨1, 1, _, _, fun _ b => bif b then ν else μ, isTangleParam_bands, rfl, rfl⟩⟩

/-- The shadow of the tangle: the closed curve and the arch. -/
theorem fst_image_tangle (μ ν : ℤˣ) :
    Prod.fst '' (tangle μ ν).1.1 = range loopCurve ∪ curve '' Icc 0 1 := by
  change Prod.fst '' bandSystemSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
      (fun _ : Fin 1 => verticalBand curve (fun t => 2 - t) (1 / 4)) = _
  rw [bandSystemSet, image_union, bandSet_verticalBand_fin_one, arcBandSet, iUnion_const,
    image_verticalBand_bandRect _ _ (by norm_num)]
  congr 1
  · ext z
    constructor
    · rintro ⟨p, ⟨u, hu, -⟩, rfl⟩
      exact ⟨u, hu.symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(loopCurve u, 0), ⟨u, rfl, by simp⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨p, ⟨t, ht, e, -⟩, rfl⟩
      exact ⟨t, ht, e.symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(curve t, 2 - t), ⟨t, ht, rfl, by simp⟩, rfl⟩

/-- The tangle stands in diagram position: its shadow has no double point. -/
theorem isInDiagramPosition_tangle (μ ν : ℤˣ) : (tangle μ ν).IsInDiagramPosition := by
  refine ⟨1, 1, _, _, fun _ b => bif b then ν else μ, ⟨isTangleParam_bands, fun _ _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩,
    rfl⟩
  case refine_1 =>
    rintro (i | j) t ht h0
    · have hd := (contMDiff_loopCurve.mdifferentiable (by simp)) t
      have hu := ((uniqueDiffOn_Icc (zero_lt_one' ℝ)) t (Ico_subset_Icc_self ht)).uniqueMDiffWithinAt
      have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) loopCurve (Icc 0 1) t (1 : ℝ) = 0 := h0
      rw [mfderivWithin_eq_mfderiv hu hd] at h1
      exact mfderiv_loopCurve_ne_zero t (ContinuousLinearMap.ext_ring h1)
    · have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) curve (Icc 0 1) t (1 : ℝ) = 0 := h0
      exact mfderivWithin_scaledArch_ne_zero (by norm_num) contDiff_coord ht
        (Or.inr (by rw [deriv_coord]; norm_num)) (ContinuousLinearMap.ext_ring h1)
  all_goals
    have key : ∀ κ κ' : Fin 1 ⊕ Fin 1, ∀ t ∈ coreDomain 1 1 κ, ∀ t' ∈ coreDomain 1 1 κ',
        coreShadow (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
            (fun _ : Fin 1 => verticalBand curve (fun t => 2 - t) (1 / 4)) κ t =
          coreShadow (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
            (fun _ : Fin 1 => verticalBand curve (fun t => 2 - t) (1 / 4)) κ' t' →
        (κ, t) = (κ', t') := by
      rintro (i | i) (i' | i') t ht t' ht' e
      · obtain ⟨k, hk⟩ := exists_int_of_loopCurve_eq (show loopCurve t = loopCurve t' from e)
        have hk0 : k = 0 := by
          have h1 : (-1 : ℝ) < k := by linarith [ht.1, ht.2, ht'.1, ht'.2]
          have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht.2, ht'.1, ht'.2]
          norm_cast at h1 h2
          omega
        rw [hk0, Int.cast_zero, add_zero] at hk
        rw [Subsingleton.elim i i', hk]
      · exact absurd (show curve t' = loopCurve t from e.symm) (curve_ne_loopCurve ht' t)
      · exact absurd (show curve t = loopCurve t' from e) (curve_ne_loopCurve ht t')
      · rw [Subsingleton.elim i i', injOn_curve ht ht' (show curve t = curve t' from e)]
  · refine finite_empty.subset ?_
    rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (key κ κ' t ht t' ht' (hz.trans hz'.symm))
  · intro κ κ' t ht t' ht' hne heq
    exact absurd (key κ κ' t ht t' ht' heq) hne

/-- The component of the shadow at a boundary point is the arch. -/
theorem component_eq (μ ν : ℤˣ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ Prod.fst '' (tangle μ ν).1.1)
    (hb : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    connectedComponentIn (Prod.fst '' (tangle μ ν).1.1) x = curve '' Icc 0 1 := by
  rw [fst_image_tangle] at hx ⊢
  have hxA : x ∈ curve '' Icc 0 1 := hx.resolve_left fun ⟨u, hu⟩ =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hu ▸ isInteriorPoint_loopCurve u) hb
  have hA : IsClosed (curve '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn continuousOn_curve).isClosed
  have hK : IsClosed (range loopCurve) :=
    (periodic_loopCurve.compact_of_continuous one_ne_zero
      contMDiff_loopCurve.continuous).isClosed
  refine Subset.antisymm ?_
    ((isPreconnected_Icc.image _ continuousOn_curve).subset_connectedComponentIn hxA
      subset_union_right)
  have hdis : (range loopCurve) ∩ curve '' Icc 0 1 = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨u, rfl⟩, t, ht, e⟩
    exact curve_ne_loopCurve ht u e
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    _ _ hK hA (connectedComponentIn_subset _ _) (by rw [hdis, inter_empty]) with h | h
  · have hxK := h (mem_connectedComponentIn (Or.inr hxA))
    exact absurd (show x ∈ range loopCurve ∩ curve '' Icc 0 1 from ⟨hxK, hxA⟩) (by simp [hdis])
  · exact h

/-- **The arch cannot be pushed into the boundary line past the closed curve.**  An embedded arc
with its ends on the boundary that is a component of the shadow is not a trivial arc of it. -/
theorem not_isTrivialArcOf (μ ν : ℤˣ) {γ : unitInterval → EuclideanHalfSpace 2}
    (hγ : Function.Injective γ) (h0 : γ 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (h1 : γ 1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hr : range γ = connectedComponentIn (Prod.fst '' (tangle μ ν).1.1) (γ 0)) :
    ¬ IsTrivialArcOf (𝓡∂ 2) (Prod.fst '' (tangle μ ν).1.1) γ := by
  rintro ⟨h, hc, hstart, hfix, havoid, x, hend⟩
  have h0mem : γ 0 ∈ Prod.fst '' (tangle μ ν).1.1 :=
    connectedComponentIn_subset _ _ (hr ▸ mem_range_self (0 : unitInterval))
  rw [component_eq μ ν h0mem h0] at hr
  have hend0 : ∀ t, (h (1, t)).1 0 = 0 := fun t =>
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (connectedComponentIn_subset _ _ (hend t))
  -- the homotopy misses the point `(4, 0)` of the closed curve
  have hmiss : ∀ p, h p ≠ loopCurve (1 / 2) := fun p e => by
    have hp : h p ∈ Prod.fst '' (tangle μ ν).1.1 := by
      rw [fst_image_tangle, e]
      exact Or.inl (mem_range_self _)
    obtain ⟨t, ht, et⟩ := hr ▸ havoid p hp
    exact curve_ne_loopCurve ht _ (et.trans e)
  have hφ : ∀ p, 0 ≤ (h p).1 0 / 2 := fun p => div_nonneg (h p).2 (by norm_num)
  let φ : unitInterval × unitInterval → SurfaceDiagram.PuncturedPlane.surface := fun p =>
    ⟨⟨!₂[(h p).1 0 / 2, (h p).1 1 / 5], by simpa using hφ p⟩, by
      rw [SurfaceDiagram.PuncturedPlane.mem_surface_iff]
      intro e
      have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.1 0) e
      have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) e
      simp [SurfaceDiagram.PuncturedPlane.centre] at e0 e1
      refine hmiss p (halfPlane_ext ?_ ?_)
      · rw [loopCurve_val_zero, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
        linarith
      · rw [loopCurve_val_one, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
        linarith⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hv : Continuous fun p => (h p).1 := continuous_subtype_val.comp hc
    fin_cases i
    · exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hv)).div_const 2
    · exact (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hv)).div_const 5
  have hends : ∀ b, γ b ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ curve t = γ b := fun b hb => by
    obtain ⟨t, ht, e⟩ := hr ▸ mem_range_self b
    exact ⟨t, (scaledArch_mem_boundary_iff (by norm_num) _ ht).1 (e ▸ hb), e⟩
  obtain ⟨a, ha, ea⟩ := hends 0 h0
  obtain ⟨b, hb, eb⟩ := hends 1 h1
  have hab : a ≠ b := fun e => zero_ne_one (hγ (ea.symm.trans (e ▸ eb)))
  refine ArcAroundPuncture.not_homotopy_into_boundary hφc (fun t => ?_) (fun s => ⟨?_, ?_⟩)
    (fun t => show (h (1, t)).1 0 / 2 = 0 by rw [hend0, zero_div]) ?_
  · obtain ⟨u, hu, e⟩ := hr ▸ mem_range_self t
    refine ⟨u, hu, Subtype.ext (halfPlane_ext ?_ ?_)⟩
    · show (ArcAroundPuncture.curve u).1 0 = (h (0, t)).1 0 / 2
      rw [(ArcAroundPuncture.curve_val u).1, hstart, ← e, curve_val_zero hu,
        max_eq_left (by nlinarith [hu.1, hu.2])]
      ring
    · show (ArcAroundPuncture.curve u).1 1 = (h (0, t)).1 1 / 5
      rw [(ArcAroundPuncture.curve_val u).2, hstart, ← e, curve_val_one]
      ring
  · exact Subtype.ext (halfPlane_ext (by show (h _).1 0 / 2 = (h _).1 0 / 2; rw [(hfix s).1, (hfix 0).1])
      (by show (h _).1 1 / 5 = (h _).1 1 / 5; rw [(hfix s).1, (hfix 0).1]))
  · exact Subtype.ext (halfPlane_ext (by show (h _).1 0 / 2 = (h _).1 0 / 2; rw [(hfix s).2, (hfix 0).2])
      (by show (h _).1 1 / 5 = (h _).1 1 / 5; rw [(hfix s).2, (hfix 0).2]))
  · show (h (0, 0)).1 1 / 5 * ((h (0, 1)).1 1 / 5) < 0
    rw [hstart, hstart, ← ea, ← eb, curve_val_one, curve_val_one]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | norm_num

/-- Only the closed curve stands in the way: as a diagram of its own the arch is trivial. -/
theorem exists_isTrivialArcOf_range (μ ν : ℤˣ) :
    ∃ γ : unitInterval → EuclideanHalfSpace 2, Topology.IsEmbedding γ ∧
      γ 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
      γ 1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
      range γ = connectedComponentIn (Prod.fst '' (tangle μ ν).1.1) (γ 0) ∧
      IsTrivialArcOf (𝓡∂ 2) (range γ) γ ∧
      γ 1 ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (γ 0) := by
  have hb : ∀ t : ℝ, (t = 0 ∨ t = 1) → curve t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    fun t ht => (scaledArch_mem_boundary_iff (by norm_num) _ (by rcases ht with rfl | rfl <;>
      norm_num)).2 ht
  have hc : Continuous fun t : unitInterval => curve t :=
    continuousOn_curve.comp_continuous continuous_subtype_val fun t => t.2
  have hr : range (fun t : unitInterval => curve t) = curve '' Icc 0 1 := by
    ext z
    exact ⟨fun ⟨t, e⟩ => ⟨t, t.2, e⟩, fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩⟩
  have hedge : ∀ z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
      z ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (curve 0) :=
    fun z hz => isPreconnected_boundary_halfPlane.subset_connectedComponentIn
      (hb 0 (Or.inl rfl)) subset_rfl hz
  refine ⟨fun t => curve t, (hc.isClosedEmbedding fun t t' e =>
      Subtype.ext (injOn_curve t.2 t'.2 e)).isEmbedding, hb 0 (Or.inl rfl), hb 1 (Or.inr rfl),
    ?_, ?_, hedge _ (hb 1 (Or.inr rfl))⟩
  · show _ = connectedComponentIn _ (curve ((0 : unitInterval) : ℝ))
    rw [hr, Icc.coe_zero, component_eq μ ν ?_ (hb 0 (Or.inl rfl))]
    rw [fst_image_tangle]
    exact Or.inr ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  · have hsub : ∀ p : unitInterval × unitInterval,
        0 ≤ (1 - (p.1 : ℝ)) * (24 * ((p.2 : ℝ) * (1 - p.2))) := fun p =>
      mul_nonneg (by linarith [p.1.2.2])
        (mul_nonneg (by norm_num) (mul_nonneg p.2.2.1 (by linarith [p.2.2.2])))
    refine ⟨fun p => ⟨!₂[(1 - (p.1 : ℝ)) * (24 * ((p.2 : ℝ) * (1 - p.2))), 10 * (p.2 : ℝ) - 5],
      by simpa using hsub p⟩, ?_, fun t => halfPlane_ext ?_ ?_,
      fun s => ⟨halfPlane_ext ?_ ?_, halfPlane_ext ?_ ?_⟩, fun p hp => hp, curve 0,
      fun t => hedge _ ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by simp))⟩
    · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i <;> simp <;> fun_prop
    all_goals simp [curve_val_zero, curve_val_one]

end Export.ArcOverLoop
