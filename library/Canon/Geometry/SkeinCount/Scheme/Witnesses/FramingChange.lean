/-
The scheme of a framing change.
-/
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme
import Canon.Lemmas.SkeinCount.Magnetic.Crossing
import Canon.Lemmas.SkeinCount.OpenCrossing
import Canon.Lemmas.SkeinCount.Tangency.Changing
import Canon.Lemmas.SkeinCount.Tangency.Piece

/-!
# The scheme of a framing change

## Main results

* `SkeinsOnBranes.Tangency.isGenericPath_changing`: paths through the framing change are generic.
* `SkeinsOnBranes.Tangency.isAdequate_changing`: a disc whose boundary becomes tangent to the vector
  field is an adequate scheme.
-/

open Set Filter Topology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Tangency

open PerturbationScheme
open SkeinsOnBranes.Cylinder (affinePath eq_of_affinePath_eq_zero)

theorem isMovingChart_chart {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsMovingChart Flat.brane.toBraneFamily (fun _ : ℝ => 0) γ T (fun _ => region) fun t => chart
    (γ t) :=
  ⟨fun _ _ => isAdaptedChart _ 0,
    (hγ.1.preimage continuous_fst).inter (isOpen_region.preimage continuous_snd),
    (continuousOn_family (Φ := chart) isOpen_univ isOpen_region fun _ hq =>
      (contDiffAt_chart_joint hq.2).contDiffWithinAt).comp
        ((hγ.2.2.1.comp continuousOn_fst fun _ hq => hq.1).prodMk continuousOn_snd)
          fun _ hq => ⟨mem_univ _, hq.2⟩⟩

/-- Where a path passes zero with a speed, the disc at the time zero is a framing change. -/
theorem isFramingChange_placed {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsFramingChange magnet.brane.toBraneFamily (fun _ : ℝ => 0) placed (fun s => {s}) γ t₀ 0 := by
  have hΦ :=
    MagneticTerm.isMovingChart_lift (isMovingChart_chart hγ) fun _ _ => region_subset_space
  have ht := isTransverseOff_disc (abs_zero.trans_lt small_pos)
  refine ⟨MagneticTerm.isEmbedded_lift (isEmbedded_disc 0), point, point_mem_boundary,
    ⟨MagneticTerm.isTransverseOff_lift ht.1,
      MagneticTerm.symplectic_lift (s := 0) (ht.1.1 point_mem_boundary) ht.2,
      magnet.brane.mem_offReturnAt ⟨_, Subtype.ext (mapsTo_boundary 0 point_mem_boundary).symm⟩⟩,
    ⟨realCurve 0 (val point).re (val point).im,
      Subtype.ext (mapsTo_boundary 0 point_mem_boundary).symm, fun h => ?_⟩,
    γ, 1, univ, T, γ, _, _, hγ.2.2.2.2.1, hγ.2.2.1.continuousAt (hγ.1.mem_nhds hγ.2.1), isOpen_univ,
    .inl rfl, hγ, hΦ, ?_, fun t _ => ⟨univ_inter _, isModelPiece _⟩⟩
  · exact not_linearIndependent_point _ (MagneticTerm.linearIndependent_lift_iff.1 h)
  · show tube (formula 0 (val point)) < 1
    rw [mapsTo_boundary 0 point_mem_boundary]
    simp [tube, realCurve, Flat.real_apply, val_point,
      cut_eq_zero (show (7 : ℝ) / 8 ≤ 1 by norm_num)]

/-- A straight path between small parameters has small parameters. -/
theorem affinePath_mem {a b : ℝ} (ha : a ∈ Ioo (-small) small) (hb : b ∈ Ioo (-small) small)
    (t : ℝ) : (affinePath a b).extend t ∈ Ioo (-small) small := by
  obtain ⟨t', ht'⟩ : ∃ t' : unitInterval, affinePath a b t' = (affinePath a b).extend t := ⟨_, rfl⟩
  rw [← ht']
  have h := (convex_Ioo (-small) small) ha hb (sub_nonneg.2 t'.2.2) t'.2.1 (by ring)
  convert h using 1
  show a + (t' : ℝ) * (b - a) = (1 - (t' : ℝ)) * a + (t' : ℝ) * b
  ring

/-- **The path through the framing change is generic.** -/
theorem isGenericPath_changing {a b : ℝ} (ha : a ∈ Ioo (-small) small) (hb : b ∈ Ioo (-small) small)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    changing.scheme.IsGenericPath (fun _ _ => 1) (affinePath a b) := by
  have hpt := changing.isOpenEmbedding_point
  have hg : Continuous (affinePath a b).extend := (affinePath a b).continuous_extend
  have hc : ContinuousOn (fun t => changing.point ((affinePath a b).extend t)) univ :=
    (hpt.continuous.comp hg).continuousOn
  have hsec (t : ℝ) (_ : t ∈ univ) : univ ∩ changing.scheme.moduli ((affinePath a b).extend t) =
      {changing.point ((affinePath a b).extend t)} :=
    (univ_inter _).trans image_singleton
  have hq (q : changing.scheme.over (affinePath a b).extend) :
      q.1.2 = changing.point ((affinePath a b).extend q.1.1) := image_singleton.subset q.2
  have hcrit : changing.scheme.criticalPoints (affinePath a b).extend = ∅ :=
    eq_empty_of_forall_notMem fun q h => h.2 (isLocalHomeomorphOn_of_section
      (m := fun t => changing.scheme.moduli ((affinePath a b).extend t)) isOpen_univ hc isOpen_univ
        hsec (mem_univ _) (hq q))
  have hcross {q : changing.scheme.over (affinePath a b).extend}
      (h : q ∈ changing.scheme.crossings (affinePath a b).extend) :
      (affinePath a b).extend q.1.1 = 0 := by
    by_contra h0
    refine h.2 ?_
    rw [hq q]
    exact isEmbedded_map (affinePath_mem ha hb _) h0
  refine ⟨?_, fun q _ => .of_section isOpen_univ hc isOpen_univ hsec (mem_univ _) (hq q)
    fun _ _ _ => rfl, ?_, ?_, fun p => ?_, fun q h => .inr (.inr (.inl ?_))⟩
  · refine isCompactByType_of_const (p₀ := (disc 0).topologicalType) (fun q h => ?_) ?_
    · rw [show q.2 = changing.point (affinePath a b q.1) from image_singleton.subset h]
      exact (congrArg NodalMap.topologicalType (changing.map_point _)).trans rfl
    · convert isCompact_range
        (continuous_id.prodMk (hpt.continuous.comp (affinePath a b).continuous)) using 1
      refine Set.ext fun q => ⟨fun h => ⟨q.1, Prod.ext rfl (image_singleton.subset h).symm⟩, ?_⟩
      rintro ⟨t, rfl⟩
      exact mem_image_of_mem _ rfl
  · rw [hcrit, empty_union]
    exact fun q h q' h' e => Subtype.ext (Prod.ext e (by rw [hq q, hq q', hcross h, hcross h']))
  · rw [hcrit]
    exact disjoint_bot_left
  · rw [hcrit, empty_union]
    refine (finite_singleton (-a / (b - a))).subset ?_
    rintro _ ⟨q, h, rfl⟩
    exact (eq_of_affinePath_eq_zero ha0 hb0 (hcross h.1)).2.2
  · rw [hq q, hcross h]
    refine IsFramingChange.of_isOpenEmbedding hpt ?_
    rw [show changing.map ∘ changing.point = placed from funext changing.map_point]
    exact isFramingChange_placed (isTimeChange_affinePath ha0 hb0 (hcross h))

/-- **The scheme of a framing change is adequate.** -/
theorem isAdequate_changing :
    changing.scheme.IsAdequate (Ioo (-small) small \ {0} : Set ℝ) fun _ _ => 1 := by
  have hpt := changing.isOpenEmbedding_point.continuous
  have hfin (s : ℝ) : (changing.point '' {s}).Finite := (finite_singleton s).image _
  refine ⟨changing.coherence fun l s hs => ?_,
    fun l _ p => ((hfin l).subset (sep_subset _ _)).isCompact, fun l _ => (hfin l).isDiscrete, ?_,
    fun a b γ _ => ⟨?_, .const _⟩,
    fun a ha b hb => ⟨affinePath a b, isGenericPath_changing ha.1 hb.1 ha.2 hb.2⟩⟩
  · exact ⟨rfl, (MagneticTerm.isEmbedded_lift (isEmbedded_disc s)).2.1, fun p hp ⟨m, hm⟩ =>
      notMem_interior s hp ⟨m, congrArg Subtype.val hm⟩⟩
  · rintro (l : ℝ) hl _ ⟨s, rfl, rfl⟩
    exact isEmbedded_map hl.1 hl.2
  · exact isCoveringMap_of_sections (m := fun t => changing.scheme.moduli (γ t)) (ι := Unit)
      (a := fun _ t => changing.point (γ t)) (fun _ => hpt.comp γ.continuous) (fun _ _ _ _ => rfl)
      fun t => image_singleton.trans (by simp)

end SkeinsOnBranes.Tangency
