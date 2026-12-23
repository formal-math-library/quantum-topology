import Canon.DefectTQFT.AGS.FatGraph

/-!
# The end of the cilium

The cilium of a fat graph leaves every compact part of the thickened graph, so it ends at a point of
the surface off the thickened graph.

## Main results

* `DefectTQFT.AGS.mem_cilium_iff`: the points of the cilium.
* `DefectTQFT.AGS.exists_end`: it ends off the thickened graph.
* `DefectTQFT.AGS.mem_closure_tail`: every such end is one of the last part of the cilium.
-/

open Set Topology FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {n : ℕ} {P : Surface.GluingPattern n}

variable (P) in
/-- The point at a height on the line through the vertex and the cilium. -/
def ray (t : Ioo (0 : ℝ) 1) : GluingPattern.Carrier.{0} P :=
  ULift.up ⟨(!₂[0, t.1], 0), Or.inl ⟨by simpa using t.2.1, by simpa using t.2.2, rfl⟩⟩

theorem continuous_ray : Continuous (ray P) :=
  continuous_uliftUp.comp (Continuous.subtype_mk (by fun_prop) _)

/-- The points of the cilium are those of the line from the middle on. -/
theorem mem_cilium_iff {m : GluingPattern.Carrier.{0} P} :
    m ∈ cilium P ↔ ∃ t : Ioo (0 : ℝ) 1, 1 / 2 ≤ t.1 ∧ ray P t = m := by
  constructor
  · rintro ⟨h, h0⟩
    rcases m.down.2 with ⟨hy, hy', hz⟩ | ⟨i, hi, hz⟩
    · refine ⟨⟨m.down.1.1 1, hy, hy'⟩, h, ULift.ext _ _ (Subtype.ext (Prod.ext ?_ hz.symm))⟩
      ext j
      fin_cases j
      · exact h0.symm
      · rfl
    · exfalso
      rcases hi.2 with ⟨-, hi | hi⟩ | ⟨hi, -⟩
      · linarith [hi.1, Nat.cast_nonneg (α := ℝ) (P.toEquiv (.inl i) : ℕ)]
      · linarith [hi.1, Nat.cast_nonneg (α := ℝ) (P.toEquiv (.inr i) : ℕ)]
      · linarith
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa [ray] using ht, by simp [ray]⟩

/-- The last part of the cilium is connected. -/
theorem isPreconnected_tail (s : ℝ) : IsPreconnected (ray P '' {t | s ≤ t}) := by
  refine IsPreconnected.image ?_ _ continuous_ray.continuousOn
  have h : Subtype.val '' {t : Ioo (0 : ℝ) 1 | s ≤ t} = Ioo 0 1 ∩ Ici s :=
    Subtype.image_preimage_coe _ _
  rw [← IsInducing.subtypeVal.isPreconnected_image, h]
  exact (ordConnected_Ioo.inter ordConnected_Ici).isPreconnected

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} (e : FatGraph P o)

/-- The cilium leaves every compact part of the thickened graph. -/
theorem exists_tail {K : Set S} (hK : IsCompact K) (hKr : K ⊆ range e.toMap) :
    ∃ s ∈ Ico (1 / 2 : ℝ) 1, ∀ t : Ioo (0 : ℝ) 1, s < t → e.toMap (ray P t) ∉ K := by
  have hc : IsCompact (insert (1 / 2 : ℝ) ((fun m : GluingPattern.Carrier.{0} _ =>
      m.down.1.1 1) '' (e.toMap ⁻¹' K))) :=
    (((e.isFatGraphEmbedding.1.isInducing.isCompact_preimage_iff hKr).2 hK).image
      ((PiLp.continuous_apply 2 _ 1).comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_uliftDown)))).insert _
  have hm := hc.sSup_mem (insert_nonempty _ _)
  refine ⟨_, ⟨le_csSup hc.bddAbove (mem_insert _ _), ?_⟩, fun t ht h =>
    ht.not_ge (le_csSup hc.bddAbove (Or.inr ⟨ray P t, h, by simp [ray]⟩))⟩
  rcases hm with h | ⟨m, -, h⟩
  · rw [h]
    norm_num
  · rw [← h]
    rcases m.down.2 with ⟨-, hy, -⟩ | ⟨i, ⟨-, hi⟩, -⟩
    · exact hy
    · rcases hi with ⟨hy, -⟩ | ⟨hy, -⟩
      · exact hy
      · exact hy.trans (by norm_num)

/-- So it ends at a point off the thickened graph. -/
theorem exists_end {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ x ∈ closure ((fun t => e.toMap (ray P t)) '' {t | s < t}), x ∉ range e.toMap := by
  by_contra! hh
  obtain ⟨s', hs', h'⟩ := exists_tail e (e.isFatGraphEmbedding.2.2.2.1.of_isClosed_subset
    isClosed_closure (closure_mono (by rintro _ ⟨t, -, rfl⟩; exact ⟨_, rfl⟩))) hh
  let t : Ioo (0 : ℝ) 1 := ⟨(max s s' + 1) / 2, by linarith [le_max_left s s', hs.1], by
    linarith [max_lt hs.2 hs'.2]⟩
  have ht : max s s' < t := by
    show _ < (max s s' + 1) / 2
    linarith [max_lt hs.2 hs'.2]
  exact h' t ((le_max_right _ _).trans_lt ht)
    (subset_closure ⟨t, (le_max_left _ _).trans_lt ht, rfl⟩)

variable {e}

/-- A point of the surface where the cilium ends is a limit of its last part. -/
theorem mem_closure_tail {s : ℝ} (hs : s < 1) {x : S} (hx : x ∈ closure (e.toMap '' cilium P))
    (hx' : x ∉ range e.toMap) : x ∈ closure ((fun t => e.toMap (ray P t)) '' {t | s < t}) := by
  have hc : IsCompact
      ((fun t => e.toMap (ray P t)) '' {t : Ioo (0 : ℝ) 1 | t.1 ∈ Icc (1 / 2) s}) := by
    refine IsCompact.image ?_ (e.toMap.continuous.comp continuous_ray)
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert isCompact_Icc (a := (1 / 2 : ℝ)) (b := s) using 1
    ext t
    exact ⟨fun ⟨u, hu, hut⟩ => hut ▸ hu, fun ht =>
      ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ht, rfl⟩⟩
  have hsub : e.toMap '' cilium P ⊆
      (fun t => e.toMap (ray P t)) '' {t : Ioo (0 : ℝ) 1 | t.1 ∈ Icc (1 / 2) s} ∪
        (fun t => e.toMap (ray P t)) '' {t | s < t} := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_cilium_iff.1 hm
    rcases le_or_gt t.1 s with h | h
    · exact Or.inl ⟨t, ⟨ht, h⟩, rfl⟩
    · exact Or.inr ⟨t, h, rfl⟩
  have h := closure_mono hsub hx
  rw [closure_union, hc.isClosed.closure_eq] at h
  refine h.resolve_left ?_
  rintro ⟨t, -, rfl⟩
  exact hx' ⟨_, rfl⟩

end DefectTQFT.AGS
