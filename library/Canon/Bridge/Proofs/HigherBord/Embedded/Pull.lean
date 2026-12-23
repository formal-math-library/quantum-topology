import Canon.Bridge.Proofs.HigherBord.Embedded.MidSlice

/-!
# Pulling the times of an element to the midpoints of its intervals

A smooth function of the time which on small intervals moves the times to the midpoints of the two
intervals of an element, and which moves no time out of an interval, gives a path of elements. It
ends where the element is the product with its two slices at the midpoints, and its ends are the
paths from the two objects to the thickenings of these slices.

## Main definitions

* `Canon.Bordism.IsPull`: such functions of the time.
* `Canon.Bordism.IsPull.edge`: the path of elements.

## Main results

* `Canon.Bordism.IsPull.map_vertexMap_edge`: the ends of the path.
-/

open CategoryTheory Simplicial Opposite Set Filter
open scoped ContDiff unitInterval Topology

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {b : SimplexCategory}

/-- In the first half the late weight vanishes, afterwards the early one is full. -/
theorem lateWeight_eq_zero_or (a : I) : lateWeight a = 0 ∨ earlyWeight a = 1 := by
  rcases le_total (2 * (a : ℝ)) 1 with h | h
  · exact .inl (projIcc_of_le_left zero_le_one (by linarith))
  · exact .inr (projIcc_of_right_le zero_le_one h)

variable (v : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len)

/-- The midpoint of an interval of an element. -/
def midOf (i : Fin 2) : ℝ :=
  ((v.intervals 0).lo i (stdSimplex.vertex 0) + (v.intervals 0).hi i (stdSimplex.vertex 0)) / 2

/-- The midpoint lies inside the interval. -/
theorem midOf_mem (i : Fin 2) :
    midOf v i ∈ Ioo ((v.intervals 0).lo i (stdSimplex.vertex 0))
      ((v.intervals 0).hi i (stdSimplex.vertex 0)) := by
  have := (v.intervals 0).lo_lt_hi i (stdSimplex.vertex 0)
  unfold midOf
  constructor <;> linarith

attribute [local instance] Canon.TopologicalSimplex.uniqueZero in
/-- The midpoint of the interval of a vertex is that of the interval of the element. -/
theorem midTime_vertexMap (i : Fin 2) :
    BordismFamilyOfDim.midTime (d := d)
      (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) v) = midOf v i := by
  show ((v.intervals 0).lo i (TopologicalSimplex.map (𝟙 ⦋0⦌) default) +
    (v.intervals 0).hi i (TopologicalSimplex.map (𝟙 ⦋0⦌) default)) / 2 = _
  rw [eq_vertex_zero (TopologicalSimplex.map (𝟙 ⦋0⦌) default)]
  rfl

/-- A smooth function `G` of the time by which the times of `v` can be moved: on the intervals of
`J` it moves them to the midpoints of those of `v`, and it moves no time out of an interval. -/
structure IsPull (G : ℝ → ℝ)
    (J : IntervalGrid (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ G
  /-- The small intervals lie in those of the element. -/
  within : J.Within v.intervals
  /-- On them the times move to the midpoints. -/
  drawn : ∀ (i : Fin 2) (t : ℝ), t ∈ Ioo ((J 0).lo i (stdSimplex.vertex 0))
    ((J 0).hi i (stdSimplex.vertex 0)) → G t = midOf v i - t
  /-- Moved times stay inside an interval. -/
  moved : ∀ t ∈ Ioo ((v.intervals 0).lo 0 (stdSimplex.vertex 0))
      ((v.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)),
    (∃ j : Fin 2, t ∈ Ioo ((v.intervals 0).lo j (stdSimplex.vertex 0))
        ((v.intervals 0).hi j (stdSimplex.vertex 0)) ∧
      t + G t ∈ Ioo ((v.intervals 0).lo j (stdSimplex.vertex 0))
        ((v.intervals 0).hi j (stdSimplex.vertex 0))) ∨ G =ᶠ[𝓝 t] 0

/-- The grid of a pulled element, by the weight `w`. -/
def pulledGrid (J : IntervalGrid (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len)
    (w : C(TopologicalSimplex b.len, I)) : IntervalGrid (stepIndex ⦋1⦌) b.len :=
  (IntervalGrid.reindex (b := ⦋0⦌) v.intervals (fun _ ↦ OrderHom.id)
      (SimplexCategory.const b ⦋0⦌ 0)).combine
    (IntervalGrid.reindex (b := ⦋0⦌) J (fun _ ↦ OrderHom.id) (SimplexCategory.const b ⦋0⦌ 0)) w

/-- The times moved by the weight `μ` times `G`. -/
def pulledTimes (G : ℝ → ℝ) (μ : C(TopologicalSimplex b.len, I))
    (q : ℝ × TopologicalSimplex b.len) : ℝ :=
  q.1 + (μ q.2 : ℝ) * G q.1

variable {v} {G : ℝ → ℝ} {J : IntervalGrid (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len}

/-- The intervals of the pulled grid lie in those of the element. -/
theorem IsPull.pulledGrid_within (h : IsPull v G J) (w : C(TopologicalSimplex b.len, I))
    (j : Fin (stepIndex ⦋1⦌ 0 + 1)) (s : TopologicalSimplex b.len) :
    (v.intervals 0).lo j (stdSimplex.vertex 0) ≤ (pulledGrid v J w 0).lo j s ∧
      (pulledGrid v J w 0).hi j s ≤ (v.intervals 0).hi j (stdSimplex.vertex 0) := by
  have hs : TopologicalSimplex.map (SimplexCategory.const b ⦋0⦌ 0) s = stdSimplex.vertex 0 :=
    eq_vertex_zero _
  obtain ⟨hl, hh⟩ := h.within 0 j (stdSimplex.vertex 0)
  have hl' := mul_le_mul_of_nonneg_left hl (w s).2.1
  have hh' := mul_le_mul_of_nonneg_left hh (w s).2.1
  constructor
  · show _ ≤ (1 - (w s : ℝ)) * (v.intervals 0).lo j (TopologicalSimplex.map _ s) +
      w s * (J 0).lo j (TopologicalSimplex.map _ s)
    rw [hs]
    linarith
  · show (1 - (w s : ℝ)) * (v.intervals 0).hi j (TopologicalSimplex.map _ s) +
      w s * (J 0).hi j (TopologicalSimplex.map _ s) ≤ _
    rw [hs]
    linarith

/-- Times of the box of the pulled grid lie in that of the element. -/
theorem IsPull.mem_box_of_mem_pulledGrid (h : IsPull v G J) (w : C(TopologicalSimplex b.len, I))
    {t : ℝ} {s : TopologicalSimplex b.len}
    (ht : t ∈ Ioo ((pulledGrid v J w 0).lo 0 s)
      ((pulledGrid v J w 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) s)) :
    t ∈ Ioo ((v.intervals 0).lo 0 (stdSimplex.vertex 0))
      ((v.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) :=
  ⟨(h.pulledGrid_within w 0 s).1.trans_lt ht.1,
    ht.2.trans_le (h.pulledGrid_within w _ s).2⟩

/-- A time moved within an interval, moved part of the way, stays in it. -/
theorem add_mul_mem_Ioo {a : I} {l r t g : ℝ} (ht : t ∈ Ioo l r) (hg : t + g ∈ Ioo l r) :
    t + (a : ℝ) * g ∈ Ioo l r := by
  have := (convex_Ioo l r) ht hg (sub_nonneg.2 a.2.2) a.2.1 (sub_add_cancel 1 _)
  simp only [smul_eq_mul] at this
  convert this using 1
  ring

/-- The pulled times can be read on the pulled grid. -/
theorem IsPull.isRetiming (h : IsPull v G J) (w μ : C(TopologicalSimplex b.len, I)) :
    IsRetiming v (pulledGrid v J w) (pulledTimes G μ) := by
  refine ⟨?_, fun t s ht ↦ ?_, fun t s ht h0 ↦ ?_, fun t s j ht hj ↦ ?_⟩
  · exact IsSmoothAlongFibres.of_contDiff_param (g := fun q : ℝ × ℝ ↦ q.1 + q.2 * G q.1)
      (contDiff_fst.add (contDiff_snd.mul (h.smooth.comp contDiff_fst)))
      (φ := fun s ↦ (μ s : ℝ)) (continuous_subtype_val.comp μ.continuous) univ
  · have ht' := h.mem_box_of_mem_pulledGrid w ht
    rcases h.moved t ht' with ⟨j, hj, hj'⟩ | hG
    · obtain ⟨hl, hr⟩ := add_mul_mem_Ioo (a := μ s) hj hj'
      exact ⟨((v.intervals 0).monotone_lo _ (Fin.zero_le j)).trans_lt hl,
        hr.trans_le ((v.intervals 0).monotone_hi _ (Fin.le_last j))⟩
    · simpa [pulledTimes, hG.eq_of_nhds] using ht'
  · rcases h.moved t (h.mem_box_of_mem_pulledGrid w ht) with ⟨j, hj, hj'⟩ | hG
    · exact ⟨j, Ioo_subset_Icc_self (add_mul_mem_Ioo hj hj')⟩
    · refine absurd h0 ?_
      have hd : (fun t ↦ pulledTimes G μ (t, s)) =ᶠ[𝓝 t] id := by
        filter_upwards [hG] with u hu
        simp [pulledTimes, hu]
      show fderiv ℝ (fun t ↦ pulledTimes G μ (t, s)) t 1 ≠ 0
      rw [hd.fderiv_eq, fderiv_id]
      simp
  · rcases h.moved t (h.mem_box_of_mem_pulledGrid w ht) with ⟨j', hj', hj''⟩ | hG
    · exact ⟨j', Ioo_subset_Icc_self (add_mul_mem_Ioo hj' hj'')⟩
    · refine ⟨j, ?_⟩
      obtain ⟨hl, hh⟩ := h.pulledGrid_within w j s
      simpa [pulledTimes, hG.eq_of_nhds] using And.intro (hl.trans hj.1) (hj.2.trans hh)

/-- The pulled element. -/
def IsPull.pulled (h : IsPull v G J) (w μ : C(TopologicalSimplex b.len, I)) :
    BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) b.len :=
  v.retime _ _ (h.isRetiming w μ)

/-- Restricting a pulled element restricts the weights. -/
theorem IsPull.pulled_reindex {c : SimplexCategory} (h : IsPull v G J)
    (w μ : C(TopologicalSimplex c.len, I)) (θ : b ⟶ c) :
    (h.pulled w μ).reindex some (fun _ ↦ OrderHom.id) θ =
      h.pulled (w.comp (TopologicalSimplex.map θ)) (μ.comp (TopologicalSimplex.map θ)) := by
  refine BordismFamilyOfDim.retime_reindex _ _ _ _ (BordismFamilyOfDim.reindex_id v) ?_
    fun t s _ ↦ rfl
  rw [pulledGrid, pulledGrid, IntervalGrid.reindex_combine, IntervalGrid.reindex_reindex,
    IntervalGrid.reindex_reindex,
    SimplexCategory.eq_const_to_zero (θ ≫ SimplexCategory.const c ⦋0⦌ 0)]
  rfl

/-- An element pulled by the weights `0` is itself. -/
theorem IsPull.pulled_of_zero (h : IsPull v G J)
    {w μ : C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, I)} (hw : ∀ s, w s = 0)
    (hμ : ∀ s, μ s = 0) : h.pulled w μ = v := by
  have hgrid : pulledGrid v J w = v.intervals := by
    rw [pulledGrid, IntervalGrid.combine_of_zero _ _ fun s ↦ by simp [hw],
      SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)]
    exact IntervalGrid.reindex_id (a := ⦋0⦌) v.intervals
  have h' := h.isRetiming w μ
  rw [hgrid] at h'
  exact (BordismFamilyOfDim.retime_congr (h' := h') hgrid fun _ _ _ ↦ rfl).trans
    (BordismFamilyOfDim.retime_eq_self h' fun t s ↦ by simp [pulledTimes, hμ])

/-- The element pulled all the way. -/
def IsPull.pulledEnd (h : IsPull v G J) : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌ :=
  h.pulled (b := ⦋0⦌) (.const _ 1) (.const _ 1)

/-- The points of the element pulled all the way. -/
theorem IsPull.mem_pulledEnd (h : IsPull v G J) {p : Point 1 (⦋0⦌ : SimplexCategory).len} :
    p ∈ BordismFamilyOfDim.part (D := d + 1) h.pulledEnd 0 ↔ timeParam p ∈ J.box ∧
      ((p.1.1, fun _ ↦ p.1.2 0 + G (p.1.2 0)), stdSimplex.vertex 0) ∈ v.part 0 := by
  have hgrid : pulledGrid v J (.const (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) 1) = J := by
    rw [pulledGrid, IntervalGrid.combine_of_one _ _ fun _ ↦ rfl,
      SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)]
    exact IntervalGrid.reindex_id (a := ⦋0⦌) J
  refine (BordismFamilyOfDim.mem_retime (h.isRetiming _ _)).trans (and_congr ?_ ?_)
  · rw [hgrid]
  · simp [BordismFamilyOfDim.retimePoint, pulledTimes]

/-- The path of elements which pulls the times. -/
def IsPull.edge (h : IsPull v G J) : SSet.Edge (X := (segalSpaceOne d) _⦋1⦌) v h.pulledEnd :=
  SSet.Edge.mk (h.pulled (b := ⦋1⦌) pathGridWeight pathTimeWeight)
    ((h.pulled_reindex (b := ⦋0⦌) _ _ (SimplexCategory.δ 1)).trans
      (h.pulled_of_zero (fun s ↦ by simp [pathGridWeight, simplexCoord_id_δ])
        fun s ↦ by simp [pathTimeWeight, simplexCoord_id_δ]))
    ((h.pulled_reindex (b := ⦋0⦌) _ _ (SimplexCategory.δ 0)).trans
      (congrArg₂ h.pulled
        (ContinuousMap.ext fun s ↦ by simp [pathGridWeight, simplexCoord_id_δ])
        (ContinuousMap.ext fun s ↦ by simp [pathTimeWeight, simplexCoord_id_δ])))

/-- The small interval at a vertex lies in the interval of the vertex. -/
theorem IsPull.within_vertex (h : IsPull v G J) (i : Fin 2) :
    (J.reindex (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (𝟙 ⦋0⦌)).Within
      (BordismFamilyOfDim.intervals (D := d + 1)
        (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) v)) :=
  h.within.reindex _ _

/-- The ends of the pulling path are the paths to the thickenings of the slices at the
midpoints. -/
theorem IsPull.map_vertexMap_edge (h : IsPull v G J) (i : Fin 2) :
    (h.edge.map ((segalSpaceOne d).vertexMap ⦋1⦌ i)).edge =
      (midPath (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) v) _
        (h.within_vertex i)).edge := by
  let g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  let x : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋0⦌) (⦋0⦌ : SimplexCategory).len :=
    v.reindex some g (𝟙 ⦋0⦌)
  have hgrid : drawnGrid x (J.reindex g (𝟙 ⦋0⦌)) pathGridWeight =
      (pulledGrid v J pathGridWeight).reindex g (𝟙 ⦋1⦌) := by
    funext a
    ext t s <;>
      simp [x, g, drawnGrid, pulledGrid, IntervalGrid.combine, IntervalFamily.combine,
        IntervalGrid.reindex, IntervalFamily.reindex, BordismFamilyOfDim.reindex,
        map_const_eq_vertex, TopologicalSimplex.map_id]
  refine BordismFamilyOfDim.retime_reindex (x := v) (h.isRetiming pathGridWeight pathTimeWeight)
    g (𝟙 ⦋1⦌) (isRetiming_drawnTimes x rfl (h.within_vertex i) _ _) rfl hgrid fun t s ht ↦ ?_
  rw [TopologicalSimplex.map_id, ContinuousMap.id_apply]
  show t + (pathTimeWeight s : ℝ) * (BordismFamilyOfDim.midTime (d := d) x - t) =
    t + (pathTimeWeight s : ℝ) * G t
  rcases lateWeight_eq_zero_or (simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1 s) with h0 | h1
  · simp [show pathTimeWeight s = 0 from h0]
  · have hs : TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) s = stdSimplex.vertex 0 :=
      eq_vertex_zero _
    rw [hgrid] at ht
    replace ht : (1 - (pathGridWeight (TopologicalSimplex.map (𝟙 ⦋1⦌) s) : ℝ)) *
        (v.intervals 0).lo i (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (TopologicalSimplex.map (𝟙 ⦋1⦌) s)) + pathGridWeight (TopologicalSimplex.map (𝟙 ⦋1⦌) s) *
        (J 0).lo i (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (TopologicalSimplex.map (𝟙 ⦋1⦌) s)) < t ∧ t <
        (1 - (pathGridWeight (TopologicalSimplex.map (𝟙 ⦋1⦌) s) : ℝ)) *
        (v.intervals 0).hi i (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (TopologicalSimplex.map (𝟙 ⦋1⦌) s)) + pathGridWeight (TopologicalSimplex.map (𝟙 ⦋1⦌) s) *
        (J 0).hi i (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (TopologicalSimplex.map (𝟙 ⦋1⦌) s)) := ht
    rw [TopologicalSimplex.map_id, ContinuousMap.id_apply, hs,
      show pathGridWeight s = 1 from h1] at ht
    rw [show BordismFamilyOfDim.midTime (d := d) x = midOf v i from midTime_vertexMap v i,
      h.drawn i t (by simpa using ht)]

end Canon.Bordism
