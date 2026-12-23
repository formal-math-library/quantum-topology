import Canon.Lemmas.ComplementaryLemmas.GenericMap.SlantedFoam

/-!
# A chambering foam with an edge that passes through the side wall

The triangle `x = 0`, `-1 ≤ y ≤ t - 3/2` over the strip `|y| ≤ 1` is a chambering foam.  Its free
edge passes through the side wall `y = -1` at the time `t = 1/2`, which is its only event.

## Main results

* `ComplementaryLemmas.GenericMap.foamSideEvents_slantedSkeleton`: the only exceptional meeting of the
  triangle with the side wall is the point `(0, -1, 1/2)`.
* `ComplementaryLemmas.GenericMap.chamberingEvents_slantedSkeleton`: it is the only event.
* `ComplementaryLemmas.GenericMap.exists_chamberingFoam_slanted`: the triangle is a chambering foam.
-/

open Set Filter Stratified GenericMap
open scoped Topology ContDiff

noncomputable section

namespace ComplementaryLemmas.GenericMap

/-- At each point of the open face there is a horizontal tangent vector that points upwards. -/
theorem exists_mem_tangentConeAt_face {p : Fin 3 → ℝ}
    (hp : p ∈ slantedSkeleton 2 \ slantedSkeleton 1) :
    ∃ c : ℝ, 0 < c ∧ ![0, c, 0] ∈ tangentConeAt ℝ (slantedSkeleton 2 \ slantedSkeleton 1) p := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_slantedSkeleton_diff.1 hp
  refine ⟨(p 2 - 3 / 2 - p 1) / 2, by linarith, mem_tangentConeAt_of_forall_mem fun c hc =>
    mem_slantedSkeleton_diff.2 ?_⟩
  have hc0 := hc.1
  have hc1 := hc.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show p 0 + c * 0 = 0
    rw [h0]; ring
  · show -1 ≤ p 1 + c * ((p 2 - 3 / 2 - p 1) / 2)
    nlinarith
  · show p 1 + c * ((p 2 - 3 / 2 - p 1) / 2) < p 2 + c * 0 - 3 / 2
    nlinarith
  · show p 2 + c * 0 ≤ 1
    rw [mul_zero, add_zero]; exact h3

/-- **The free edge meets the side wall in one point**, and the face is never tangent to it. -/
theorem foamSideEvents_slantedSkeleton :
    foamSideEvents strip slantedSkeleton = {![0, -1, 1 / 2]} := by
  ext p
  rw [mem_singleton_iff]
  constructor
  · rintro (⟨hp, h, -⟩ | ⟨hp, hv⟩)
    · obtain ⟨h0, h1, h2, h3⟩ := mem_slantedSkeleton_one.1 hp
      rw [frontier_strip] at h
      have h : p 1 = -1 ∨ p 1 = 1 := h
      have h4 : p 1 = -1 := h.resolve_right fun h => by linarith
      ext i
      fin_cases i
      exacts [h0, h4, show p 2 = 1 / 2 by linarith]
    · obtain ⟨c, hc, hcv⟩ := exists_mem_tangentConeAt_face hp.1
      exact (hc.ne' (tangentConeAt_side_subset hp.2 (hv _ hcv rfl))).elim
  · rintro rfl
    refine Or.inl ⟨mem_slantedSkeleton_one.2 ⟨rfl, le_rfl,
      show (-1 : ℝ) = 1 / 2 - 3 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩, ?_, mem_univ _⟩
    rw [frontier_strip]
    exact Or.inl rfl

variable (Ψ : Graphic3D strip) [IsEmpty Ψ.Sheet] [IsEmpty Ψ.Arc]

omit [IsEmpty Ψ.Arc] in
/-- A graphic without surfaces has no exceptional crossings. -/
theorem multijetEvents_eq_empty : multijetEvents Ψ.sheet Ψ.arc = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases hp with ⟨g, hg, -⟩ | ⟨σ, -⟩ | ⟨g, -, hg, -⟩
  exacts [isEmptyElim (hg 0).2.2.choose, isEmptyElim σ, isEmptyElim hg.2.2.choose]

/-- The passage of the free edge through the side wall is the only event. -/
theorem chamberingEvents_slantedSkeleton (hpoint : Ψ.point = ∅) :
    chamberingEvents Ψ slantedSkeleton = {![0, -1, 1 / 2]} := by
  have h1 : timeCritical (slantedSkeleton 1 \ slantedSkeleton 0) = ∅ := by
    rw [slantedSkeleton_one_diff]
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨c, hc, hv⟩ := exists_mem_tangentConeAt_edge hp.1
    exact hc (hp.2 _ hv)
  unfold chamberingEvents
  rw [hpoint, multijetEvents_eq_empty, h1, foamSideEvents_slantedSkeleton, slantedSkeleton_zero]
  simp only [iUnion_of_empty, inter_empty, union_empty, Finset.coe_empty, empty_union]

/-- The slices of the triangle are empty before the time `1/2` and segments after it. -/
theorem slice_slantedSkeleton (j : ℕ) {t : ℝ} (ht : t ≤ 1) (y : Fin 2 → ℝ) :
    ![y 0, y 1, t] ∈ slantedSkeleton (j + 1) ↔ 1 / 2 ≤ t ∧ y ∈ barSkeleton (t - 3 / 2) j := by
  rcases j with _ | j
  · rw [zero_add, mem_slantedSkeleton_one, mem_barSkeleton_zero]
    refine ⟨fun h => ⟨?_, h.1, h.2.2.1⟩, fun h => ⟨h.2.1, ?_, h.2.2, ht⟩⟩
    · have h1 : -1 ≤ y 1 := h.2.1
      have h2 : y 1 = t - 3 / 2 := h.2.2.1
      linarith
    · show -1 ≤ y 1
      rw [h.2.2]; linarith
  · rw [mem_slantedSkeleton_add_two, mem_barSkeleton_succ]
    refine ⟨fun h => ⟨?_, h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, ht⟩⟩
    have h1 : -1 ≤ y 1 := h.2.1
    have h2 : y 1 ≤ t - 3 / 2 := h.2.2.1
    linarith

/-- Every member of the filtration of the triangle is compact. -/
theorem isCompact_slantedSkeleton (j : ℕ) : IsCompact (slantedSkeleton j) := by
  have hb : Bornology.IsBounded (Set.pi univ fun _ : Fin 3 => Icc (-1 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).isBounded
  have h0 := continuous_apply (A := fun _ : Fin 3 => ℝ) 0
  have h1 := continuous_apply (A := fun _ : Fin 3 => ℝ) 1
  have h2 := continuous_apply (A := fun _ : Fin 3 => ℝ) 2
  have hbox {q : Fin 3 → ℝ} (hq : q ∈ slantedSkeleton 2) :
      q ∈ Set.pi univ fun _ : Fin 3 => Icc (-1 : ℝ) 1 := by
    obtain ⟨h0, h1, h2, h3⟩ := mem_slantedSkeleton_add_two.1 hq
    intro i _
    fin_cases i
    · exact ⟨by show -1 ≤ q 0; rw [h0]; norm_num, by show q 0 ≤ 1; rw [h0]; norm_num⟩
    · exact ⟨h1, show q 1 ≤ 1 by linarith⟩
    · exact ⟨show -1 ≤ q 2 by linarith, h3⟩
  rcases j with _ | _ | j
  · rw [slantedSkeleton_zero]
    exact isCompact_empty
  · refine Metric.isCompact_of_isClosed_isBounded ?_ (hb.subset fun q hq =>
      hbox (mem_slantedSkeleton_add_two.2 ⟨hq.1, hq.2.1, hq.2.2.1.le, hq.2.2.2⟩))
    exact (isClosed_eq h0 continuous_const).inter ((isClosed_le continuous_const h1).inter
      ((isClosed_eq h1 (h2.sub continuous_const)).inter (isClosed_le h2 continuous_const)))
  · refine Metric.isCompact_of_isClosed_isBounded ?_ (hb.subset fun q hq =>
      hbox (mem_slantedSkeleton_add_two.2 (mem_slantedSkeleton_add_two.1 hq)))
    exact (isClosed_eq h0 continuous_const).inter ((isClosed_le continuous_const h1).inter
      ((isClosed_le h1 (h2.sub continuous_const)).inter (isClosed_le h2 continuous_const)))

/-- Every region has a planar graphic without curves and points. -/
theorem exists_graphic2D_isEmpty (X : Set (Fin 2 → ℝ)) :
    ∃ G : Graphic2D X, IsEmpty G.Curve ∧ G.morse = ∅ ∧ G.cusp = ∅ :=
  ⟨{ Curve := Empty
     curve := fun _ => ∅
     foldIndex := isEmptyElim
     morse := ∅
     morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
     cusp := ∅
     cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
     subset := by simp
     isPreconnected := isEmptyElim
     isLocalGraph := isEmptyElim
     closure_subset := isEmptyElim
     disjoint := isEmptyElim
     disjoint_morse_cusp := by simp
     transverse := isEmptyElim
     no_triple := fun c => isEmptyElim (c 0)
     morse_model := fun p => (Finset.notMem_empty _ p.2).elim
     cusp_model := fun p => (Finset.notMem_empty _ p.2).elim }, (inferInstance : IsEmpty Empty),
    rfl, rfl⟩

/-- **The triangle with a free edge that leaves the strip through its side is a chambering foam**,
for every graphic without surfaces, arcs and points. -/
theorem exists_chamberingFoam_slanted (hpoint : Ψ.point = ∅) :
    ∃ F : ChamberingFoam Ψ, F.skeleton = slantedSkeleton := by
  obtain ⟨G, hG, hmorse, hcusp⟩ := exists_graphic2D_isEmpty strip
  have hjets := multijetEvents_eq_empty Ψ
  have hevents := chamberingEvents_slantedSkeleton Ψ hpoint
  refine ⟨{
    skeleton := slantedSkeleton
    monotone_skeleton := ?_
    skeleton_add_two := fun j => Set.ext fun q => by
      rw [mem_slantedSkeleton_add_two, ← mem_slantedSkeleton_add_two (j := 0)]
    subset := fun q hq => ?_
    locallyConical := isLocallyConicalOn_slantedSkeleton
    disjoint_vertex := by rw [slantedSkeleton_zero]; exact empty_disjoint _
    disjoint_edge := by rw [hjets, hpoint, iUnion_of_empty]; simp
    disjoint_face := by rw [hjets, hpoint]; simp
    disjoint_crossing := fun p _ g _ hg => isEmptyElim hg.2.2.choose
    transverse_edge := isEmptyElim
    transverse_arc := isEmptyElim
    transverse_sheet := isEmptyElim
    edge_isLocalGraph := fun p hp => ⟨2, by decide, fun t => ![0, t - 3 / 2, t], ?_, fun _ => rfl,
      univ, univ_mem, ?_⟩
    face_isLocalGraph := fun p hp => ⟨fun _ => 0, contDiffAt_const, {q | q 1 < q 2 - 3 / 2},
      (isOpen_lt (continuous_apply 1) ((continuous_apply 2).sub continuous_const)).mem_nhds
        (mem_slantedSkeleton_diff.1 hp).2.2.1, ?_⟩
    disjoint_vertex_boundary := by rw [slantedSkeleton_zero]; exact empty_disjoint _
    transverse_edge_side := fun p hp h => ?_
    transverse_edge_end := fun p hp h => ?_
    transverse_face_side := fun p hp h => ?_
    transverse_face_end := fun p hp h => ?_
    foamSideEvents_subset := ?_
    locallyFinite_events := fun x => ⟨univ, univ_mem, by
      rw [hevents, inter_univ]; exact finite_singleton _⟩
    slice := fun t ht hne => ?_
    ck4 := fun p hp => ?_
    cp := fun p hp => ?_
    isCompact_skeleton := isCompact_slantedSkeleton }, rfl⟩
  · refine monotone_nat_of_le_succ fun j => ?_
    rcases j with _ | _ | j
    · rw [slantedSkeleton_zero]
      exact empty_subset _
    · exact fun q hq => mem_slantedSkeleton_add_two.2 ⟨hq.1, hq.2.1, hq.2.2.1.le, hq.2.2.2⟩
    · exact fun q hq => mem_slantedSkeleton_add_two.2 (mem_slantedSkeleton_add_two.1 hq)
  · obtain ⟨-, h1, h2, h3⟩ := mem_slantedSkeleton_add_two.1 hq
    exact ⟨⟨h1, show q 1 ≤ 1 by linarith⟩, by linarith, h3⟩
  · exact contDiffAt_pi.2 fun i => by
      fin_cases i
      exacts [contDiffAt_const, contDiffAt_id.sub contDiffAt_const, contDiffAt_id]
  · rw [slantedSkeleton_one_diff, inter_univ, inter_univ]
    ext q
    rw [mem_slantedSkeleton_one]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨?_, ⟨h1, show q 1 ≤ 1 by linarith⟩, by linarith, h3⟩
      ext i
      fin_cases i
      exacts [h0, h2, rfl]
    · rintro ⟨h, h1, h2⟩
      exact ⟨congrFun h 0, h1.1, congrFun h 1, h2.2⟩
  · ext q
    rw [mem_inter_iff, mem_slantedSkeleton_diff]
    constructor
    · rintro ⟨⟨h0, h1, h2, h3⟩, h⟩
      exact ⟨⟨h0, h⟩, ⟨h1, show q 1 ≤ 1 by linarith⟩, by linarith, h3⟩
    · rintro ⟨⟨h0, h⟩, h1, h2⟩
      exact ⟨⟨h0, h1.1, h, h2.2⟩, h⟩
  · rw [slantedSkeleton_one_diff] at hp h
    obtain ⟨c, hc, hv⟩ := exists_mem_tangentConeAt_edge hp.1
    exact hc (tangentConeAt_side_subset hp.2 (h hv))
  · rw [slantedSkeleton_one_diff] at hp h
    obtain ⟨c, hc, hv⟩ := exists_mem_tangentConeAt_edge hp.1
    exact hc (tangentConeAt_end_subset hp.2 (h hv))
  · obtain ⟨c, hc, hv⟩ := exists_mem_tangentConeAt_face hp.1
    exact hc.ne' (tangentConeAt_side_subset hp.2 (h hv))
  · obtain ⟨h0, h1, h2, h3⟩ := mem_slantedSkeleton_diff.1 hp.1
    have hv : ![0, 0, -((p 2 - 3 / 2 - p 1) / 2)] ∈
        tangentConeAt ℝ (slantedSkeleton 2 \ slantedSkeleton 1) p :=
      mem_tangentConeAt_of_forall_mem fun c hc => mem_slantedSkeleton_diff.2 (by
        have hc0 := hc.1
        have hc1 := hc.2
        refine ⟨?_, ?_, ?_, ?_⟩
        · show p 0 + c * 0 = 0
          rw [h0]; ring
        · show -1 ≤ p 1 + c * 0
          rw [mul_zero, add_zero]; exact h1
        · show p 1 + c * 0 < p 2 + c * -((p 2 - 3 / 2 - p 1) / 2) - 3 / 2
          nlinarith
        · show p 2 + c * -((p 2 - 3 / 2 - p 1) / 2) ≤ 1
          nlinarith)
    have h4 : -((p 2 - 3 / 2 - p 1) / 2) = 0 := tangentConeAt_end_subset hp.2 (h hv)
    linarith
  · rw [foamSideEvents_slantedSkeleton, singleton_subset_iff]
    exact ⟨mem_univ _, show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · have ht2 : t ≠ 1 / 2 := fun h => hne ![0, -1, 1 / 2] (by rw [hevents]; rfl) h.symm
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [iUnion_of_empty, iUnion_of_empty]; rfl
    · rw [hmorse, hcusp, iUnion_of_empty]; simp
    rcases lt_or_gt_of_ne ht2 with h | h
    · obtain ⟨Γ, hΓ⟩ := exists_chamberingGraph_empty G
      refine ⟨Γ, fun j => ?_⟩
      rw [hΓ]
      refine (eq_empty_of_forall_notMem fun y hy => ?_).symm
      exact h.not_ge ((slice_slantedSkeleton j ht.2 y).1 hy).1
    · obtain ⟨Γ, hΓ⟩ := exists_chamberingGraph_bar (a := t - 3 / 2)
        ⟨by linarith, by linarith [ht.2]⟩ G hmorse hcusp
      refine ⟨Γ, fun j => ?_⟩
      rw [hΓ]
      ext y
      exact ⟨fun hy => (slice_slantedSkeleton j ht.2 y).2 ⟨h.le, hy⟩,
        fun hy => ((slice_slantedSkeleton j ht.2 y).1 hy).2⟩
  · have h := LocalModel.mem_skeleton_zero_of_isModelAt_cone hp
    rw [slantedSkeleton_zero] at h
    exact h.elim
  · have h := LocalModel.mem_skeleton_zero_of_isModelAt_cone hp
    rw [slantedSkeleton_zero] at h
    exact h.elim

end ComplementaryLemmas.GenericMap
