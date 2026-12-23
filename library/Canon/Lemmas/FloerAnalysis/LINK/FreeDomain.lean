/-
The domains of the diagram with a small free pair: an old domain and the values in three regions.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairDomain
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.LINK.FreePieces

/-!
# Domains next to a small free pair

A function on the regions of the diagram with the pair is one on the regions of the old diagram,
changed on the lens and on the two bigons.  It has the corners of an old function exactly when
they are those at the old crossings, and at the two common points the sum of its values in the
bigons less that in the lens and that outside says which of the two points are its ends.

## Main definitions

* `FloerAnalysis.Link.freeDomain`: an old function with new values in the three regions.
* `FloerAnalysis.Link.thetaSign`: the coordinate of the point that a truth value stands for.

## Main results

* `FloerAnalysis.Link.exists_eq_freeDomain`: every function on the regions has this form.
* `FloerAnalysis.Link.hasCorners_freeDomain`, `FloerAnalysis.Link.hasCorners_of_freeDomain`: the
  corners.
* `FloerAnalysis.Link.eulerMeasure_freeDomain`, `FloerAnalysis.Link.pointMeasureAt_freeDomain`:
  the measures.
-/

open Set Metric Filter Function Complex Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

/-- The function `g` with the values `v` in the lens and in the two bigons. -/
def freeDomain {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (c : BoundaryCoordinates X 1)
    (τ l : ℝ) (g : X → ℤ) (v : Fin 3 → ℤ) (x : X) : ℤ :=
  g x + ∑ i, (v i - g (c.point 0)) * (freeRegion c τ l i).indicator 1 x

/-- The coordinate of the common point that a truth value stands for. -/
def thetaSign (b : Bool) : ℝ := if b then -1 else 1

/-- The coordinate is `± 1`. -/
theorem thetaSign_sq (b : Bool) : thetaSign b ^ 2 = 1 := by cases b <;> norm_num [thetaSign]

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ}
  {g : D.Surface → ℤ} {v : Fin 3 → ℤ}

/-- Where a function is not changed. -/
theorem freeDomain_of_notMem {x : D.Surface} (hx : ∀ i, x ∉ freeRegion c τ l i) :
    freeDomain c τ l g v x = g x := by
  simp [freeDomain, hx]

variable (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

include hc in
/-- The domain of the coordinate is connected. -/
theorem isPreconnected_source : IsPreconnected (c.coord 0).source := by
  rw [← (c.coord 0).symm_image_target_eq_source, hc]
  exact (convex_ball (0 : ℂ) 4).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)

include hdis in
/-- The domain of the coordinate is off the old circles. -/
theorem source_subset_offCurves :
    (c.coord 0).source ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun _ hx hx' =>
  notMem_of_mem_source hdis hx (Or.inl hx')

include hc hdis in
/-- An old function has one value on the domain of the coordinate. -/
theorem apply_eq_centre (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    {x : D.Surface} (hx : x ∈ (c.coord 0).source) : g x = g (c.point 0) :=
  BP.eq_of_mem_connectedComponentIn (U' := offCurves (range ∘ D.lower) (range ∘ D.upper))
    (fun y hy => hg y hy)
    ((isPreconnected_source hc).subset_connectedComponentIn (c.point_mem 0)
      (source_subset_offCurves hdis) hx)

include hc h hτ in
/-- The three regions lie in the domain of the coordinate. -/
theorem freeRegion_subset_source (i : Fin 3) : freeRegion c τ l i ⊆ (c.coord 0).source := by
  rintro _ ⟨e, he, rfl⟩
  exact freePoint_mem_source hc h
    (freePiece_subset_scaled h hτ i he)

include hc h hτ in
/-- The three regions are disjoint. -/
theorem eq_of_mem_freeRegion {i j : Fin 3} {x : D.Surface} (hi : x ∈ freeRegion c τ l i)
    (hj : x ∈ freeRegion c τ l j) : i = j := by
  obtain ⟨e, he, rfl⟩ := hi
  obtain ⟨e', he', hee⟩ := hj
  have hb : ∀ {i e}, e ∈ freePiece τ i → e ∈ ball (0 : ℂ) (4 / l) := fun {i e} he =>
    freePiece_subset_scaled h hτ i he
  obtain rfl := (isDisc_freePoint hc h.pos).injOn (hb he') (hb he) hee
  exact eq_of_mem_freePiece he he'

include hc hdis h hτ in
/-- The value on a changed region. -/
theorem freeDomain_of_mem (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    {x : D.Surface} {i : Fin 3} (hx : x ∈ freeRegion c τ l i) : freeDomain c τ l g v x = v i := by
  rw [freeDomain, Finset.sum_eq_single i (fun j _ hj => by
      rw [indicator_of_notMem fun hm => hj (eq_of_mem_freeRegion hc h hτ hm hx), mul_zero])
    (by simp), indicator_of_mem hx, apply_eq_centre hc hdis hg
      (freeRegion_subset_source hc h hτ i hx)]
  simp

include hc hdis h hτ in
/-- The changed function is constant near the points off the circles. -/
theorem eventually_freeDomain (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) :
    ∀ x ∉ circleSet (freePairData hc hdis h).addPair.lower ∪
      circleSet (freePairData hc hdis h).addPair.upper,
      ∀ᶠ y in 𝓝 x, freeDomain c τ l g v y = freeDomain c τ l g v x := by
  intro x hx
  filter_upwards [hg x ((freePairData hc hdis h).compl_subset_compl_old hx),
    eventually_all.2 fun i => eventually_indicator_freeRegion hc hdis h hτ i hx] with y hy hyi
  simp only [freeDomain, hy, hyi]

include hτ

/-- **Decomposition.**  A function on the regions of the diagram with the pair is an old one,
changed on the three regions; outside the coordinate it is the old one. -/
theorem exists_eq_freeDomain {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet (freePairData hc hdis h).addPair.lower ∪
      circleSet (freePairData hc hdis h).addPair.upper, ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ (g : D.Surface → ℤ) (v : Fin 3 → ℤ),
      (∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
      ∀ x ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper), f x = freeDomain c τ l g v x := by
  classical
  set F := freePairData hc hdis h
  set U := circleSet F.addPair.lower ∪ circleSet F.addPair.upper
  have hψ := isDisc_freePoint (c := c) hc h.pos
  have hb3 := closedBall_radius_subset h hτ
  have hne : ∀ i, ∃ z, z ∈ freePiece τ i := fun i => by
    obtain ⟨e⟩ := nonempty_homeomorph_freePiece hτ i
    exact ⟨_, (e.symm ⟨0, mem_ball_self one_pos⟩).2⟩
  choose z hz using hne
  -- the value outside both circles in the coordinate
  set c₀ := f (freePoint c l 5) with hc₀
  have hout : ∀ {e : ℂ}, e ∈ ball (0 : ℂ) (4 / l) → 0 < lowerFn τ e → 0 < upperFn τ e →
      f (freePoint c l e) = c₀ := by
    intro e he h1 h2
    have h5 := five_outside h hτ
    refine BP.eq_of_mem_connectedComponentIn (U' := Uᶜ) (fun y hy => hf y hy)
      (((isPreconnected_outside hτ (scale_bounds h hτ).1 (scale_bounds h hτ).2.1).image _
        (hψ.contMDiffOn.continuousOn.mono inter_subset_right)).subset_connectedComponentIn
        (mem_image_of_mem _ h5) ?_ (mem_image_of_mem _ ⟨⟨h1, h2⟩, he⟩))
    rintro _ ⟨e', ⟨⟨h1', h2'⟩, he'⟩, rfl⟩
    exact (freePoint_notMem_iff hc hdis h hτ he').2 ⟨h1'.ne', h2'.ne'⟩
  set g : D.Surface → ℤ := fun x => if x ∈ (c.coord 0).source then c₀ else f x with hg
  have hgs : g (c.point 0) = c₀ := if_pos (c.point_mem 0)
  have hgl : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x := by
    intro x hx
    by_cases hs : x ∈ (c.coord 0).source
    · filter_upwards [(c.coord 0).open_source.mem_nhds hs] with y hy
      simp [hg, hy, hs]
    set K := freePoint c l '' closedBall 0 (3 / τ)
    have hKs : K ⊆ (c.coord 0).source := image_subset_iff.2 fun e he =>
      freePoint_mem_source hc h (hb3 he)
    have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) (3 / τ)).image_of_continuousOn
      (hψ.contMDiffOn.continuousOn.mono hb3)).isClosed
    have hxK : x ∉ K := fun hk => hs (hKs hk)
    have hxU : x ∉ U := by
      have hab : range F.a ∪ range F.b ⊆ (c.coord 0).source :=
        union_subset (range_subset_source hc h).1 (range_subset_source hc h).2
      rintro (hu | hu)
      · rw [F.circleSet_lower] at hu
        exact hu.elim (fun ha => hs (hab (Or.inl ha))) fun ho => hx (Or.inl ho)
      · rw [F.circleSet_upper] at hu
        exact hu.elim (fun ha => hs (hab (Or.inr ha))) fun ho => hx (Or.inr ho)
    filter_upwards [hf x hxU, hK.isOpen_compl.mem_nhds hxK] with y hy hyK
    simp only [hg, if_neg hs]
    split_ifs with hys
    · obtain ⟨e, he, rfl⟩ := exists_freePoint_eq hc h hys
      have hn : 3 / τ < ‖e‖ := not_le.1 fun hn => hyK ⟨e, mem_closedBall_zero_iff.2 hn, rfl⟩
      have hle := (scale_bounds h hτ).1
      rw [← hy, hout he (not_le.1 fun hl => (norm_lt_radius hτ hle (Or.inl hl)).not_gt hn)
        (not_le.1 fun hu => (norm_lt_radius hτ hle (Or.inr hu)).not_gt hn)]
    · exact hy
  refine ⟨g, fun i => f (freePoint c l (z i)), hgl, fun x hx => ?_⟩
  by_cases hs : x ∈ (c.coord 0).source
  · obtain ⟨e, he, rfl⟩ := exists_freePoint_eq hc h hs
    obtain ⟨h1, h2⟩ := (freePoint_notMem_iff hc hdis h hτ he).1 hx
    rcases mem_freePiece_or_pos h1 h2 with ⟨i, hi⟩ | ⟨h1, h2⟩
    · have hR := freeRegion_mem_regions hc hdis h hτ i
      obtain ⟨x₀, -, hx₀⟩ := hR
      have hm : ∀ {y}, y ∈ freeRegion c τ l i → f y = f x₀ := fun {y} hy => by
        rw [← hx₀] at hy
        exact BP.eq_of_mem_connectedComponentIn (U' := Uᶜ) (fun y hy => hf y hy) hy
      rw [freeDomain_of_mem hc hdis h hτ hgl (i := i) (mem_image_of_mem _ hi),
        hm (mem_image_of_mem _ hi), hm (mem_image_of_mem _ (hz i))]
    · have hn : ∀ i, freePoint c l e ∉ freeRegion c τ l i := by
        rintro i ⟨e', he', hee⟩
        obtain rfl := hψ.injOn
          (freePiece_subset_scaled h hτ i he') he hee
        obtain ⟨a, b⟩ := he'
        fin_cases i <;> simp [freeSign] at a b <;> linarith
      rw [freeDomain_of_notMem hn, hout he h1 h2]
      simp [hg, hs]
  · rw [freeDomain_of_notMem fun i hi => hs (freeRegion_subset_source hc h hτ i hi)]
    exact (if_neg hs).symm

/-! ### The corners -/

include hc h hτ in
/-- The common points are in the domain of the coordinate. -/
theorem freePoint_thetaSign_mem (b : Bool) :
    freePoint c l (thetaSign b) ∈ (c.coord 0).source :=
  freePoint_mem_source hc h (sign_mem_ball h hτ (thetaSign_sq b))

omit hτ in
/-- The generators with the coordinate of the new point. -/
theorem coe_freeGenerators' (x : D.Generator) (b : Bool) :
    (freeGenerators hc hdis h (x, b) : SymmetricProductSpace D.Surface (D.d + 1)) =
      appendPoint ((x : SymmetricProductSpace D.Surface D.d), freePoint c l (thetaSign b)) := by
  rw [coe_freeGenerators]
  cases b <;> simp [thetaSign]

include hc h hτ in
/-- The two common points are different. -/
theorem freePoint_thetaSign_injective : Injective fun b => freePoint c l (thetaSign b) := by
  intro a b hab
  have hm := fun b => sign_mem_ball h hτ (thetaSign_sq b)
  have := ofReal_injective ((isDisc_freePoint hc h.pos).injOn (hm a) (hm b) hab)
  cases a <;> cases b <;> first | rfl | norm_num [thetaSign] at this

open Classical in
/-- A generator of the diagram with the pair contains the common point it stands for, once. -/
theorem count_points_freeGenerators (x : D.Generator) (a s : Bool) :
    (points (freeGenerators hc hdis h (x, a)).1).count (freePoint c l (thetaSign s)) =
      if s = a then 1 else 0 := by
  rw [coe_freeGenerators', BP.count_points_appendPoint,
    (freePairData hc hdis h).count_points_eq_zero x ?_, zero_add]
  · exact if_congr ⟨fun e => freePoint_thetaSign_injective hc h hτ e, fun e => e ▸ rfl⟩ rfl rfl
  · obtain ⟨h1, -⟩ := freePoint_mem_crossings hc hdis h hτ (thetaSign_sq s)
    rw [(freePairData hc hdis h).circleSet_lower] at h1
    exact Or.inl (h1.resolve_right fun ho =>
      notMem_of_mem_source hdis (freePoint_thetaSign_mem hc h hτ s) (Or.inl (Or.inl ho)))

/-- **The alternating sum at a common point.** -/
theorem exists_chart_alternatingSum (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (v : Fin 3 → ℤ) (s : Bool) :
    ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ,
      IsStraightening 1 (freePoint c l (thetaSign s)) Ψ ∧
      (∀ x ∈ Ψ.source,
        (x ∈ circleSet (freePairData hc hdis h).addPair.lower ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet (freePairData hc hdis h).addPair.upper ↔ (Ψ x).re = 0)) ∧
      CornerChart.alternatingSum (freeDomain c τ l g v) (CornerChart.onUniv Ψ) =
        (if s then -1 else 1) * (g (c.point 0) + v 0 - v 1 - v 2) := by
  classical
  obtain ⟨Ψ, hΨ, hax, hq⟩ := exists_freeChart hc hdis h hτ (thetaSign_sq s)
  refine ⟨Ψ, hΨ, hax, ?_⟩
  have hval : ∀ j, freeDomain c τ l g v (quadrantPoint (CornerChart.onUniv Ψ) j) =
      g (c.point 0) + ∑ i, (v i - g (c.point 0)) *
        if 0 < (freeSign i).1 * ((-1 : ℝ) ^ ((j.val + 1) / 2) * thetaSign s) ∧
          0 < (freeSign i).2 * (-1 : ℝ) ^ (j.val / 2) then 1 else 0 := fun j => by
    rw [freeDomain, apply_eq_centre hc hdis hg (hq j).1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [indicator_apply]
    exact congrArg _ (if_congr ((hq j).2 i) rfl rfl)
  simp only [CornerChart.alternatingSum, hval, Fin.sum_univ_three, freeSign, thetaSign,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    ZMod.val_zero, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl]
  cases s <;> norm_num <;> ring

/-- At an old crossing there is a straightening chart off the closed disc of radius `3 / τ` that is
one for both diagrams, on which the changed function is the old one. -/
theorem exists_chart_old {p : D.Surface} (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 p Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ circleSet D.lower ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet D.upper ↔ (Ψ x).re = 0)) ∧
      (∀ x ∈ Ψ.source,
        (x ∈ circleSet (freePairData hc hdis h).addPair.lower ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet (freePairData hc hdis h).addPair.upper ↔ (Ψ x).re = 0)) ∧
      ∀ x ∈ Ψ.source, ∀ i, x ∉ freeRegion c τ l i := by
  set F := freePairData hc hdis h
  set K := freePoint c l '' closedBall 0 (3 / τ)
  have hb3 := closedBall_radius_subset h hτ
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) (3 / τ)).image_of_continuousOn
    ((isDisc_freePoint hc h.pos).contMDiffOn.continuousOn.mono hb3)).isClosed
  have hps : p ∉ (c.coord 0).source := fun hs => notMem_of_mem_source hdis hs (Or.inl (Or.inl hp.1))
  have hn : p ∉ range F.a ∪ range F.b := fun hm => hps (hm.elim
    (fun ha => (range_subset_source hc h).1 ha) fun hb => (range_subset_source hc h).2 hb)
  obtain ⟨Ψ, hΨ, hsub, hax⟩ := BP.exists_straightening_chart D hp
    (((F.isClosed_range.1.union F.isClosed_range.2).union hK).isOpen_compl.mem_nhds (by
      rintro (hm | ⟨e, he, rfl⟩)
      exacts [hn hm, hps (freePoint_mem_source hc h (hb3 he))]))
  refine ⟨Ψ, hΨ, hax, fun x hx => ?_, fun x hx i hi => hsub hx (Or.inr
    (image_mono (freePiece_subset_closedBall h hτ i) hi))⟩
  have hx' := hsub hx
  simp only [mem_compl_iff, mem_union, not_or] at hx'
  rw [F.circleSet_lower, F.circleSet_upper]
  simpa [hx'.1.1, hx'.1.2] using hax x hx

/-- A crossing of the diagram with the pair is one of the common points or an old crossing. -/
theorem exists_thetaSign_or_mem_old {p : D.Surface}
    (hp : p ∈ circleSet (freePairData hc hdis h).addPair.lower ∩
      circleSet (freePairData hc hdis h).addPair.upper) :
    (∃ s, p = freePoint c l (thetaSign s)) ∨
      (p ∈ circleSet D.lower ∩ circleSet D.upper ∧ p ∉ (c.coord 0).source) := by
  rcases eq_or_notMem_source hc hdis h hτ hp with rfl | rfl | hs
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inl ⟨true, rfl⟩
  · obtain ⟨h1, h2⟩ := hp
    rw [(freePairData hc hdis h).circleSet_lower] at h1
    rw [(freePairData hc hdis h).circleSet_upper] at h2
    exact Or.inr ⟨⟨h1.resolve_left fun ha => hs ((range_subset_source hc h).1 ha),
      h2.resolve_left fun hb => hs ((range_subset_source hc h).2 hb)⟩, hs⟩

/-- **The corners of a changed function.**  They are those of two generators when the old function
has the old ones and the values in the bigons sum to that in the lens and that outside, one more
or less as the common points of the ends differ. -/
theorem hasCorners_freeDomain (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    {x y : D.Generator} {a b : Bool}
    (hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g x.1 y.1)
    (hv : v 1 + v 2 = g (c.point 0) + v 0 + a.toNat - b.toNat) :
    DomainBoundary.HasCorners (circleSet (freePairData hc hdis h).addPair.lower)
      (circleSet (freePairData hc hdis h).addPair.upper) (freeDomain c τ l g v)
      (freeGenerators hc hdis h (x, a)).1 (freeGenerators hc hdis h (y, b)).1 := by
  classical
  intro p hp
  rcases exists_thetaSign_or_mem_old hc hdis h hτ hp with ⟨s, rfl⟩ | ⟨hp', hps⟩
  · obtain ⟨Ψ, hΨ, hax, halt⟩ := exists_chart_alternatingSum hc hdis h hτ hg v s
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [halt, count_points_freeGenerators hc hdis h hτ,
      count_points_freeGenerators hc hdis h hτ]
    cases s <;> cases a <;> cases b <;> simp at hv ⊢ <;> omega
  · obtain ⟨Ψ, hΨ, hax, hax', hoff⟩ := exists_chart_old hc hdis h hτ hp'
    refine ⟨Ψ, hΨ, hax', ?_⟩
    have hval : ∀ j, freeDomain c τ l g v (quadrantPoint (CornerChart.onUniv Ψ) j) =
        g (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => freeDomain_of_notMem (hoff _ (by
      rw [quadrantPoint, CornerChart.onUniv_symm_apply]
      exact Ψ.map_target (hΨ.target_eq ▸
        sector_subset_ball j (CornerChart.middle_mem_sector j))))
    have halt := hK.alternatingSum_eq (BP.eq_on_regions hg) hp' one_ne_zero hΨ hax
    simp only [CornerChart.alternatingSum] at halt ⊢
    have hne : ∀ s, p ≠ freePoint c l (thetaSign s) := fun s e =>
      hps (e ▸ freePoint_thetaSign_mem hc h hτ s)
    simp only [coe_freeGenerators', BP.count_points_appendPoint, if_neg (hne _), add_zero, hval]
    exact halt

/-- **The old corners and the relation of the values** of a changed function with given corners,
at two tuples that agree with old ones at the old crossings. -/
theorem hasCorners_of_freeDomain (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    {x' y' : SymmetricProductSpace D.Surface (D.d + 1)}
    (hK : DomainBoundary.HasCorners (circleSet (freePairData hc hdis h).addPair.lower)
      (circleSet (freePairData hc hdis h).addPair.upper) (freeDomain c τ l g v) x' y') :
    (∀ {x y : SymmetricProductSpace D.Surface D.d},
      (open Classical in ∀ p ∈ circleSet D.lower ∩ circleSet D.upper,
        ((points x').count p : ℤ) - (points y').count p =
          (points x).count p - (points y).count p) →
      DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g x y) ∧
    open Classical in
    g (c.point 0) + v 0 - v 1 - v 2 =
      ((points x').count (freePoint c l (thetaSign false)) : ℤ) -
        (points y').count (freePoint c l (thetaSign false)) := by
  classical
  have hreg := BP.eq_on_regions (D := (freePairData hc hdis h).addPair)
    (eventually_freeDomain hc hdis h hτ (v := v) hg)
  constructor
  · intro x y hxy p hp
    obtain ⟨Ψ, hΨ, hax, hax', hoff⟩ := exists_chart_old hc hdis h hτ hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hpF : p ∈ circleSet (freePairData hc hdis h).addPair.lower ∩
        circleSet (freePairData hc hdis h).addPair.upper := by
      rw [(freePairData hc hdis h).circleSet_lower, (freePairData hc hdis h).circleSet_upper]
      exact ⟨Or.inr hp.1, Or.inr hp.2⟩
    have halt := hK.alternatingSum_eq hreg hpF one_ne_zero hΨ hax'
    have hval : ∀ j, freeDomain c τ l g v (quadrantPoint (CornerChart.onUniv Ψ) j) =
        g (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => freeDomain_of_notMem (hoff _ (by
      rw [quadrantPoint, CornerChart.onUniv_symm_apply]
      exact Ψ.map_target (hΨ.target_eq ▸
        sector_subset_ball j (CornerChart.middle_mem_sector j))))
    simp only [CornerChart.alternatingSum, hval] at halt
    simp only [CornerChart.alternatingSum]
    rw [halt, hxy p hp]
  · obtain ⟨Ψ, hΨ, hax, halt⟩ := exists_chart_alternatingSum hc hdis h hτ hg v false
    have h0 := hK.alternatingSum_eq hreg (freePoint_mem_crossings hc hdis h hτ (thetaSign_sq false))
      one_ne_zero hΨ hax
    rw [halt] at h0
    simpa using h0

/-! ### The measures -/

/-- **The Euler measure of a changed function.** -/
theorem eulerMeasure_freeDomain (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (v : Fin 3 → ℤ) :
    eulerMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) (freeDomain c τ l g v) =
    eulerMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) g +
      ((∑ i, (v i - g (c.point 0)) : ℤ) : ℚ) / 2 := by
  classical
  set F := (freePairData hc hdis h).addPair
  have hreg : ∀ {f : D.Surface → ℤ},
      (∀ x ∉ circleSet F.lower ∪ circleSet F.upper, ∀ᶠ y in 𝓝 x, f y = f x) →
      ∀ R ∈ regions (range ∘ F.lower) (range ∘ F.upper), ∀ s ∈ R, f s = regionValue f R :=
    fun {f} hf R hR s hs => by
      obtain ⟨p, hp, rfl⟩ := hR
      have hne :
          (connectedComponentIn (offCurves (range ∘ F.lower) (range ∘ F.upper)) p).Nonempty :=
        ⟨s, hs⟩
      rw [regionValue, dif_pos hne, BP.eq_on_regions (D := F) hf p hp s hs,
        BP.eq_on_regions (D := F) hf p hp _ hne.some_mem]
  have key : ∀ t : Finset (Fin 3),
      (∀ x ∉ circleSet F.lower ∪ circleSet F.upper, ∀ᶠ y in 𝓝 x,
        (fun q => g q + ∑ i ∈ t, (v i - g (c.point 0)) * (freeRegion c τ l i).indicator 1 q) y =
        (fun q => g q + ∑ i ∈ t, (v i - g (c.point 0)) * (freeRegion c τ l i).indicator 1 q) x) ∧
      eulerMeasure (range ∘ F.lower) (range ∘ F.upper)
        (fun q => g q + ∑ i ∈ t, (v i - g (c.point 0)) * (freeRegion c τ l i).indicator 1 q) =
      eulerMeasure (range ∘ F.lower) (range ∘ F.upper) g +
        ((∑ i ∈ t, (v i - g (c.point 0)) : ℤ) : ℚ) / 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero, Int.cast_zero, zero_div]
      exact ⟨fun x hx => hg x ((freePairData hc hdis h).compl_subset_compl_old hx), trivial⟩
    | insert i t hi ih =>
      have hf : (fun q => g q + ∑ j ∈ insert i t,
          (v j - g (c.point 0)) * (freeRegion c τ l j).indicator 1 q) =
          (1 : ℤ) • (fun q => g q + ∑ j ∈ t,
            (v j - g (c.point 0)) * (freeRegion c τ l j).indicator 1 q) +
          (v i - g (c.point 0)) • (freeRegion c τ l i).indicator 1 := funext fun q => by
        simp [Finset.sum_insert hi]; ring
      refine ⟨fun x hx => ?_, ?_⟩
      · filter_upwards [ih.1 x hx, eventually_indicator_freeRegion hc hdis h hτ i hx] with y hy hy'
        simp only [Finset.sum_insert hi, hy']
        linarith
      · rw [hf, HS.eulerMeasure_combination F.isCurveFamily_lower F.isCurveFamily_upper F.crosses
          F.contMDiff_lower F.contMDiff_upper (hreg ih.1)
          (hreg fun x hx => eventually_indicator_freeRegion hc hdis h hτ i hx), ih.2,
          eulerMeasure_freeRegion hc hdis h hτ, Finset.sum_insert hi]
        push_cast
        ring
  exact (key Finset.univ).2

/-- **The point measure of a changed function.** -/
theorem pointMeasureAt_freeDomain (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (v : Fin 3 → ℤ) (s : Bool) :
    pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) (freeDomain c τ l g v)
      (freePoint c l (thetaSign s)) =
        g (c.point 0) + ((∑ i, (v i - g (c.point 0)) : ℤ) : ℚ) / 4 ∧
    ∀ p ∈ circleSet D.lower ∩ circleSet D.upper,
      pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) (freeDomain c τ l g v) p =
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g p := by
  classical
  set F := freePairData hc hdis h
  have hlin : ∀ p, pointMeasureAt (range ∘ F.addPair.lower) (range ∘ F.addPair.upper)
      (freeDomain c τ l g v) p =
      pointMeasureAt (range ∘ F.addPair.lower) (range ∘ F.addPair.upper) g p +
        ∑ i, ((v i - g (c.point 0) : ℤ) : ℚ) *
          pointMeasureAt (range ∘ F.addPair.lower) (range ∘ F.addPair.upper)
            ((freeRegion c τ l i).indicator 1) p := fun p => by
    unfold pointMeasureAt
    split_ifs with hp
    · simp only [freeDomain, Int.cast_add, Int.cast_sum, Int.cast_mul, Finset.sum_add_distrib,
        mul_div_assoc', Finset.mul_sum, ← Finset.sum_div, add_div]
      rw [Finset.sum_comm]
    · simp
  refine ⟨?_, fun p hp => ?_⟩
  · rw [hlin]
    obtain ⟨Ψ, hΨ, hax, hq⟩ := exists_freeChart hc hdis h hτ (thetaSign_sq s)
    rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ F.addPair.lower)
      (b := range ∘ F.addPair.upper)
      (BP.eq_on_regions (D := F.addPair) fun x hx => hg x (F.compl_subset_compl_old hx))
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
    simp only [apply_eq_centre hc hdis hg (hq _).1, F,
      pointMeasureAt_freeRegion hc hdis h hτ _ (thetaSign_sq s)]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Int.cast_sum, Finset.sum_div]
    push_cast
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hlin, F.pointMeasureAt_old hg hp]
    have hps : p ∉ (c.coord 0).source := fun hs =>
      notMem_of_mem_source hdis hs (Or.inl (Or.inl hp.1))
    have hpF : p ∈ circleSet F.addPair.lower ∩ circleSet F.addPair.upper := by
      rw [F.circleSet_lower, F.circleSet_upper]
      exact ⟨Or.inr hp.1, Or.inr hp.2⟩
    simp [F, pointMeasureAt_freeRegion_eq_zero hc hdis h hτ _ hpF hps]

end FloerAnalysis.Link

end
