/-
The point measures of a domain at the crossings of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.Erase
import Canon.Lemmas.FloerAnalysis.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum

/-!
# Point measures at crossings

For a function on the regions of a pointed diagram the point measure at a crossing may be read in
any crossing chart.  So along an added pair of circles it stays at the old crossings, and at a new
crossing off which the function does not jump across the new circles it is neither `1/4` nor
`3/4`.

## Main results

* `FloerAnalysis.BP.pointMeasureAt_eq_of_chart`: the measure in any chart.
* `FloerAnalysis.BP.PairData.pointMeasureAt_old`: the measures at the old crossings.
* `FloerAnalysis.BP.PairData.pointMeasureAt_new`: those at the new crossings.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- The crossings of a pointed diagram are the common points of the two families. -/
theorem isCrossing_iff (D : PointedDiagram) {p : D.Surface} :
    IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ↔
      p ∈ circleSet D.lower ∩ circleSet D.upper := by
  constructor
  · rintro ⟨c, -, h0, hax⟩
    have h := hax 0 (mem_ball_self one_pos)
    rw [h0] at h
    exact ⟨h.1.2 rfl, h.2.2 rfl⟩
  · intro hp
    obtain ⟨e, ht, hps, he0, -, hax⟩ := exists_crossing_chart D hp univ_mem
    exact ⟨_, CornerChart.isCrossingChart_onUniv ht hps he0 hax⟩

/-- The point measure of a function on the regions is the mean of its values at the quarters of
any crossing chart. -/
theorem pointMeasureAt_eq_of_chart {S : Type*} [TopologicalSpace S] {d : ℕ}
    {a b : Fin d → Set S} {f : S → ℤ}
    (hf : ∀ x ∉ curveUnion a ∪ curveUnion b,
      ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ x, f y = f x) {p : S}
    {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c) :
    pointMeasureAt a b f p = (∑ j, (f (quadrantPoint c j) : ℚ)) / 4 := by
  have hp : IsCrossing a b p := ⟨c, hc⟩
  rw [pointMeasureAt, dif_pos hp]
  obtain ⟨e₁, e₂, h₁, h₂, hflip⟩ :=
    CornerChart.exists_quarterFlip hf (Classical.choose_spec hp) hc
  have hperm := (IND.involutive_quarterFlip h₁ h₂).bijective
  congr 1
  refine Fintype.sum_bijective _ hperm _ _ fun j => ?_
  rw [← hflip j]
  rfl

/-- A function constant near the points off the circles is constant on the regions. -/
theorem eq_on_regions {D : PointedDiagram} {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, f y = f x)
    (x : D.Surface) (_ : x ∉ circleSet D.lower ∪ circleSet D.upper) :
    ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x, f y = f x := fun _ hy =>
  eq_of_mem_connectedComponentIn (U' := (circleSet D.lower ∪ circleSet D.upper)ᶜ)
    (fun q hq => hf q hq) hy

namespace PairData

variable {D : PointedDiagram} (P : PairData D) {g : D.Surface → ℤ}

/-- At an old crossing the point measure of a function without jump along the new circles is that
in the smaller diagram. -/
theorem pointMeasureAt_old (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    pointMeasureAt (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) g p =
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g p := by
  have hpa : p ∉ range P.a := fun h => disjoint_left.1 P.disjoint_new.1 h (Or.inl hp.1)
  have hpb : p ∉ range P.b := fun h => disjoint_left.1 P.disjoint_new.2 h hp.2
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := exists_crossing_chart P.addPair (p := p)
    (by rw [P.circleSet_lower, P.circleSet_upper]; exact ⟨Or.inr hp.1, Or.inr hp.2⟩)
    ((P.isClosed_range.1.union P.isClosed_range.2).isOpen_compl.mem_nhds
      fun h => h.elim hpa hpb)
  have hc := CornerChart.isCrossingChart_onUniv ht hps he0 hax
  have hc' : IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p
      (CornerChart.onUniv e) := by
    refine CornerChart.isCrossingChart_onUniv ht hps he0 fun x hx => ?_
    have hx' := hsub hx
    simp only [mem_compl_iff, mem_union, not_or] at hx'
    have hxax := hax x hx
    rw [P.circleSet_lower, P.circleSet_upper] at hxax
    simpa [hx'.1, hx'.2] using hxax
  rw [pointMeasureAt_eq_of_chart (a := range ∘ P.addPair.lower) (b := range ∘ P.addPair.upper)
      (eq_on_regions (D := P.addPair) fun x hx => hg x (P.compl_subset_compl_old hx)) hc,
    pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper)
      (eq_on_regions hg) hc']

/-- At a crossing with a new circle the point measure of a function with values zero and one
without jump along the new circles is zero, a half or one. -/
theorem pointMeasureAt_new (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (h01 : ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper, g x = 0 ∨ g x = 1)
    {p : D.Surface} (hp : p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper)
    (hp' : p ∉ circleSet D.lower ∩ circleSet D.upper) :
    pointMeasureAt (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) g p ≠ 1 / 4 ∧
      pointMeasureAt (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) g p ≠ 3 / 4 := by
  have hpU : p ∉ circleSet D.upper := by
    intro h
    have h1 := hp.1
    rw [P.circleSet_lower] at h1
    exact h1.elim (fun h1 => disjoint_left.1 P.disjoint_new.1 h1 (Or.inr h)) fun h1 => hp' ⟨h1, h⟩
  -- the two half discs beside the lower circles miss the old circles
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := exists_crossing_chart P.addPair (p := p) hp
    ((isClosed_circleSet D).2.isOpen_compl.mem_nhds hpU)
  have hc := CornerChart.isCrossingChart_onUniv ht hps he0 hax
  have hconst : ∀ K : Set ℂ, Convex ℝ K → K ⊆ ball 0 1 → (∀ z ∈ K, z.im ≠ 0) →
      ∀ z ∈ K, ∀ w ∈ K, g (e.symm z) = g (e.symm w) := by
    intro K hK hKb hKi z hz w hw
    refine eq_of_continuousOn_of_isPreconnected (s := (old (D := D))ᶜ) ?_
      (hK.isPreconnected.image _ (e.symm.continuousOn.mono fun v hv => ?_)) ?_
      (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
    · intro x hx
      exact ((continuousAt_const (y := g x)).congr
        ((hg x hx).mono fun y hy => hy.symm)).continuousWithinAt
    · rw [e.symm_source, ht]; exact hKb hv
    · rintro _ ⟨v, hv, rfl⟩
      have hvt : v ∈ e.target := ht ▸ hKb hv
      rintro (h | h)
      · refine hKi v hv ?_
        have := (hax _ (e.map_target hvt)).1
        rw [e.right_inv hvt, P.circleSet_lower] at this
        exact this.1 (Or.inr h)
      · exact hsub (e.map_target hvt) h
  set m : ZMod 4 → ℂ := fun j => (1 + Complex.I) / 2 * Complex.I ^ j.val
  have hmb : ∀ j, m j ∈ ball (0 : ℂ) 1 := fun j =>
    Manifold3.sector_subset_ball j (CornerChart.middle_mem_sector j)
  have hoff : ∀ j, (quadrantPoint (CornerChart.onUniv e) j : D.Surface) ∉
      circleSet P.addPair.lower ∪ circleSet P.addPair.upper := fun j =>
    (hc.cornerSet_subset j ⟨m j, CornerChart.middle_mem_sector j, rfl⟩).2
  have him : 0 < (m 0).im ∧ 0 < (m 1).im ∧ (m 2).im < 0 ∧ (m 3).im < 0 := by
    norm_num [m, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ]
  have e01 : g (quadrantPoint (CornerChart.onUniv e) 0) =
      g (quadrantPoint (CornerChart.onUniv e) 1) :=
    hconst (ball 0 1 ∩ {z | 0 < z.im}) ((convex_ball _ _).inter (convex_halfSpace_im_gt 0))
      inter_subset_left (fun z hz => ne_of_gt hz.2) (m 0) ⟨hmb 0, him.1⟩ (m 1) ⟨hmb 1, him.2.1⟩
  have e23 : g (quadrantPoint (CornerChart.onUniv e) 2) =
      g (quadrantPoint (CornerChart.onUniv e) 3) :=
    hconst (ball 0 1 ∩ {z | z.im < 0}) ((convex_ball _ _).inter (convex_halfSpace_im_lt 0))
      inter_subset_left (fun z hz => ne_of_lt hz.2) (m 2) ⟨hmb 2, him.2.2.1⟩ (m 3)
      ⟨hmb 3, him.2.2.2⟩
  rw [pointMeasureAt_eq_of_chart (a := range ∘ P.addPair.lower) (b := range ∘ P.addPair.upper)
    (eq_on_regions (D := P.addPair) fun x hx => hg x (P.compl_subset_compl_old hx)) hc,
    show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, e01, e23]
  rcases h01 _ (hoff 1) with h | h <;> rcases h01 _ (hoff 3) with h' | h' <;>
    norm_num [h, h']

end PairData

end FloerAnalysis.BP
