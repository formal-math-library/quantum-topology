/-
Domains and indices along a stabilisation in the region of the basepoint.
-/
import Canon.Lemmas.BorderedFloer.DomainCorners
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport

/-!
# The index along a stabilisation

A domain of the stabilised diagram that vanishes on the region of the basepoint is a domain of
the old one.  The regions other than that of the basepoint, their corners and their Euler
characteristics are unchanged, and the four quarters at the new crossing lie in the region of the
basepoint.  So the Euler measure, the point measures and the index are unchanged.

## Main definitions

* `BorderedFloer.BaseStabilisation.pullDomain`: the domain on the old surface.

## Main results

* `BorderedFloer.BaseStabilisation.embeddedIndex_eq`: the index is unchanged.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace BorderedFloer

/-- A crossing chart may be shrunk into a given neighbourhood. -/
theorem exists_crossingChart_subset {S : Type*} [TopologicalSpace S] {A B : Set S} {p : S}
    {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : Manifold3.IsCrossingChart univ A B p c) {O : Set S} (hO : O ∈ 𝓝 p) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, Ψ.target = ball 0 1 ∧ p ∈ Ψ.source ∧ Ψ p = 0 ∧ Ψ.source ⊆ O ∧
      ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0) := by
  obtain ⟨ht, h0, hax⟩ := hc
  set φ := (Homeomorph.Set.univ S).symm.toOpenPartialHomeomorph.trans c with hφ
  have hφt : φ.target = ball 0 1 := by simp [hφ, ht]
  have hφs : ∀ z, φ.symm z = ((c.symm z : (univ : Set S)) : S) := fun z => rfl
  have h0t : (0 : ℂ) ∈ φ.target := hφt ▸ mem_ball_self one_pos
  have h0' : φ.symm 0 = p := (hφs 0).trans h0
  have hmem : φ.symm ⁻¹' O ∩ φ.target ∈ 𝓝 (0 : ℂ) :=
    inter_mem ((φ.continuousAt_symm h0t).preimage_mem_nhds (h0'.symm ▸ hO))
      (φ.open_target.mem_nhds h0t)
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hmem
  have hε0 : ((ε : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hε.ne')
  let Ψ : OpenPartialHomeomorph S ℂ := φ.trans
    ((Homeomorph.mulLeft₀ ((ε : ℂ))⁻¹ hε0).toOpenPartialHomeomorph.trans
      (OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball))
  have hΨ : ∀ x, Ψ x = (ε : ℂ)⁻¹ * φ x := fun x => rfl
  have hsrc : ∀ x ∈ Ψ.source, x ∈ φ.source ∧ φ x ∈ ball (0 : ℂ) ε := by
    intro x hx
    simp only [Ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_inter_iff, mem_preimage] at hx
    refine ⟨hx.1, ?_⟩
    have h := mem_ball_zero_iff.1 hx.2
    simp only [Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_mulLeft₀, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε] at h
    rw [mem_ball_zero_iff]
    rwa [inv_mul_eq_div, div_lt_one hε] at h
  have hp : p ∈ φ.source := h0' ▸ φ.map_target h0t
  have hp0 : φ p = 0 := h0' ▸ φ.right_inv h0t
  refine ⟨Ψ, ?_, ?_, by rw [hΨ, hp0, mul_zero], fun x hx => ?_, fun x hx => ?_⟩
  · ext z
    simp only [Ψ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_univ, and_true,
      OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.ofSet_symm,
      OpenPartialHomeomorph.ofSet_apply, Function.comp_apply, id]
    refine ⟨fun h => h.1, fun h => ⟨h, (hεO ?_).2⟩⟩
    rw [mem_ball_zero_iff] at h ⊢
    show ‖(Homeomorph.mulLeft₀ ((ε : ℂ))⁻¹ hε0).symm z‖ < ε
    rw [Homeomorph.mulLeft₀_symm_apply, inv_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε h
  · simp only [Ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_inter_iff, mem_preimage]
    exact ⟨hp, by simp [hp0]⟩
  · obtain ⟨hxs, hxb⟩ := hsrc x hx
    have := (hεO hxb).1
    rwa [mem_preimage, φ.left_inv hxs] at this
  · obtain ⟨hxs, -⟩ := hsrc x hx
    have h := hax (φ x) (hφt ▸ φ.map_source hxs)
    rw [← hφs, φ.left_inv hxs] at h
    rw [hΨ, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simpa [mul_eq_zero, hε.ne'] using h

namespace BaseStabilisation

open FloerAnalysis AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : BaseStabilisation H H')

open Classical in
/-- A function on the stabilised surface read on the old one, zero at the point of the sum. -/
def pullDomain (n : H'.Surface → ℤ) (a : H.Surface) : ℤ :=
  if a ∈ e.map.source then n (e.map a) else 0

/-- Off the point of the sum it has the values of the given function. -/
theorem pullDomain_apply (n : H'.Surface → ℤ) {a : H.Surface} (ha : a ∈ e.map.source) :
    e.pullDomain n a = n (e.map a) :=
  if_pos ha

/-- A region that meets the region of the basepoint lies in it. -/
theorem component_subset_baseRegion (H : AnalyticBorderedDiagram Z) {a : H.Surface}
    (ha : a ∈ H.baseRegion) :
    connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a ⊆ H.baseRegion := by
  obtain ⟨r, hr, har⟩ := mem_iUnion₂.1 ha
  rw [← connectedComponentIn_eq har]
  exact fun b hb => mem_iUnion₂.2 ⟨r, hr, hb⟩

/-- A region off the region of the basepoint lies where the identification is defined. -/
theorem component_subset_source {a : H.Surface} (ha : a ∉ H.baseRegion) :
    connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a ⊆ e.map.source := fun b hb =>
  e.mem_source fun h => ha <| component_subset_baseRegion H h <| by
    rw [← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)

section Measures

variable {n : H'.Surface → ℤ}
  (hn : ∀ a ∉ H'.alphaSet ∪ H'.betaSet,
    ∀ b ∈ connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ a, n b = n a)
  (h0 : ∀ b ∈ H'.baseRegion, n b = 0)
include hn h0

omit hn in
/-- The pulled back function vanishes on the region of the basepoint. -/
theorem pullDomain_baseRegion {a : H.Surface} (ha : a ∈ H.baseRegion) :
    e.pullDomain n a = 0 := by
  by_cases h : a ∈ e.map.source
  · rw [e.pullDomain_apply n h, h0 _ ((e.map_mem_baseRegion_iff h).2 ha)]
  · exact if_neg h

/-- It is constant on the regions. -/
theorem pullDomain_const : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a,
      e.pullDomain n b = e.pullDomain n a := by
  intro a ha b hb
  by_cases hba : a ∈ H.baseRegion
  · rw [e.pullDomain_baseRegion h0 hba,
      e.pullDomain_baseRegion h0 (component_subset_baseRegion H hba hb)]
  · have has := e.mem_source hba
    have hbs := e.component_subset_source hba hb
    rw [e.pullDomain_apply n has, e.pullDomain_apply n hbs]
    refine hn _ (fun h => ha (h.imp (e.map_mem_alphaSet_iff has).1 (e.map_mem_betaSet_iff has).1))
      _ ?_
    rw [e.component_eq ha has]
    exact mem_image_of_mem _ ⟨hb, hbs⟩

omit hn h0

/-- A set meets the curves where its image does. -/
theorem map_mem_curveUnion {a : H.Surface} (ha : a ∈ e.map.source) :
    (e.map a ∈ curveUnion (fun _ : Fin 1 => H'.alphaSet) ↔
        a ∈ curveUnion (fun _ : Fin 1 => H.alphaSet)) ∧
      (e.map a ∈ curveUnion (fun _ : Fin 1 => H'.betaSet) ↔
        a ∈ curveUnion (fun _ : Fin 1 => H.betaSet)) := by
  simp only [curveUnion, iUnion_const]
  exact ⟨e.map_mem_alphaSet_iff ha, e.map_mem_betaSet_iff ha⟩

/-- A chart at a crossing in the domain of the identification is carried to one at the image. -/
theorem isCrossingChart_map {p : H.Surface} {Ψ : OpenPartialHomeomorph H.Surface ℂ}
    (ht : Ψ.target = ball 0 1) (hp : p ∈ Ψ.source) (h0' : Ψ p = 0) (hs : Ψ.source ⊆ e.map.source)
    (hax : ∀ x ∈ Ψ.source, (x ∈ curveUnion (fun _ : Fin 1 => H.alphaSet) ↔ (Ψ x).im = 0) ∧
      (x ∈ curveUnion (fun _ : Fin 1 => H.betaSet) ↔ (Ψ x).re = 0)) :
    Manifold3.IsCrossingChart univ (curveUnion fun _ : Fin 1 => H'.alphaSet)
        (curveUnion fun _ : Fin 1 => H'.betaSet) (e.map p)
        (CornerChart.onUniv (e.map.symm.trans Ψ)) ∧
      ∀ j, quadrantPoint (CornerChart.onUniv (e.map.symm.trans Ψ)) j =
        e.map (quadrantPoint (CornerChart.onUniv Ψ) j) := by
  refine ⟨CornerChart.isCrossingChart_onUniv ?_ ?_ ?_ ?_, fun j => rfl⟩
  · rw [OpenPartialHomeomorph.trans_target, ht, inter_eq_left]
    exact fun z hz => hs (Ψ.map_target (ht ▸ hz))
  · refine ⟨e.map.map_source (hs hp), ?_⟩
    show e.map.symm (e.map p) ∈ Ψ.source
    rwa [e.map.left_inv (hs hp)]
  · show Ψ (e.map.symm (e.map p)) = 0
    rw [e.map.left_inv (hs hp), h0']
  · rintro x ⟨hxt, (hxs : e.map.symm x ∈ Ψ.source)⟩
    have hx : x ∈ e.map.target := hxt
    have hm := e.map_mem_curveUnion (hs hxs)
    rw [e.map.right_inv hx] at hm
    exact ⟨hm.1.trans (hax _ hxs).1, hm.2.trans (hax _ hxs).2⟩

/-- A crossing is off the region of the basepoint. -/
theorem isCrossing_mem (H : AnalyticBorderedDiagram Z) {p : H.Surface}
    (hp : IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p) :
    p ∈ H.alphaSet ∩ H.betaSet := by
  obtain ⟨c, -, h0', hax⟩ := hp
  have h := hax 0 (mem_ball_self one_pos)
  rw [h0'] at h
  simp only [curveUnion, iUnion_const] at h
  exact ⟨h.1.2 rfl, h.2.2 rfl⟩

/-- Old crossings have charts that are carried along. -/
theorem exists_chart_map {p : H.Surface}
    (hp : IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p) :
    ∃ c c', Manifold3.IsCrossingChart univ (curveUnion fun _ : Fin 1 => H.alphaSet)
        (curveUnion fun _ : Fin 1 => H.betaSet) p c ∧
      Manifold3.IsCrossingChart univ (curveUnion fun _ : Fin 1 => H'.alphaSet)
        (curveUnion fun _ : Fin 1 => H'.betaSet) (e.map p) c' ∧
      ∀ j, quadrantPoint c j ∈ e.map.source ∧ quadrantPoint c' j = e.map (quadrantPoint c j) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨Ψ, ht, hps, h0', hsub, hax⟩ := exists_crossingChart_subset hc
    (e.map.open_source.mem_nhds (e.mem_source_of_mem (Or.inl (isCrossing_mem H ⟨c, hc⟩).1)))
  obtain ⟨h1, h2⟩ := e.isCrossingChart_map ht hps h0' hsub hax
  refine ⟨_, _, CornerChart.isCrossingChart_onUniv ht hps h0' hax, h1, fun j => ⟨?_, h2 j⟩⟩
  exact hsub (Ψ.map_target (ht ▸
    Manifold3.sector_subset_ball j (CornerChart.middle_mem_sector j)))

/-- The crossings of the stabilised diagram other than the new one are the old ones. -/
theorem isCrossing_preimage {q : H'.Surface}
    (hq : IsCrossing (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) q)
    (hne : q ≠ e.crossing) : ∃ p,
      IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p ∧
        e.map p = q := by
  have hqn : q ∉ e.newCurves := by
    intro hn
    obtain ⟨hα, hβ⟩ := isCrossing_mem H' hq
    rw [e.alphaSet_eq] at hα
    rw [e.betaSet_eq] at hβ
    refine hne (mem_singleton_iff.1 (e.crossing_eq.subset ⟨hα.resolve_left ?_, hβ.resolve_left ?_⟩))
    all_goals rintro ⟨a, ha, rfl⟩
    exacts [e.map_notMem_newCurves (e.mem_source_of_mem (Or.inl ha)) hn,
      e.map_notMem_newCurves (e.mem_source_of_mem (Or.inr ha)) hn]
  have hqt := e.mem_target hqn
  obtain ⟨c, hc⟩ := hq
  obtain ⟨Ψ, ht, hps, h0', hsub, hax⟩ :=
    exists_crossingChart_subset hc (e.map.open_target.mem_nhds hqt)
  refine ⟨e.map.symm q, ⟨CornerChart.onUniv (e.map.trans Ψ),
    CornerChart.isCrossingChart_onUniv ?_ ?_ ?_ ?_⟩, e.map.right_inv hqt⟩
  · rw [OpenPartialHomeomorph.trans_target, ht, inter_eq_left]
    exact fun z hz => hsub (Ψ.map_target (ht ▸ hz))
  · refine ⟨e.map.map_target hqt, ?_⟩
    show e.map (e.map.symm q) ∈ Ψ.source
    rwa [e.map.right_inv hqt]
  · show Ψ (e.map (e.map.symm q)) = 0
    rw [e.map.right_inv hqt, h0']
  · rintro x ⟨hxs, hxt⟩
    have hm := e.map_mem_curveUnion (show x ∈ e.map.source from hxs)
    exact ⟨hm.1.symm.trans (hax _ hxt).1, hm.2.symm.trans (hax _ hxt).2⟩

/-- The new crossing has a chart all of whose quarters lie in the region of the basepoint. -/
theorem exists_chart_crossing
    (hc : IsCrossing (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) e.crossing) :
    ∃ c, Manifold3.IsCrossingChart univ (curveUnion fun _ : Fin 1 => H'.alphaSet)
        (curveUnion fun _ : Fin 1 => H'.betaSet) e.crossing c ∧
      ∀ j, quadrantPoint c j ∈ H'.baseRegion := by
  obtain ⟨c₀, hc₀⟩ := hc
  obtain ⟨Ψ, ht, hps, h0', hsub, hax⟩ := exists_crossingChart_subset hc₀
    (e.isClosed_image_compl.isOpen_compl.mem_nhds fun h =>
      disjoint_left.1 e.disjoint_image_newCurves h e.crossing_mem_newCurves)
  have hchart := CornerChart.isCrossingChart_onUniv ht hps h0' hax
  refine ⟨_, hchart, fun j => by_contra fun hj => ?_⟩
  have hoff := (hchart.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
  simp only [curveUnion, iUnion_const] at hoff
  rcases e.notMem_baseRegion_iff.1 hj with h | h
  · exact hsub (Ψ.map_target (ht ▸
      Manifold3.sector_subset_ball j (CornerChart.middle_mem_sector j))) h
  · exact hoff (e.curves_eq.symm.subset (Or.inr h))

open Classical in
/-- **Corners.** A region off that of the basepoint keeps its corners. -/
theorem cornerCount_eq {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    (hR' : e.map '' R ∈ regions (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet))
    (hRb : Disjoint R H.baseRegion) :
    cornerCount (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) (e.map '' R) =
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R := by
  let P := {p : H.Surface //
    IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p}
  let P' := {q : H'.Surface //
    IsCrossing (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) q}
  have hRs : R ⊆ e.map.source := fun a ha => e.mem_source (disjoint_left.1 hRb ha)
  have hPs : ∀ p : P, p.1 ∈ e.map.source := fun p =>
    e.mem_source_of_mem (Or.inl (isCrossing_mem H p.2).1)
  choose w w' hw hw' hww using fun p : P => e.exists_chart_map p.2
  let ι : P → P' := fun p => ⟨e.map p.1, _, hw' p⟩
  have hι : Function.Injective ι := fun p p' h =>
    Subtype.ext (e.map.injOn (hPs p) (hPs p') (congrArg Subtype.val h))
  have hsurj : ∀ q : P', q.1 ≠ e.crossing → ∃ p, ι p = q := fun q hq => by
    obtain ⟨p, hp, hpq⟩ := e.isCrossing_preimage q.2 hq
    exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩
  choose c hc using fun q : P' =>
    show ∃ c, Manifold3.IsCrossingChart univ (curveUnion fun _ : Fin 1 => H'.alphaSet)
        (curveUnion fun _ : Fin 1 => H'.betaSet) q.1 c ∧
        (q.1 = e.crossing → ∀ j, quadrantPoint c j ∈ H'.baseRegion) ∧
        ∀ p, ι p = q → c = w' p by
      by_cases hq : q.1 = e.crossing
      · obtain ⟨c, hc, hcj⟩ := e.exists_chart_crossing (hq ▸ q.2)
        exact ⟨c, hq.symm ▸ hc, fun _ => hcj,
          fun p hp => absurd ((congrArg Subtype.val hp).trans hq) (e.map_ne_crossing (hPs p))⟩
      · obtain ⟨p, rfl⟩ := hsurj q hq
        exact ⟨w' p, hw' p, fun h => absurd h hq, fun p' hp' => by rw [hι hp']⟩
  rw [IND.cornerCount_eq_ncard hR' c (fun q => (hc q).1),
    IND.cornerCount_eq_ncard hR w hw,
    ← ncard_image_of_injective _ (hι.prodMap Function.injective_id)]
  congr 1
  ext ⟨q, j⟩
  constructor
  · intro h
    have hq : q.1 ≠ e.crossing := fun hq => by
      obtain ⟨a, ha, hae⟩ := (h : quadrantPoint (c q) j ∈ e.map '' R)
      have hb := (hc q).2.1 hq j
      rw [← hae, e.map_mem_baseRegion_iff (hRs ha)] at hb
      exact disjoint_left.1 hRb ha hb
    obtain ⟨p, rfl⟩ := hsurj q hq
    refine ⟨(p, j), ?_, rfl⟩
    have h' : quadrantPoint (c (ι p)) j ∈ e.map '' R := h
    rw [(hc (ι p)).2.2 p rfl, (hww p j).2] at h'
    exact (e.map_mem_image_iff hRs (hww p j).1).1 h'
  · rintro ⟨⟨p, j⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    show quadrantPoint (c (ι p)) j ∈ e.map '' R
    rw [(hc (ι p)).2.2 p rfl, (hww p j).2]
    exact mem_image_of_mem _ h

include hn h0

/-- **The Euler measure is unchanged.** -/
theorem eulerMeasure_eq :
    FloerAnalysis.eulerMeasure (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) n =
      FloerAnalysis.eulerMeasure (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (e.pullDomain n) := by
  set a₁ := fun _ : Fin 1 => H.alphaSet
  set b₁ := fun _ : Fin 1 => H.betaSet
  have hoff : offCurves a₁ b₁ = (H.alphaSet ∪ H.betaSet)ᶜ := by
    simp only [a₁, b₁, offCurves, curveUnion, iUnion_const]
  have hoff' : offCurves (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) =
      (H'.alphaSet ∪ H'.betaSet)ᶜ := by
    simp only [offCurves, curveUnion, iUnion_const]
  have hmeet : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a ∩ e.map.source).Nonempty := fun a ha => by
    obtain ⟨b, hb, hbne⟩ := DomainCorners.exists_mem_component ha (countable_singleton e.point)
    exact ⟨b, hb, by rwa [e.source_eq]⟩
  have hreg : regions (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) =
      (fun R => e.map '' (R ∩ e.map.source)) '' regions a₁ b₁ := by
    rw [regions, regions, hoff, hoff', image_image]
    ext R'
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ⟨ha, has⟩, rfl⟩ := e.compl_curves_eq.subset hb
      exact ⟨a, ha, (e.component_eq ha has).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hbs⟩ := hmeet a ha
      have hbo := connectedComponentIn_subset _ _ hb
      refine ⟨e.map b, e.compl_curves_eq.symm.subset (mem_image_of_mem _ ⟨hbo, hbs⟩), ?_⟩
      show connectedComponentIn _ _ = _
      rw [e.component_eq hbo hbs, ← connectedComponentIn_eq hb]
  have hinj : InjOn (fun R => e.map '' (R ∩ e.map.source)) (regions a₁ b₁) := by
    rw [regions, hoff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
    obtain ⟨b, hb, hbs⟩ := hmeet a ha
    have hb' := (e.map_mem_image_iff inter_subset_right hbs).1
      (h.subset (mem_image_of_mem e.map ⟨hb, hbs⟩))
    exact (connectedComponentIn_eq hb).trans (connectedComponentIn_eq hb'.1).symm
  rw [FloerAnalysis.eulerMeasure, FloerAnalysis.eulerMeasure, hreg, finsum_mem_image hinj]
  refine finsum_mem_congr rfl fun R hR => ?_
  obtain ⟨a, ha, rfl⟩ := id hR
  rw [hoff] at ha ⊢
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  have hne : R.Nonempty := ⟨a, mem_connectedComponentIn ha⟩
  have hne' : (e.map '' (R ∩ e.map.source)).Nonempty := (hmeet a ha).image _
  have hval : regionValue n (e.map '' (R ∩ e.map.source)) =
      regionValue (e.pullDomain n) R := by
    rw [regionValue, regionValue, dif_pos hne', dif_pos hne]
    obtain ⟨b, ⟨hb, hbs⟩, hbe⟩ := hne'.some_mem
    rw [← hbe, ← e.pullDomain_apply n hbs, e.pullDomain_const hn h0 a ha b hb,
      e.pullDomain_const hn h0 a ha _ hne.some_mem]
  rw [hval]
  by_cases hba : a ∈ H.baseRegion
  · have hz : regionValue (e.pullDomain n) R = 0 := by
      rw [regionValue, dif_pos hne]
      exact e.pullDomain_baseRegion h0 (component_subset_baseRegion H hba hne.some_mem)
    simp [hz]
  · have hRs := e.component_subset_source hba
    have hRb : Disjoint R H.baseRegion := disjoint_left.2 fun b hb hbb => hba <|
      component_subset_baseRegion H hbb <| by
        rw [← connectedComponentIn_eq hb]
        exact mem_connectedComponentIn ha
    have hRmem : R ∈ regions a₁ b₁ := by
      rw [regions, hoff]
      exact ⟨a, ha, rfl⟩
    have hRR : R ∩ e.map.source = R := inter_eq_left.2 hRs
    have hR' : e.map '' R ∈
        regions (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) := by
      rw [hreg]
      exact ⟨R, hRmem, congrArg (image e.map) hRR⟩
    rw [hRR, e.cornerCount_eq hRmem hR' hRb,
      AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
        (e.map.homeomorphOfImageSubsetSource hRs rfl).symm]

/-- The point measure at an old crossing is unchanged. -/
theorem pointMeasureAt_map {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    pointMeasureAt (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) n (e.map p) =
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (e.pullDomain n) p := by
  have hps := e.mem_source_of_mem (Or.inl hp.1)
  by_cases h : IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p
  · obtain ⟨c, c', hc, hc', hcc⟩ := e.exists_chart_map h
    rw [BP.pointMeasureAt_eq_of_chart (by simpa only [curveUnion, iUnion_const] using hn) hc',
      BP.pointMeasureAt_eq_of_chart
        (by simpa only [curveUnion, iUnion_const] using e.pullDomain_const hn h0) hc]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hcc j).2, e.pullDomain_apply n (hcc j).1]
  · rw [pointMeasureAt, pointMeasureAt, dif_neg h, dif_neg]
    intro h'
    obtain ⟨p', hp', he⟩ := e.isCrossing_preimage h' (e.map_ne_crossing hps)
    exact h (e.map.injOn (e.mem_source_of_mem (Or.inl (isCrossing_mem H hp').1)) hps he ▸ hp')

/-- The point measure at the new crossing is zero. -/
theorem pointMeasureAt_crossing :
    pointMeasureAt (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) n e.crossing =
      0 := by
  by_cases h : IsCrossing (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) e.crossing
  · obtain ⟨c, hc, hcj⟩ := e.exists_chart_crossing h
    rw [BP.pointMeasureAt_eq_of_chart (by simpa only [curveUnion, iUnion_const] using hn) hc]
    simp [h0 _ (hcj _)]
  · rw [pointMeasureAt, dif_neg h]

omit hn h0 in
/-- A generator is finite. -/
theorem finite_generator (x : H.Generator) : x.1.Finite := by
  refine (finite_range fun j => (x.2.2.1 j).choose).subset fun a ha => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 ha).2
  exact ⟨j, ((x.2.2.1 j).unique ⟨ha, hj⟩ (x.2.2.1 j).choose_spec.1).symm⟩

omit hn h0 in
/-- The middles of the sectors at the puncture correspond. -/
theorem map_sectorPoint (j : Fin (4 * k + 1)) : e.map (H.sectorPoint j) = H'.sectorPoint j := by
  simp only [sectorPoint, e.angle_eq]
  refine e.map_endChart_symm ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The point measures at a generator are unchanged. -/
theorem pointMeasure_eq (x : H.Generator) :
    (∑ᶠ b ∈ (e.generatorEquiv x).1,
        pointMeasureAt (fun _ : Fin 1 => H'.alphaSet) (fun _ : Fin 1 => H'.betaSet) n b) =
      ∑ᶠ a ∈ x.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (e.pullDomain n) a := by
  have hs : ∀ a ∈ x.1, a ∈ e.map.source := fun a ha => e.mem_source_of_mem (generator_mem x ha)
  rw [e.generatorEquiv_coe,
    finsum_mem_insert _ (a := e.crossing) (s := e.map '' x.1)
      (fun ⟨a, ha, h⟩ => e.map_ne_crossing (hs a ha) h)
      ((finite_generator x).image _),
    e.pointMeasureAt_crossing hn h0, zero_add, finsum_mem_image (e.map.injOn.mono hs)]
  exact finsum_mem_congr rfl fun a ha =>
    e.pointMeasureAt_map hn h0 ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩

/-- **The index is unchanged.** -/
theorem embeddedIndex_eq (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.embeddedIndex (e.generatorEquiv x) (e.generatorEquiv y) n ρs =
      H.embeddedIndex x y (e.pullDomain n) ρs := by
  have hsec : ∀ j, n (H'.sectorPoint j) = e.pullDomain n (H.sectorPoint j) := fun j => by
    rw [← e.map_sectorPoint, e.pullDomain_apply]
    refine e.source_endChart (H.endChart.map_target ?_)
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  simp only [embeddedIndex, AnalyticBorderedDiagram.eulerMeasure, e.eulerMeasure_eq hn h0,
    e.pointMeasure_eq hn h0, hsec]

end Measures

end BaseStabilisation

end BorderedFloer
