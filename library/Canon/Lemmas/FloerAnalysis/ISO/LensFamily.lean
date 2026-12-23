/-
Bands in which two sets are the core and a graph crossing it twice, and the table of their lenses.
-/
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# Families of lenses

In a family of disjoint positive bands two sets `A` and `B` are, within half width, the cores and
the graphs of `sin / 4`, so every band holds two lenses.  When every point off the two sets and
off the bands of half width is joined to a marked point, and so is every quarter of the crossings
outside the bands, the lenses are all the regions without a marked point.

## Main definitions

* `FloerAnalysis.Isotopy.IsLensFamily`: the bands.

## Main results

* `FloerAnalysis.Isotopy.IsLensFamily.lens_component`: a lens is a component and a disc.
* `FloerAnalysis.Isotopy.IsLensFamily.mem_lens_or_edge`: the other points of a band of half width
  are joined to its edges.
* `FloerAnalysis.Isotopy.IsLensFamily.exists_table`: the table of the regions.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}

/-- In the disjoint positive bands `G` the sets `A` and `B` are, within half width, the cores and
the graphs of `sin / 4`. -/
structure IsLensFamily (A B : Set S) (G : ι → ℝ × ℝ → S) : Prop where
  /-- Each map is a band. -/
  isBand : ∀ i, IsBand (G i)
  /-- The bands are disjoint. -/
  eq_of_apply_eq : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j
  /-- They are positively oriented. -/
  positive : ∀ i, IsPositiveAt (G i) 0
  /-- The first set is the core. -/
  mem_lower_iff : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → (G i p ∈ A ↔ p.2 = 0)
  /-- The second set is the graph. -/
  mem_upper_iff : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → (G i p ∈ B ↔ p.2 = lensHeight p.1)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point of a lens has band coordinates within half width, on the side of the lens. -/
theorem exists_eq_of_mem_lens {G : ℝ × ℝ → S} {s : Bool} {x : S} (h : x ∈ bandLenses G s) :
    ∃ p : ℝ × ℝ, |p.2| < 1 / 2 ∧ G p = x ∧ (s = true → 0 < p.2) ∧ (s = false → p.2 < 0) := by
  cases s with
  | true =>
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, abs_snd_lt_of_mem_lensModel hp, rfl, fun _ => hp.2.1, fun h => nomatch h⟩
  | false =>
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨(p.1 + π, -p.2), by simpa using abs_snd_lt_of_mem_lensModel hp, rfl,
      fun h => (nomatch h), fun _ => neg_neg_of_pos hp.2.1⟩

namespace IsLensFamily

variable {A B : Set S} {G : ι → ℝ × ℝ → S} (h : IsLensFamily A B G)
include h

/-- A lens is a component of the complement of the two sets, and a disc. -/
theorem lens_component [T2Space S] (i : ι) (s : Bool) :
    (∃ x ∈ bandLenses (G i) s, x ∈ (A ∪ B)ᶜ ∧
        connectedComponentIn (A ∪ B)ᶜ x = bandLenses (G i) s) ∧
      Nonempty (bandLenses (G i) s ≃ₜ ball (0 : ℂ) 1) := by
  have hmodel : ((π / 2, 1 / 8) : ℝ × ℝ) ∈ lensModel :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by norm_num, by norm_num [lensHeight]⟩
  cases s with
  | true =>
    refine ⟨⟨_, mem_image_of_mem _ hmodel, ?_⟩, (h.isBand i).nonempty_homeomorph_lens⟩
    obtain ⟨h1, h2⟩ := (h.isBand i).component_lens (h.mem_lower_iff i) (h.mem_upper_iff i)
      (mem_image_of_mem _ hmodel)
    exact ⟨h1 (mem_image_of_mem _ hmodel), h2⟩
  | false =>
    have hA : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (flipBand (G i) p ∈ A ↔ p.2 = 0) := fun p hp =>
      (h.mem_lower_iff i (p.1 + π, -p.2) (by simpa using hp)).trans neg_eq_zero
    have hB : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (flipBand (G i) p ∈ B ↔ p.2 = lensHeight p.1) :=
      fun p hp => by
        refine (h.mem_upper_iff i (p.1 + π, -p.2) (by simpa using hp)).trans ?_
        rw [lensHeight_add_pi, neg_inj]
    refine ⟨⟨_, mem_image_of_mem _ hmodel, ?_⟩, (h.isBand i).flipBand.nonempty_homeomorph_lens⟩
    obtain ⟨h1, h2⟩ := (h.isBand i).flipBand.component_lens hA hB (mem_image_of_mem _ hmodel)
    exact ⟨h1 (mem_image_of_mem _ hmodel), h2⟩

/-- Different names stand for different lenses. -/
theorem lens_injective [T2Space S] : Injective fun c : ι × Bool => bandLenses (G c.1) c.2 := by
  intro ⟨i, s⟩ ⟨j, t⟩ (he : bandLenses (G i) s = bandLenses (G j) t)
  obtain ⟨x, hx, -⟩ := (h.lens_component i s).1
  obtain ⟨p, hp, hpx, hpt, hpf⟩ := exists_eq_of_mem_lens hx
  obtain ⟨q, hq, hqx, hqt, hqf⟩ := exists_eq_of_mem_lens (he ▸ hx)
  have hp1 : |p.2| < 1 := hp.trans (by norm_num)
  have hq1 : |q.2| < 1 := hq.trans (by norm_num)
  obtain rfl := h.eq_of_apply_eq i j p q hp1 hq1 (hpx.trans hqx.symm)
  have h2 := ((h.isBand i).injective p q hp1 hq1 (hpx.trans hqx.symm)).1
  cases s <;> cases t <;> first
    | rfl
    | linarith [hpf rfl, hqt rfl]
    | linarith [hpt rfl, hqf rfl]

/-- A point of a band of half width off the two sets is in a lens of the band or is joined to an
edge of the band. -/
theorem mem_lens_or_edge {i : ι} {p : ℝ × ℝ} (hp : |p.2| < 1 / 2) (hx : G i p ∈ (A ∪ B)ᶜ) :
    (∃ s, G i p ∈ bandLenses (G i) s) ∨
      ∃ u e, |e| = 1 / 2 ∧ G i (u, e) ∈ connectedComponentIn (A ∪ B)ᶜ (G i p) := by
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ Ioc (-π) π, G i (u, p.2) = G i p := by
    have hper : Periodic (fun θ => G i (θ, p.2)) (2 * π) := fun θ => (h.isBand i).periodic θ p.2
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ioc Real.two_pi_pos p.1 (-π)
    exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, he.symm⟩
  rw [← hux] at hx ⊢
  have hy0 : p.2 ≠ 0 := fun h0 => hx (Or.inl ((h.mem_lower_iff i (u, p.2) hp.le).2 h0))
  have hyh : p.2 ≠ lensHeight u := fun h0 => hx (Or.inr ((h.mem_upper_iff i (u, p.2) hp.le).2 h0))
  have hπ : lensHeight u ≠ 0 → |u| < π := fun hne => abs_lt.2 ⟨hu.1, lt_of_le_of_ne hu.2 fun e =>
    hne (by simp [lensHeight, e])⟩
  have hedge : (0 < p.2 ∧ lensHeight u < p.2) ∨ (p.2 < 0 ∧ p.2 < lensHeight u) →
      ∃ v e, |e| = 1 / 2 ∧ G i (v, e) ∈ connectedComponentIn (A ∪ B)ᶜ (G i (u, p.2)) := fun hh =>
    ⟨u, (h.isBand i).exists_edge_mem_component (h.mem_lower_iff i) (h.mem_upper_iff i) hp hh⟩
  rcases lt_or_gt_of_ne hy0 with hy | hy <;> rcases lt_or_gt_of_ne hyh with hl | hl
  · exact Or.inr (hedge (Or.inr ⟨hy, hl⟩))
  · refine Or.inl ⟨false, _, turn_mem_lensModel (y := p.2) (hπ (hl.trans hy).ne) hy hl, ?_⟩
    show G i (u + π + π, - -p.2) = G i (u, p.2)
    rw [neg_neg, add_assoc, ← two_mul, (h.isBand i).periodic]
  · exact Or.inl ⟨true, _, mem_lensModel_of_lt (hπ (hy.trans hl).ne') hy hl, rfl⟩
  · exact Or.inr (hedge (Or.inl ⟨hy, hl⟩))

/-- The corners of the lenses are distinct. -/
theorem corner_injective : Injective fun c : ι × Bool => G c.1 (cornerAngle c.2, 0) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  obtain rfl := h.eq_of_apply_eq i j _ _ (by simp) (by simp) he
  have hpi := Real.pi_pos
  have h1 := (h.isBand i).eq_of_abs_lt (p := (cornerAngle s, 0)) (q := (cornerAngle t, 0))
    (by simp) (by simp) he
    (by cases s <;> cases t <;> simp [cornerAngle, abs_of_pos hpi] <;> linarith)
  cases s <;> cases t <;> simp [cornerAngle, hpi.ne', hpi.ne] at h1 ⊢

/-- In a band of half width the two sets meet exactly in the corners. -/
theorem mem_inter_iff {i : ι} {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2) :
    G i p ∈ A ∩ B ↔ ∃ s, G i (cornerAngle s, 0) = G i p := by
  constructor
  · rintro ⟨hl, hu⟩
    have h0 := (h.mem_lower_iff i p hp).1 hl
    have hs : Real.sin p.1 = 0 := by
      have := (h.mem_upper_iff i p hp).1 hu
      simp only [h0, lensHeight] at this
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine ⟨true, ?_⟩
      rw [show p = (((2 * m : ℤ) : ℝ) * π, 0) from Prod.ext hk.symm h0,
        show ((2 * m : ℤ) : ℝ) * π = 0 + m * (2 * π) by push_cast; ring,
        (h.isBand i).periodic_int]
      rfl
    · refine ⟨false, ?_⟩
      rw [show p = (((2 * m + 1 : ℤ) : ℝ) * π, 0) from Prod.ext hk.symm h0,
        show ((2 * m + 1 : ℤ) : ℝ) * π = π + m * (2 * π) by push_cast; ring,
        (h.isBand i).periodic_int]
      rfl
  · rintro ⟨s, hs⟩
    rw [← hs]
    refine ⟨(h.mem_lower_iff i _ (by norm_num)).2 rfl, (h.mem_upper_iff i _ (by norm_num)).2 ?_⟩
    cases s <;> simp [cornerAngle, lensHeight]

end IsLensFamily

/-- **The table of a family of lenses.**  Let the bands avoid the marked points `W`, let every
point off the curves and off the bands of half width be joined to `W`, and let the crossings
outside the bands be the points `q u`, each with a chart whose quarters are joined to `W`.  Then
the lenses are the regions without a marked point. -/
theorem IsLensFamily.exists_table [RiemannSurface S] {d : ℕ} {a b : Fin d → Set S}
    {G : ι → ℝ × ℝ → S}
    (h : IsLensFamily (curveUnion a) (curveUnion b) G) {W : Set S}
    (hW : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ W)
    (hout : ∀ x ∈ offCurves a b, (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x) →
      ∃ w ∈ W, w ∈ connectedComponentIn (offCurves a b) x)
    {U : Type*} (q : U → S) (hq : Injective q)
    (hqmem : ∀ x, (∃ u, q u = x) ↔ x ∈ curveUnion a ∩ curveUnion b ∧
      ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x)
    (hchart : ∀ u, ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (q u) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ curveUnion a ↔ (Ψ z).im = 0) ∧ (z ∈ curveUnion b ↔ (Ψ z).re = 0)) ∧
      ∀ j, ∃ w ∈ W,
        w ∈ connectedComponentIn (offCurves a b) (quadrantPoint (CornerChart.onUniv Ψ) j)) :
    ∃ T : RegionTable a b W (ι × Bool) ((ι × Bool) ⊕ U),
      (∀ c, T.region c = bandLenses (G c.1) c.2) ∧
      (∀ c, (T.crossing (.inl c) : S) = G c.1 (cornerAngle c.2, 0)) ∧
      (∀ u, (T.crossing (.inr u) : S) = q u) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ u j, T.quarter (.inr u) j = none := by
  have hoff : offCurves a b = (curveUnion a ∪ curveUnion b)ᶜ := rfl
  have hedge : ∀ {x : S} {i : ι} {u e : ℝ}, |e| = 1 / 2 →
      G i (u, e) ∈ connectedComponentIn (offCurves a b) x →
        ∃ w ∈ W, w ∈ connectedComponentIn (offCurves a b) x := by
    intro x i u e he hm
    have h1 : |e| < 1 := he.trans_lt (by norm_num)
    obtain ⟨w, hw, hwx⟩ := hout _ (connectedComponentIn_subset _ _ hm) fun j p hp hpe => by
      obtain rfl := h.eq_of_apply_eq j i p (u, e) (hp.trans (by norm_num)) h1 hpe
      have h2 := ((h.isBand j).injective p (u, e) (hp.trans (by norm_num)) h1 hpe).1
      rw [h2, he] at hp
      exact lt_irrefl _ hp
    exact ⟨w, hw, connectedComponentIn_eq hm ▸ hwx⟩
  choose Ψ hΨ hax hquart using fun c : ι × Bool =>
    (h.isBand c.1).exists_quarterChart (h.mem_lower_iff c.1) (h.mem_upper_iff c.1)
      (h.positive c.1) c.2
  choose Φ hΦ hΦax hΦq using hchart
  have hcross : ∀ x ∈ curveUnion a ∩ curveUnion b,
      ∃ c : (ι × Bool) ⊕ U, Sum.elim (fun c => G c.1 (cornerAngle c.2, 0)) q c = x := fun x hx => by
    by_cases hb : ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x
    · obtain ⟨u, hu⟩ := (hqmem x).2 ⟨hx, hb⟩
      exact ⟨.inr u, hu⟩
    · push Not at hb
      obtain ⟨i, p, hp, rfl⟩ := hb
      obtain ⟨s, hs⟩ := (h.mem_inter_iff hp.le).1 hx
      exact ⟨.inl (i, s), hs⟩
  set cr : (ι × Bool) ⊕ U → S := Sum.elim (fun c => G c.1 (cornerAngle c.2, 0)) q
  have hcr : ∀ c, cr c ∈ curveUnion a ∩ curveUnion b := by
    rintro (c | u)
    exacts [(h.mem_inter_iff (by norm_num)).2 ⟨c.2, rfl⟩, ((hqmem _).1 ⟨u, rfl⟩).1]
  have hinj : Injective cr := Injective.sumElim h.corner_injective hq fun c u he =>
    ((hqmem _).1 ⟨u, rfl⟩).2 c.1 _ (by norm_num) he
  refine ⟨
    { region := fun c => bandLenses (G c.1) c.2
      region_mem := fun c => by
        obtain ⟨x, -, hx, he⟩ := (h.lens_component c.1 c.2).1
        exact ⟨x, hx, he⟩
      region_injective := h.lens_injective
      disc := fun c => (h.lens_component c.1 c.2).2
      disjoint_marked := fun c => disjoint_left.2 fun x hx hw => by
        obtain ⟨p, hp, rfl, -⟩ := exists_eq_of_mem_lens hx
        exact hW c.1 p (hp.trans (by norm_num)) hw
      exists_region := fun x hx hd => by
        have hno : ¬ ∃ w ∈ W, w ∈ connectedComponentIn (offCurves a b) x :=
          fun ⟨w, hw, hwx⟩ => disjoint_left.1 hd hwx hw
        by_cases hb : ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x
        · exact absurd (hout x hx hb) hno
        · push Not at hb
          obtain ⟨i, p, hp, rfl⟩ := hb
          rcases h.mem_lens_or_edge hp hx with ⟨s, hs⟩ | ⟨u, e, he, hm⟩
          · exact ⟨(i, s), hs⟩
          · exact absurd (hedge he hm) hno
      crossing := Equiv.ofBijective (fun c => ⟨cr c, hcr c⟩)
        ⟨fun c c' he => hinj (congrArg Subtype.val he),
          fun x => (hcross x.1 x.2).imp fun c hc => Subtype.ext hc⟩
      chart := Sum.elim Ψ Φ
      straightening := by
        rintro (c | u)
        exacts [hΨ c, hΦ u]
      axes := by
        rintro (c | u)
        exacts [hax c, hΦax u]
      quarter := Sum.elim (fun c j => (lensQuarter c.2 j).map (Prod.mk c.1)) fun _ _ => none
      quarter_some := by
        rintro (c | u) j n hn
        · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hn
          exact (hquart c j).1 t ht
        · exact nomatch hn
      quarter_none := by
        rintro (c | u) j hn
        · obtain ⟨v, e, he, hm⟩ := (hquart c j).2 (Option.map_eq_none_iff.1 hn)
          exact hedge he hm
        · exact hΦq u j },
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end FloerAnalysis.Isotopy
