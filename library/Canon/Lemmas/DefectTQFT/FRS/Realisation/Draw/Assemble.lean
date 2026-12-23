/-
The outer part drawn from the contents of all discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.AssemblyFringe

/-!
# Outer parts from contents

Contents of the discs at all vertices and edges of a divided net, joined along its segments,
are an outer part of a drawing along the net.

## Main results

* `DefectTQFT.FRS.exists_isOuterPart_of_contents`: contents of all discs give an outer part.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier}
  {n : X.carrier → ℕ} {θ : ∀ q, Fin (n q) → ℝ → ℝ} {t : X.Bulk → ℝ → ℝ} {ε : ℝ}
  {K₁ : Network X}

namespace Assembly

variable (S : Assembly P G V E disc n θ t ε K₁)
include S

/-- A point of an inner ribbon is over the open disc of its part. -/
theorem core_mem_reach (i : ↥(V ∪ E)) (r : (S.content i).part.Inner) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (S.content i).part.core r s ∈ P.reach (disc i.1).openPart :=
  ((S.content i).image_subset ((S.content i).part.core_mem_image r hs)).1

/-- A part meets only the region over its own disc. -/
theorem place_eq_of_mem_reach {i i' : ↥(V ∪ E)} {x : X.carrier}
    (h : x ∈ P.reach (disc i.1).openPart) (h' : x ∈ P.reach (disc i'.1).carrier) : i = i' :=
  Subtype.ext (by_contra fun hne => (P.disjoint_reach ((S.apart i.1 i.2 i'.1 i'.2 hne).mono_left
    (disc i.1).openPart_subset_carrier)).notMem_of_mem_left h h')

/-- The ribbons of `A` begin at the vertices. -/
theorem starts {q : X.carrier} (hq : q ∈ V) (r : Fin S.network.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : (S.network.strand r s).1 ∈
      P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart))
    (hd : 1 < P.depth (S.network.strand r s).1) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hle : s' ≤ s) : (S.network.strand r s').1 ∈ P.reach (disc q).carrier := by
  set i : ↥(V ∪ E) := ⟨q, Or.inl hq⟩
  obtain ⟨y, ⟨hy, -⟩, he⟩ := hx
  rcases S.ribbon_cases r with ⟨i', r₀, rfl⟩ | ⟨σ, rfl⟩
  · rw [S.strand_innerRibbon] at he hd ⊢
    obtain rfl : i' = i := S.place_eq_of_mem_reach (S.core_mem_reach i' r₀ hs)
      (by rw [show (S.content i').part.core r₀ s = P.push y from he.symm]
          exact P.push_mem_reach_iff.2 hy)
    exact P.reach_mono (disc q).openPart_subset_carrier (S.core_mem_reach i r₀ hs')
  · rw [S.strand_segRibbon] at he hd ⊢
    obtain rfl := P.injective_push he
    obtain ⟨e, j, hslot, ρ, hρ, -, hall⟩ := S.seg_tail (i := i) hs hy
    have hi : S.γ σ (level e) ∈ (𝓡∂ 2).interior X.carrier := by
      have h0 : S.γ σ 0 ∈ (𝓡∂ 2).interior X.carrier := by_contra fun h =>
        hd.ne' (P.push_boundary _ (S.seg_boundary hs h)).1
      exact (S.division.segment_interior_iff S.cuts σ (level_mem_Icc e)).2 h0
    obtain rfl : e = false := by
      rw [S.cuts.point, hslot] at hi
      have h := ((S.content i).out_interior j hi).2
      have hout := S.out_slot σ e
      rw [hslot] at hout
      rw [hout] at h
      simpa using h.2 (S.division.disjoint.notMem_of_mem_left hq)
    obtain ⟨ρ', hρ', he'⟩ := hall s' (by
      rw [show level false = (0 : ℝ) from by simp [level], uIcc_of_le hs.1]
      exact ⟨hs'.1, hle⟩)
    rw [he']
    exact P.push_mem_reach_iff.2 ((S.star q (Or.inl hq)).rayCurve_mem
      ⟨((S.content i).a_mem j).1.le.trans hρ'.1, hρ'.2.trans hρ.2⟩).2

/-- The ribbons end in the edges. -/
theorem ends {q : X.carrier} (hq : q ∈ E) (r : Fin S.network.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : (S.network.strand r s).1 ∈ P.push '' (disc q).carrier)
    {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) (hle : s ≤ s') :
    (S.network.strand r s').1 ∈ P.push '' (disc q).carrier := by
  set i : ↥(V ∪ E) := ⟨q, Or.inr hq⟩
  have hin := S.inner q (Or.inr hq) (S.division.edge_interior q hq)
  obtain ⟨y, hy, he⟩ := hx
  rcases S.ribbon_cases r with ⟨i', r₀, rfl⟩ | ⟨σ, rfl⟩
  · rw [S.strand_innerRibbon] at he ⊢
    obtain rfl : i' = i := S.place_eq_of_mem_reach (S.core_mem_reach i' r₀ hs)
      (by rw [show (S.content i').part.core r₀ s = P.push y from he.symm]
          exact P.push_mem_reach_iff.2 hy)
    rcases S.core_mem_reach i r₀ hs' with h | h
    · exact image_mono (disc q).openPart_subset_carrier h
    · have hb := P.proj_mem_boundary h.2.1.le
      rw [← ModelWithCorners.compl_interior] at hb
      exact absurd (hin ((disc q).openPart_subset_carrier h.2.2)) hb
  · rw [S.strand_segRibbon] at he ⊢
    obtain rfl := P.injective_push he
    obtain ⟨e, j, hslot, ρ, hρ, -, hall⟩ := S.seg_tail (i := i) hs hy
    obtain rfl : e = true := by
      have hi := hin ((S.star q (Or.inr hq)).rayCurve_mem (j := j)
        (Ioo_subset_Icc_self ((S.content i).a_mem j))).2
      have h := ((S.content i).out_interior j hi).2
      have hout := S.out_slot σ e
      rw [hslot] at hout
      rw [hout] at h
      rcases Bool.eq_false_or_eq_true e with h' | h'
      · exact h'
      · exact absurd hq (h.1 (by simp [h']))
    obtain ⟨ρ', hρ', he'⟩ := hall s' (by
      rw [show level true = (1 : ℝ) from by simp [level], uIcc_of_ge hs.2]
      exact ⟨hle, hs'.2⟩)
    refine ⟨_, ?_, rfl⟩
    rw [he']
    exact ((S.star q (Or.inr hq)).rayCurve_mem
      ⟨((S.content i).a_mem j).1.le.trans hρ'.1, hρ'.2.trans hρ.2⟩).2

/-- A ribbon is outside one disc during one interval. -/
theorem interval {q : X.carrier} (hq : q ∈ V ∪ E) (r : Fin S.network.graph.ribbons) :
    OrdConnected {s ∈ Icc (0 : ℝ) 1 | (S.network.strand r s).1 ∉ P.reach (disc q).openPart} := by
  refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun hzin => ?_⟩⟩
  have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
  rcases S.ribbon_cases r with ⟨i', r₀, rfl⟩ | ⟨σ, rfl⟩
  · have hx2 := hx.2
    rw [S.strand_innerRibbon] at hzin hx2
    obtain rfl : i' = ⟨q, hq⟩ := S.place_eq_of_mem_reach (S.core_mem_reach i' r₀ hzI)
      (P.reach_mono (disc q).openPart_subset_carrier hzin)
    exact hx2 (S.core_mem_reach _ r₀ hx.1)
  · rw [S.strand_segRibbon] at hzin
    have hzm := P.push_mem_reach_iff.1 hzin
    obtain ⟨e, j, hslot, ρ, hρ, he, hall⟩ := S.seg_tail (i := ⟨q, hq⟩) hzI
      ((disc q).openPart_subset_carrier hzm)
    have hlt : ρ < (disc q).radius := by
      have h := (S.star q hq).dist_rayCurve (j := j) (ρ := ρ)
        ⟨((S.content _).a_mem j).1.le.trans hρ.1, hρ.2⟩
      rw [← he] at h
      exact h ▸ mem_ball.1 hzm.2
    have hin : ∀ u ∈ uIcc (level e) z, u ∈ Icc (0 : ℝ) 1 →
        (S.network.strand (S.segRibbon σ) u).1 ∈ P.reach (disc q).openPart := fun u hu _ => by
      obtain ⟨ρ', hρ', he'⟩ := hall u hu
      rw [S.strand_segRibbon, he']
      refine P.push_mem_reach_iff.2 ⟨((S.star q hq).rayCurve_mem
        ⟨((S.content _).a_mem j).1.le.trans hρ'.1, hρ'.2.trans hρ.2⟩).2.1, mem_ball.2 ?_⟩
      rw [(S.star q hq).dist_rayCurve
        ⟨((S.content _).a_mem j).1.le.trans hρ'.1, hρ'.2.trans hρ.2⟩]
      exact hρ'.2.trans_lt hlt
    cases e
    · refine hx.2 (hin x ?_ hx.1)
      rw [show level false = (0 : ℝ) from by simp [level], uIcc_of_le hzI.1]
      exact ⟨hx.1.1, hz.1⟩
    · refine hy.2 (hin y ?_ hy.1)
      rw [show level true = (1 : ℝ) from by simp [level], uIcc_of_ge hzI.2]
      exact ⟨hz.2, hy.1.2⟩

/-- Each boundary insertion has one coupon of its field, over the pushed insertion. -/
theorem field (b : X.Bdry) : ∃ c, P.push (X.bdryPt b) ∈ S.network.plaque c '' unitSquare ∧
    ∀ c', S.network.kind c' = .boundaryField b ↔ c' = c := by
  set i₀ : ↥(V ∪ E) := ⟨_, S.bdryPt_mem b⟩
  obtain ⟨c, hmem, hk, huniq, -⟩ := (S.content i₀).field b rfl
  refine ⟨S.partCoupon i₀ c, by rwa [S.plaque_partCoupon], fun c' =>
    ⟨fun hc' => ?_, fun e => e ▸ (S.kind_partCoupon i₀ c).trans hk⟩⟩
  obtain ⟨i, c₀, rfl⟩ := S.coupon_cases c'
  rw [S.kind_partCoupon] at hc'
  obtain rfl : i = i₀ := by
    rcases ((S.content i).coupon c₀).2 with ⟨⟨m, e, -⟩ | ⟨a, a', e, -⟩, -⟩ |
      ⟨⟨y, e, -⟩ | ⟨b', -, m, u, m', hbot, -⟩, -⟩
    · exact nomatch e.symm.trans hc'
    · exact nomatch e.symm.trans hc'
    · exact nomatch e.symm.trans hc'
    obtain ⟨r, -, hr⟩ := (S.content i).leg_bottom c₀ b u hc' (by rw [hbot]; rfl)
    obtain ⟨hd, hp⟩ := hr.2.2.2.2 0 (left_mem_Icc.2 zero_le_one)
    have := P.proj_mem_of_mem_reach (S.core_mem_reach i r (left_mem_Icc.2 zero_le_one)) hd.le
    rw [hp] at this
    exact Subtype.ext (S.marks i.1 i.2 ⟨Or.inr (mem_range_self b),
      (disc i.1).openPart_subset_carrier this⟩).symm
  rw [huniq c₀ hc']

/-- Below the enlarged band a ribbon stays over its insertion. -/
theorem leg_below (r : Fin S.network.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : P.depth (S.network.strand r s).1 < 1 / 2 + ε) :
    ∃ b, ∀ s' ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ P.depth (S.network.strand r s').1 ∧
      P.depth (S.network.strand r s').1 < 1 ∧
      P.proj (S.network.strand r s').1 = X.bdryPt b := by
  have hsm := S.fringe.small
  have hε := S.fringe.pos
  rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
  · rw [S.strand_innerRibbon] at hd
    rcases (S.content i).inner r₀ with h | h | ⟨b, -, -, h0, hmono, hline⟩
    · linarith [h.2 s hs]
    · linarith [(h.2 s hs).1]
    · refine ⟨b, fun s' hs' => ?_⟩
      rw [S.strand_innerRibbon]
      exact ⟨h0.ge.trans (hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hs' hs'.1),
        hline s' hs'⟩
  · rw [S.strand_segRibbon] at hd
    linarith [P.one_le_depth_push (S.γ σ s)]

/-- **The joined network is an outer part.** -/
theorem isOuterPart : IsOuterPart P G V E disc t ε K₁ S.network where
  spliceable := S.isSpliceable
  agree := S.agreeOn_fringe
  trace_agree _ hx hd hz := S.mem_trace_iff ⟨Or.inl hx, hd, hz⟩
  kind := S.kind_ne
  coupon c := by
    obtain ⟨i, c, rfl⟩ := S.coupon_cases c
    rw [S.plaque_partCoupon]
    exact ⟨((S.content i).coupon c).1, i.1, i.2, fun x hx =>
      ((S.content i).image_subset (Or.inl (mem_iUnion.2 ⟨c, hx⟩))).1⟩
  planar := S.isPlanarNearBoundary
  centre := S.centre
  star q hq := ⟨n q, θ q, S.star q hq⟩
  apart := S.apart
  cuts := S.clean
  marks_centre := S.marks
  inner := S.inner
  zone_subset := S.zone_subset
  zone_chart b := ⟨(S.zone b).1, (S.zone b).2.1⟩
  ring_subset b x hx := by
    have hle : (P.zone b).radius + ε ≤ (P.zone b).radius + 2 * ε := by linarith [S.fringe.pos]
    have hx' := P.ring_mono (Iic_subset_Iic.2 hle) hx
    exact ⟨x, S.ring_subset_openPart b hx', S.rest b x hx'⟩
  zone_cut b _ hρ := S.push_cut_notMem_trace b hρ
  trace_eq _ hx := S.push_mem_trace_iff hx
  trace_near _ hq _ hx := S.eventually_push_mem_trace_iff hq hx
  outer _ _ hd hx := Or.inr (S.mem_reach_of_depth_lt_one hd hx)
  connected _ hq := S.isPreconnected_disc_trace hq
  starts _ hq r _ hs _ hx hd _ hs' hle := S.starts hq r hs hx hd hs' hle
  ends _ hq r _ hs hx _ hs' hle := S.ends hq r hs hx hs' hle
  interval _ hq r := S.interval hq r
  module_line _ h _ hs := S.depth_module h hs
  free_end := S.free_mem_inside
  module_forward _ h _ hs v hv := S.forward_module h hs v hv
  leg_line b r h := by
    obtain ⟨i, r₀, rfl, -, -, -, hmono, hline⟩ := S.boundaryLeg_cases h
    simp only [S.strand_innerRibbon]
    exact ⟨hmono, fun s hs => (hline s hs).2⟩
  covered _ hx := S.mem_trace_of_depth_eq_one hx
  leg_depth b r h s hs := by
    obtain ⟨i, r₀, rfl, -, -, -, -, hline⟩ := S.boundaryLeg_cases h
    rw [S.strand_innerRibbon]
    exact (hline s hs).1
  leg b := by
    obtain ⟨-, -, -, -, r₀, hr⟩ := (S.content ⟨_, S.bdryPt_mem b⟩).field b rfl
    refine ⟨_, S.isBoundaryLeg_innerRibbon hr, ?_⟩
    rw [S.strand_innerRibbon]
    exact hr.2.2.1
  field := S.field
  leg_below r _ hs hd := S.leg_below r hs hd

end Assembly

/-- **Contents of all discs give an outer part.** -/
theorem exists_isOuterPart_of_contents (P : Model D) {G V E : Set X.carrier}
    (hG : Net.IsNet G) (hdiv : IsDivision (markSet X) G V E)
    (disc : X.carrier → Net.Disc X.carrier) (n : X.carrier → ℕ)
    (θ : ∀ q, Fin (n q) → ℝ → ℝ) (t : X.Bulk → ℝ → ℝ) {ε : ℝ} {K₁ : Network X}
    (hK₁ : IsFringe P K₁ ε)
    (hnear : ∀ b, ∀ x ∈ P.ring b (Iic ((P.zone b).radius + 2 * ε)), P.push x = x)
    (hcentre : ∀ q ∈ V ∪ E, (disc q).centrePt = q)
    (hstar : ∀ q ∈ V ∪ E, Net.IsStar G (disc q) (θ q))
    (hcuts : ∀ q ∈ V ∪ E, Net.CutsCleanly ∅ G (disc q))
    (hapart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' → Disjoint (disc q).carrier (disc q').carrier)
    (hmarks : ∀ q ∈ V ∪ E, markSet X ∩ (disc q).carrier ⊆ {q})
    (hinner : ∀ q ∈ V ∪ E, q ∈ (𝓡∂ 2).interior X.carrier →
      (disc q).carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hzone : ∀ b, (disc (X.bulkPt b)).chart = (P.zone b).chart ∧
      (disc (X.bulkPt b)).centre = (P.zone b).centre ∧
      (P.zone b).radius + 2 * ε < (disc (X.bulkPt b)).radius)
    (ht : ∀ b, ∀ ρ ∈ Ioc 0 (disc (X.bulkPt b)).radius,
      (disc (X.bulkPt b)).coord.symm (Net.polar (disc (X.bulkPt b)).centre ρ (t b ρ)) ∉ G)
    (hc : ∀ q ∈ V ∪ E, Nonempty (Content P G E t ε K₁ q (disc q) (θ q))) :
    ∃ K, IsOuterPart P G V E disc t ε K₁ K := by
  obtain ⟨S⟩ := exists_assembly hG hdiv hK₁ hnear hcentre hstar hcuts hapart hmarks hinner hzone
    ht hc
  exact ⟨S.network, S.isOuterPart⟩

end DefectTQFT.FRS

end
