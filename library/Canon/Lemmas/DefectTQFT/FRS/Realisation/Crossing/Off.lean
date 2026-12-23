/-
A drawn network at a point off the open parts of its discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic

/-!
# Drawn networks off the open discs

At a point of the surface in no open disc of the net, which may lie on a rim, a drawn network has
no coupon, and its trace is nearby that of the net.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.eventually_trace_iff`: nearby the traces agree.
* `DefectTQFT.FRS.IsDrawnAlong.eventually_strand_subset`: nearby the ribbons run over the net.
* `DefectTQFT.FRS.IsDrawnAlong.eventually_eq_strand`: nearby there is one ribbon.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

variable {D : Double X} {P : Model D}

namespace IsDrawnAlong

variable {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  (hK : IsDrawnAlong P G V E disc K)
include hK

/-- A point of a rim is in no open disc. -/
theorem notMem_openPart_of_rim {q : X.carrier} (hq : q ∈ V ∪ E) {x : X.carrier}
    (hx : x ∈ (disc q).rim) : ∀ q' ∈ V ∪ E, x ∉ (disc q').openPart := by
  intro q' hq' h
  rcases eq_or_ne q' q with e | e
  · subst e
    exact (mem_ball.1 h.2).ne (mem_sphere.1 hx.2)
  · exact disjoint_left.1 (hK.apart _ hq' _ hq e)
      ((disc _).openPart_subset_carrier h) ((disc q).rim_subset_carrier hx)

variable {x : X.carrier} (hx : ∀ q ∈ V ∪ E, x ∉ (disc q).openPart)
include hx

theorem notMem_zone_of_off (b : X.Bulk) : x ∉ (P.zone b).carrier := fun h =>
  hx _ (hK.bulkPt_mem_union b) (hK.zone_subset b h)

theorem notMem_markSet_of_off : x ∉ markSet X := fun h =>
  hx x (Or.inl (hK.division.marks h)) (hK.mem_openPart (Or.inl (hK.division.marks h)))

theorem push_notMem_plaque_of_off (c : Fin K.graph.coupons) :
    P.push x ∉ K.plaque c '' RibbonGraphB.unitSquare := by
  intro h
  by_cases hc : K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones
  · obtain ⟨b, hb⟩ := mem_iUnion.1 (P.push_mem_zones_iff.1 (hc h))
    exact hK.notMem_zone_of_off hx b ((P.zone b).openPart_subset_carrier hb)
  · obtain ⟨q, hq, hs⟩ := hK.coupon_in_disc c hc
    exact hx q hq (P.push_mem_reach_iff.1 (hs h))

/-- Near a point off the discs the network has the pushed points of the net. -/
theorem eventually_trace_iff : ∀ᶠ z in 𝓝 x, P.push z ∈ K.trace ↔ z ∈ G := by
  by_cases h : ∃ q ∈ V ∪ E, x ∈ (disc q).carrier
  · obtain ⟨q, hq, hxq⟩ := h
    have hrim : x ∈ (disc q).rim :=
      ((disc q).openPart_union_rim.symm ▸ hxq).resolve_left (hx q hq)
    exact hK.trace_near q hq x hrim
  · push Not at h
    have hev : ∀ᶠ z in 𝓝 x, ∀ q ∈ V ∪ E, z ∉ (disc q).carrier :=
      ((hK.division.finite.union hK.division.finite').eventually_all).2 fun q hq =>
        (disc q).isClosed_carrier.isOpen_compl.mem_nhds (h q hq)
    filter_upwards [hev] with z hz
    exact hK.trace_eq z fun hzu => by
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hzu
      exact hz q hq ((disc q).openPart_subset_carrier hzq)

theorem eventually_mem_reach_of_off : ∀ᶠ y in 𝓝 (P.push x), y ∈ P.reach P.zonesᶜ := by
  have h1 : ∀ᶠ y in 𝓝 (P.push x), 1 / 2 < P.depth y :=
    P.continuous_depth.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by linarith [P.one_le_depth_push x]))
  have h2 : ∀ᶠ y in 𝓝 (P.push x), ∀ b, y ∉ (P.zone b).carrier :=
    eventually_all.2 fun b => (P.zone b).isClosed_carrier.isOpen_compl.mem_nhds fun h =>
      hK.notMem_zone_of_off hx b (P.injective_push (P.push_zone b _ h) ▸ h)
  filter_upwards [h1, h2] with y hy hy'
  refine P.mem_reach_compl_zones hy.le fun h => ?_
  obtain ⟨b, hb⟩ := mem_iUnion.1 h
  exact hy' b ((P.zone b).openPart_subset_carrier hb)

/-- Near a point off the discs the points of the ribbons are pushed points of the net. -/
theorem eventually_strand_subset :
    ∀ᶠ y in 𝓝 (P.push x), ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand r v).1 = y →
      ∃ z, y = P.push z ∧ z ∈ G := by
  obtain ⟨T, hT, hTx⟩ := eventually_nhds_iff.1 (hK.eventually_trace_iff hx)
  obtain ⟨T', hT', rfl⟩ := P.isClosedEmbedding_push.isInducing.isOpen_iff.1 hTx.1
  have hmarks : ∀ᶠ z in 𝓝 x, z ∉ markSet X :=
    (((finite_range _).union (finite_range _)).isClosed.isOpen_compl).mem_nhds
      (hK.notMem_markSet_of_off hx)
  have hcol : ∀ᶠ y in 𝓝 (P.push x), P.depth y < 1 → P.proj y ∉ markSet X := by
    by_cases hb : x ∈ (𝓡∂ 2).boundary X.carrier
    · obtain ⟨hd, hp⟩ := P.push_boundary x hb
      have := (P.continuousAt_proj hd.le).preimage_mem_nhds (hp.symm ▸ hmarks)
      filter_upwards [this] with y hy _ using hy
    · have hlt : 1 < P.depth (P.push x) := P.one_lt_depth_push (by
        rw [← ModelWithCorners.compl_boundary]; exact hb)
      filter_upwards [P.continuous_depth.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt)]
        with y hy h using absurd h (not_lt.2 (le_of_lt hy))
  filter_upwards [hT'.mem_nhds hTx.2, hcol, hK.eventually_mem_reach_of_off hx]
    with y hyT hyc hyr r v hv e
  rcases lt_or_ge (P.depth y) 1 with h | h
  · subst e
    obtain ⟨b, -, hb⟩ := hK.strand_leg hv (P.le_depth_of_mem_reach hyr) h
    exact absurd (hb ▸ Or.inr (mem_range_self b)) (hyc h)
  · obtain ⟨z, rfl⟩ : y ∈ range P.push := by rw [P.range_push]; exact h
    exact ⟨z, rfl, (hT z hyT).1 (Or.inr (mem_iUnion.2 ⟨r, v, hv, e⟩))⟩

/-- Near a point off the discs on a ribbon the network is that ribbon. -/
theorem eventually_eq_strand {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (K.strand r s).1 = P.push x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 (P.push x), ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 = y →
      ρ = r ∧ v ∈ Ioo (s - η) (s + η) := by
  classical
  set S : Fin K.graph.ribbons → Set ℝ := fun ρ =>
    if ρ = r then Icc 0 1 \ Ioo (s - η) (s + η) else Icc 0 1 with hS
  have h2 : ∀ ρ, ∀ᶠ y in 𝓝 (P.push x), y ∉ (fun v => (K.strand ρ v).1) '' S ρ := fun ρ => by
    have hsub : S ρ ⊆ Icc 0 1 := by
      simp only [hS]
      split_ifs
      exacts [sdiff_subset, Subset.rfl]
    have hc : IsCompact (S ρ) := by
      simp only [hS]
      split_ifs
      exacts [isCompact_Icc.diff isOpen_Ioo, isCompact_Icc]
    refine (hc.image_of_continuousOn ((continuous_fst.comp_continuousOn
      (K.strand_contMDiffOn ρ).continuousOn).mono hsub)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨v, hv, e⟩
    have hr := (hK.eventually_mem_reach_of_off hx).self_of_nhds
    have e : (K.strand ρ v).1 = P.push x := e
    have heq : K.strand ρ v = K.strand r s := Prod.ext (e.trans he.symm)
      ((hK.planar.slice ρ v (hsub hv) (by rw [e]; exact hr)).trans
        (hK.planar.slice r s hs (by rw [he]; exact hr)).symm)
    obtain ⟨rfl, rfl⟩ := K.strand_injective ρ r v (hsub hv) s hs heq
    simp only [hS, ↓reduceIte] at hv
    exact hv.2 ⟨by linarith, by linarith⟩
  filter_upwards [eventually_all.2 h2] with y hy' ρ v hv e
  have hnot : v ∉ S ρ := fun h => hy' ρ ⟨v, h, e⟩
  simp only [hS] at hnot
  split_ifs at hnot with hρ
  · exact ⟨hρ, by_contra fun h => hnot ⟨hv, h⟩⟩
  · exact absurd hv hnot

end IsDrawnAlong

end DefectTQFT.FRS

end
