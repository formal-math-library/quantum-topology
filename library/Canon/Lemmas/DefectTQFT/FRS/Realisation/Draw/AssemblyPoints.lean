/-
The points of the contents of discs joined along segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Assembly
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.InteriorContent

/-!
# The points of joined contents

Away from the parts in the discs and from the rays below the slots the points of the joined
network are those of the pushed net.

## Main results

* `DefectTQFT.FRS.Assembly.push_mem_trace_iff`: the points outside the discs.
* `DefectTQFT.FRS.Assembly.isPreconnected_disc_trace`: the points over a disc are connected.
* `DefectTQFT.FRS.Assembly.mem_trace_of_depth_eq_one`: the line of depth `1` is covered.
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

theorem bulkPt_mem (b : X.Bulk) : X.bulkPt b ∈ V ∪ E :=
  Or.inl (S.division.marks (Or.inl (mem_range_self b)))

theorem bdryPt_mem (b : X.Bdry) : X.bdryPt b ∈ V ∪ E :=
  Or.inl (S.division.marks (Or.inr (mem_range_self b)))

/-- The centre of a disc is in its open disc. -/
theorem mem_openPart {q : X.carrier} (hq : q ∈ V ∪ E) : q ∈ (disc q).openPart := by
  have h := (disc q).centrePt_mem_openPart
  rwa [S.centre q hq] at h

/-- A point is in one disc at most. -/
theorem place_eq {i i' : ↥(V ∪ E)} {y : X.carrier} (hy : y ∈ (disc i.1).carrier)
    (hy' : y ∈ (disc i'.1).carrier) : i = i' :=
  Subtype.ext (by_contra fun hne =>
    (S.apart i.1 i.2 i'.1 i'.2 hne).notMem_of_mem_left hy hy')

/-- The disc at a bulk insertion reads the chart of its zone. -/
theorem coord_bulk (b : X.Bulk) : (disc (X.bulkPt b)).coord = (P.zone b).coord := by
  rw [Net.Disc.coord, Net.Disc.coord, (S.zone b).1]

/-- The closed rings around a zone lie in the disc there. -/
theorem ring_subset_openPart (b : X.Bulk) :
    P.ring b (Iic ((P.zone b).radius + 2 * ε)) ⊆ (disc (X.bulkPt b)).openPart := by
  intro x hx
  refine ⟨(S.zone b).1 ▸ hx.1, mem_ball.2 ?_⟩
  rw [S.coord_bulk b, (S.zone b).2.1]
  exact (show dist _ _ ≤ _ from hx.2).trans_lt (S.zone b).2.2

theorem zone_subset (b : X.Bulk) : (P.zone b).carrier ⊆ (disc (X.bulkPt b)).openPart :=
  fun _ hx => S.ring_subset_openPart b ⟨hx.1, show dist _ _ ≤ _ by
    linarith [mem_closedBall.1 hx.2, S.fringe.pos]⟩

/-- The points of the joined network. -/
theorem trace_eq_union : S.network.trace =
    (⋃ i, (S.content i).part.image) ∪ ⋃ σ, (fun s => P.push (S.γ σ s)) '' Icc 0 1 :=
  S.gluing.trace_network

theorem push_seg_mem_trace (σ : Fin S.count) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.push (S.γ σ s) ∈ S.network.trace :=
  S.trace_eq_union.symm ▸ Or.inr (mem_iUnion.2 ⟨σ, mem_image_of_mem _ hs⟩)

theorem image_subset_trace (i : ↥(V ∪ E)) : (S.content i).part.image ⊆ S.network.trace :=
  fun _ hx => S.trace_eq_union.symm ▸ Or.inl (mem_iUnion.2 ⟨i, hx⟩)

/-- A point pushed onto a part is in the open disc of the part. -/
theorem mem_openPart_of_push_mem {i : ↥(V ∪ E)} {y : X.carrier}
    (h : P.push y ∈ (S.content i).part.image) : y ∈ (disc i.1).openPart :=
  P.push_mem_reach_iff.1 ((S.content i).image_subset h).1

theorem ray_mem_Icc {i : ↥(V ∪ E)} {j : Fin (n i.1)} {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ((S.content i).a j)) : ρ ∈ Icc 0 (disc i.1).radius :=
  ⟨hρ.1, hρ.2.trans ((S.content i).a_mem j).2.le⟩

/-- The rays below the slots are in the open discs. -/
theorem rayCurve_mem_openPart {i : ↥(V ∪ E)} {j : Fin (n i.1)} {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 ((S.content i).a j)) :
    (disc i.1).rayCurve (θ i.1) j ρ ∈ (disc i.1).openPart := by
  refine ⟨((S.star i.1 i.2).rayCurve_mem (S.ray_mem_Icc hρ)).2.1, mem_ball.2 ?_⟩
  rw [(S.star i.1 i.2).dist_rayCurve (S.ray_mem_Icc hρ)]
  exact hρ.2.trans_lt ((S.content i).a_mem j).2

/-- The rays from the slots to the circles are on the network. -/
theorem push_rayCurve_mem_trace {i : ↥(V ∪ E)} {j : Fin (n i.1)} {ρ : ℝ}
    (hρ : ρ ∈ Icc ((S.content i).a j) (disc i.1).radius) :
    P.push ((disc i.1).rayCurve (θ i.1) j ρ) ∈ S.network.trace := by
  have hρ' : ρ ∈ Ioc 0 (disc i.1).radius := ⟨((S.content i).a_mem j).1.trans_le hρ.1, hρ.2⟩
  have hm := (S.star i.1 i.2).rayCurve_mem (j := j) (Ioc_subset_Icc_self hρ')
  rcases S.cuts.cover _ hm.1 with ⟨i', h⟩ | ⟨i', j', ρ₁, hρ₁, h⟩ | ⟨σ, s, hs, h⟩
  · obtain rfl := S.place_eq hm.2
      (h ▸ (disc i'.1).openPart_subset_carrier (disc i'.1).centrePt_mem_openPart)
    exact absurd h ((S.star i.1 i.2).rayCurve_ne_centrePt hρ')
  · have hρ₁' := S.ray_mem_Icc (Ioo_subset_Icc_self hρ₁)
    obtain rfl := S.place_eq hm.2 (h ▸ ((S.star i'.1 i'.2).rayCurve_mem hρ₁').2)
    obtain ⟨rfl, rfl⟩ := (S.star i.1 i.2).rayCurve_injective hρ' hρ₁' h
    exact absurd hρ.1 (not_le.2 hρ₁.2)
  · rw [← h]
    exact S.push_seg_mem_trace σ hs

/-- The rays below the slots, over all discs. -/
def lowRays : Set X.carrier :=
  ⋃ (i : ↥(V ∪ E)) (j : Fin (n i.1)),
    (disc i.1).rayCurve (θ i.1) j '' Icc 0 ((S.content i).a j)

theorem isClosed_lowRays : IsClosed S.lowRays := by
  have : Finite ↥(V ∪ E) := (S.division.finite.union S.division.finite').to_subtype
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image_of_continuousOn (((S.star i.1 i.2).continuousOn_rayCurve j).mono
      (Icc_subset_Icc_right ((S.content i).a_mem j).2.le))).isClosed

theorem lowRays_subset : S.lowRays ⊆ ⋃ q ∈ V ∪ E, (disc q).openPart := by
  intro x hx
  obtain ⟨i, hx⟩ := mem_iUnion.1 hx
  obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion₂.2 ⟨i.1, i.2, S.rayCurve_mem_openPart hρ⟩

/-- Off the parts and the rays below the slots the network is the pushed net. -/
theorem push_mem_trace_iff_of_off {x : X.carrier}
    (hi : ∀ i, P.push x ∉ (S.content i).part.image) (hl : x ∉ S.lowRays) :
    P.push x ∈ S.network.trace ↔ x ∈ G := by
  rw [S.trace_eq_union]
  refine ⟨?_, fun hx => ?_⟩
  · rintro (h | h)
    · obtain ⟨i, h⟩ := mem_iUnion.1 h
      exact absurd h (hi i)
    · obtain ⟨σ, s, hs, e⟩ := mem_iUnion.1 h
      exact P.injective_push e ▸ (S.cuts.mem_sdiff σ hs).1
  · rcases S.cuts.cover x hx with ⟨i, rfl⟩ | ⟨i, j, ρ, hρ, rfl⟩ | ⟨σ, s, hs, rfl⟩
    · refine absurd (?_ : (disc i.1).centrePt ∈ S.lowRays) hl
      refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨0, (S.star i.1 i.2).pos⟩, 0,
        left_mem_Icc.2 ((S.content i).a_mem _).1.le, ?_⟩⟩
      simp [Net.Disc.rayCurve, Net.Disc.centrePt]
    · refine absurd (?_ : (disc i.1).rayCurve (θ i.1) j ρ ∈ S.lowRays) hl
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ρ, Ioo_subset_Icc_self hρ, rfl⟩⟩
    · exact Or.inr (mem_iUnion.2 ⟨σ, mem_image_of_mem _ hs⟩)

/-- **Outside the discs the network is the pushed net.** -/
theorem push_mem_trace_iff {x : X.carrier} (hx : x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart) :
    P.push x ∈ S.network.trace ↔ x ∈ G :=
  S.push_mem_trace_iff_of_off
    (fun i h => hx (mem_iUnion₂.2 ⟨i.1, i.2, S.mem_openPart_of_push_mem h⟩))
    fun h => hx (S.lowRays_subset h)

/-- Near the circles too. -/
theorem eventually_push_mem_trace_iff {q : X.carrier} (hq : q ∈ V ∪ E) {x : X.carrier}
    (hx : x ∈ (disc q).rim) : ∀ᶠ y in 𝓝 x, P.push y ∈ S.network.trace ↔ y ∈ G := by
  have : Finite ↥(V ∪ E) := (S.division.finite.union S.division.finite').to_subtype
  have hout : x ∉ ⋃ q' ∈ V ∪ E, (disc q').openPart := fun h => by
    obtain ⟨q', hq', h⟩ := mem_iUnion₂.1 h
    rcases eq_or_ne q' q with rfl | hne
    · exact (mem_ball.1 h.2).ne (mem_sphere.1 hx.2)
    · exact (S.apart q' hq' q hq hne).notMem_of_mem_left ((disc q').openPart_subset_carrier h)
        ((disc q).rim_subset_carrier hx)
  have hcl : IsClosed (P.push ⁻¹' (⋃ i : ↥(V ∪ E), (S.content i).part.image) ∪ S.lowRays) := by
    refine IsClosed.union (IsClosed.preimage P.continuous_push ?_) S.isClosed_lowRays
    refine isClosed_iUnion_of_finite fun i => IsClosed.union ?_ ?_
    · exact isClosed_iUnion_of_finite fun c =>
        ((isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image_of_continuousOn
          ((S.content i).part.plaque_smooth c).continuousOn).isClosed
    · exact isClosed_iUnion_of_finite fun r => (isCompact_Icc.image_of_continuousOn
        ((S.content i).part.core_smooth r).continuousOn).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds (fun h => hout (h.elim (fun h => by
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    exact mem_iUnion₂.2 ⟨i.1, i.2, S.mem_openPart_of_push_mem h⟩)
      fun h => S.lowRays_subset h))] with y hy
  exact S.push_mem_trace_iff_of_off (fun i h => hy (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
    fun h => hy (Or.inr h)

/-- A segment in a disc runs on the ray of its slot there. -/
theorem seg_tail {i : ↥(V ∪ E)} {σ : Fin S.count} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : S.γ σ s ∈ (disc i.1).carrier) :
    ∃ e j, S.slot (σ, e) = ⟨i, j⟩ ∧ ∃ ρ ∈ Icc ((S.content i).a j) (disc i.1).radius,
      S.γ σ s = (disc i.1).rayCurve (θ i.1) j ρ ∧ ∀ s' ∈ uIcc (level e) s,
        ∃ ρ' ∈ Icc ((S.content i).a j) ρ, S.γ σ s' = (disc i.1).rayCurve (θ i.1) j ρ' :=
  S.cuts.tail i σ s hs hy

/-- **The points over a disc are connected.** -/
theorem isPreconnected_disc_trace {q : X.carrier} (hq : q ∈ V ∪ E) : IsPreconnected
    (S.network.trace ∩ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart)) := by
  set i : ↥(V ∪ E) := ⟨q, hq⟩
  set W := disc q
  set I := (S.content i).part.image ∩ {x | 1 ≤ P.depth x} with hI
  set R : Fin (n q) → Set X.carrier := fun j =>
    (fun ρ => P.push (W.rayCurve (θ q) j ρ)) '' Icc ((S.content i).a j) W.radius with hR
  have hIsub : I ⊆ S.network.trace ∩ P.push '' (W.carrier \ ⋃ b, (P.zone b).openPart) := by
    rintro x ⟨hx, hd⟩
    obtain ⟨y, rfl⟩ : x ∈ range P.push := by rw [P.range_push]; exact hd
    exact ⟨S.image_subset_trace i hx, mem_image_of_mem _ ⟨(disc q).openPart_subset_carrier
      (S.mem_openPart_of_push_mem hx), fun h => ((S.content i).image_subset hx).2
        (P.push_mem_zones_iff.2 h)⟩⟩
  have hRsub : ∀ j, R j ⊆ S.network.trace ∩ P.push '' (W.carrier \ ⋃ b, (P.zone b).openPart) := by
    rintro j _ ⟨ρ, hρ, rfl⟩
    have hρ' : ρ ∈ Icc 0 W.radius := ⟨((S.content i).a_mem j).1.le.trans hρ.1, hρ.2⟩
    have hm := ((S.star q hq).rayCurve_mem (j := j) hρ').2
    refine ⟨S.push_rayCurve_mem_trace (i := i) hρ, mem_image_of_mem _ ⟨hm, fun h => ?_⟩⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    have he : i = ⟨X.bulkPt b, S.bulkPt_mem b⟩ := S.place_eq hm ((disc _).openPart_subset_carrier
      (S.zone_subset b ((P.zone b).openPart_subset_carrier hb)))
    have hqb : q = X.bulkPt b := congrArg Subtype.val he
    have hlt := (S.content i).ring_lt b hqb j
    have hd : dist ((P.zone b).coord (W.rayCurve (θ q) j ρ)) (P.zone b).centre = ρ := by
      rw [← S.coord_bulk b, ← (S.zone b).2.1, ← hqb]
      exact (S.star q hq).dist_rayCurve hρ'
    have := mem_ball.1 hb.2
    rw [hd] at this
    linarith [hρ.1, S.fringe.pos]
  have hpt : ∀ j, (S.content i).pt j ∈ I ∩ R j := fun j => by
    refine ⟨⟨(S.content i).part.pt_mem_image j, ?_⟩, ?_⟩
    · show 1 ≤ P.depth _
      rw [(S.content i).pt_eq]
      exact P.one_le_depth_push _
    · exact ⟨(S.content i).a j, left_mem_Icc.2 ((S.content i).a_mem j).2.le,
        ((S.content i).pt_eq j).symm⟩
  have hcover : ∀ y ∈ S.network.trace ∩ P.push '' (W.carrier \ ⋃ b, (P.zone b).openPart),
      y ∈ I ∨ ∃ j, y ∈ R j := by
    rintro _ ⟨hx, y, ⟨hy, -⟩, rfl⟩
    rw [S.trace_eq_union] at hx
    rcases hx with hx | hx
    · obtain ⟨i', hx⟩ := mem_iUnion.1 hx
      obtain rfl : i = i' :=
        S.place_eq hy ((disc _).openPart_subset_carrier (S.mem_openPart_of_push_mem hx))
      exact Or.inl ⟨hx, P.one_le_depth_push y⟩
    · obtain ⟨σ, s, hs, e⟩ := mem_iUnion.1 hx
      obtain rfl := P.injective_push e
      obtain ⟨-, j, -, ρ, hρ, hxe, -⟩ := S.seg_tail (i := i) hs hy
      exact Or.inr ⟨j, ρ, hρ, by rw [hxe]⟩
  have hRc : ∀ j, IsPreconnected (R j) := fun j => isPreconnected_Icc.image _
    (P.continuous_push.comp_continuousOn (((S.star q hq).continuousOn_rayCurve j).mono
      (Icc_subset_Icc_left ((S.content i).a_mem j).1.le)))
  refine isPreconnected_of_forall ((S.content i).pt ⟨0, (S.star q hq).pos⟩) fun y hy => ?_
  rcases hcover y hy with h | ⟨j, h⟩
  · exact ⟨I, hIsub, (hpt _).1, h, (S.content i).connected⟩
  · exact ⟨I ∪ R j, union_subset hIsub (hRsub j), Or.inl (hpt _).1, Or.inr h,
      (S.content i).connected.union _ (hpt j).1 (hpt j).2 (hRc j)⟩

/-- **The line of depth `1` is covered.** -/
theorem mem_trace_of_depth_eq_one {x : X.carrier} (hx : P.depth x = 1) :
    x ∈ S.network.trace := by
  have hb := P.proj_mem_boundary hx.le
  rw [P.eq_push_proj hx]
  by_cases hy : P.proj x ∈ ⋃ q ∈ V ∪ E, (disc q).openPart
  · obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
    rcases (S.content ⟨q, hq⟩).covered _ hy hb with h | ⟨j, ρ, hρ, h⟩
    · exact S.image_subset_trace ⟨q, hq⟩ h
    · rw [h]
      exact S.push_rayCurve_mem_trace (i := ⟨q, hq⟩) hρ
  · exact (S.push_mem_trace_iff hy).2 (S.net.boundary_subset hb)

/-- Below the line the points lie over the discs. -/
theorem mem_reach_of_depth_lt_one {x : X.carrier} (hx : P.depth x < 1)
    (hK : x ∈ S.network.trace) : ∃ q ∈ V ∪ E, x ∈ P.reach (disc q).openPart := by
  rw [S.trace_eq_union] at hK
  rcases hK with h | h
  · obtain ⟨i, h⟩ := mem_iUnion.1 h
    exact ⟨i.1, i.2, ((S.content i).image_subset h).1⟩
  · obtain ⟨σ, s, hs, rfl⟩ := mem_iUnion.1 h
    exact absurd hx (not_lt.2 (P.one_le_depth_push _))

/-- **The cuts across the discs of the bulk insertions miss the network.** -/
theorem push_cut_notMem_trace (b : X.Bulk) {ρ : ℝ}
    (hρ : ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius) :
    P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t b ρ))) ∉
      S.network.trace := by
  rw [← S.coord_bulk b, ← (S.zone b).2.1]
  set W := disc (X.bulkPt b) with hW
  have hρ0 : ρ ∈ Ioc 0 W.radius := ⟨(P.zone b).radius_pos.trans_le hρ.1, hρ.2⟩
  have hin : W.radius < W.centre 0 := radius_lt_centre_of_interior
    (by rw [hW, S.centre _ (S.bulkPt_mem b)]; exact X.bulkPt_interior b)
  have hball : Net.polar W.centre ρ (t b ρ) ∈ closedBall W.centre W.radius := by
    rw [mem_closedBall, Net.dist_polar, abs_of_pos hρ0.1]
    exact hρ0.2
  have hup : Net.polar W.centre ρ (t b ρ) ∈ Net.upper := by
    show 0 ≤ Net.polar W.centre ρ (t b ρ) 0
    have h := PiLp.dist_apply_le (p := 2) (Net.polar W.centre ρ (t b ρ)) W.centre 0
    rw [Real.dist_eq] at h
    linarith [neg_abs_le (Net.polar W.centre ρ (t b ρ) 0 - W.centre 0), mem_closedBall.1 hball]
  have ht := W.mem_target hball hup
  have hxW : W.coord.symm (Net.polar W.centre ρ (t b ρ)) ∈ W.carrier :=
    ⟨W.coord_source ▸ W.coord.map_target ht,
      by rw [mem_preimage, W.coord.right_inv ht]; exact hball⟩
  intro h
  rw [S.trace_eq_union] at h
  rcases h with h | h
  · obtain ⟨i, h⟩ := mem_iUnion.1 h
    have hi : i.1 = X.bulkPt b := congrArg Subtype.val (S.place_eq
      (i' := ⟨X.bulkPt b, S.bulkPt_mem b⟩)
      ((disc i.1).openPart_subset_carrier (S.mem_openPart_of_push_mem h)) hxW)
    obtain ⟨q, hq⟩ := i
    obtain rfl : q = X.bulkPt b := hi
    exact (S.content ⟨_, hq⟩).cut b rfl ρ hρ h
  · obtain ⟨σ, s, hs, e⟩ := mem_iUnion.1 h
    exact S.off b ρ hρ0 (P.injective_push e ▸ (S.cuts.mem_sdiff σ hs).1)

end Assembly

end DefectTQFT.FRS

end
