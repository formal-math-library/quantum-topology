/-
The laws of settled networks along the ribbons of a splice with the pushed fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitCoupons
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitTrace
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Legs

/-!
# The ribbons of a splice with the pushed fragments

The planar ribbons lie in the slice inside the world sheet with vertical framing, save the bands
of boundary legs, which are those of the network; all ribbons are in the region, and near the
boundary the network is as before.

## Main results

* `DefectTQFT.FRS.Network.IsSlitSplice.isInRegion`: the region.
* `DefectTQFT.FRS.Network.IsSlitSplice.isShiftedBoundary`: the collar.
-/

open CategoryTheory Set
open RibbonGraphB (level unitSquare)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} (h₀ : IsColumnData D F m κ)

/-- A planar ribbon of the model. -/
theorem slitModel_planar (b : X.Bulk) {ρ : ExitRibbon} (h : ρ.side = none) (s : ℝ) :
    ((slitModel h₀).strand (slitRibbon h₀ b ρ) s).2 = 0 ∧
      (slitModel h₀).framing (slitRibbon h₀ b ρ) s = (0, 1) := by
  rw [(fragmentModel_strand isBend_slitBend h₀ b ρ).1,
    (fragmentModel_strand isBend_slitBend h₀ b ρ).2.1]
  cases ρ <;> first
    | exact ⟨rfl, rfl⟩
    | simp [ExitRibbon.side] at h

theorem slitModel_mem_frame (b : X.Bulk) (ρ : ExitRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((slitModel h₀).strand (slitRibbon h₀ b ρ) s).1 ∈ F b '' frameRect :=
  ⟨_, ρ.drawnSpan_subset (ρ.drawnLevel_mem hs), (slitModel_point h₀ b ρ s).symm⟩

include h₀ in
omit [RightRigidCategory C] in
theorem IsColumnData.height_pos (b : X.Bulk) {q : ℝ × ℝ} (hq : q ∈ frameRect) :
    0 < D.height (F b q) :=
  (sq_nonneg (m b)).trans_lt (h₀.below b q hq)

namespace Network.IsSlitSplice

variable {h₀} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {N H : Network X}
  (hS : IsSlitSplice h₀ depth proj N H)

variable {r : Fin H.graph.ribbons} {r' : Fin N.graph.ribbons} {a c : ℝ} {σ : ℝ → ℝ}

include hS

/-- A point of a continued ribbon is a planar one of a fragment or one of its source. -/
theorem continued_point
    (hs : IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r)
      (H.framing r) a c σ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((H.strand r τ).2 = 0 ∧ H.framing r τ = (0, 1) ∧
      ∃ b, (H.strand r τ).1 ∈ F b '' frameRect) ∨
    (σ τ ∈ Icc (0 : ℝ) 1 ∧ SameAt (H.strand r) (H.framing r) τ (N.strand r') (N.framing r') (σ τ) ∧
      (0 < τ → 0 < σ τ) ∧ (τ < 1 → σ τ < 1)) := by
  by_cases hin : (H.strand r τ).1 ∈ fragmentRegion F
  · obtain ⟨b, ρ, s, hs', hsame, -, hρ⟩ := hs.exists_slit hτ hin
    have hnone : ρ.side = none := by
      rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    refine Or.inl ⟨?_, ?_, b, ?_⟩
    · rw [hsame.1]
      exact (slitModel_planar h₀ b hnone s).1
    · rw [hsame.2.1]
      exact (slitModel_planar h₀ b hnone s).2
    · rw [hsame.1]
      exact slitModel_mem_frame h₀ b ρ hs'
  have hm := (hs.outside τ hτ).1 hin
  have hI := (hs.mem_outsideTimes hm).1
  refine Or.inr ⟨hI, hs.same τ hm, fun h => hI.1.lt_of_ne fun e => ?_, fun h =>
    hI.2.lt_of_ne fun e => ?_⟩
  · have hle := hs.strictMono.monotoneOn (left_mem_Icc.2 hs.lt.le) hm hm.1
    have h0 : σ a = 0 := le_antisymm (hle.trans e.ge)
      (hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)).1.1
    have ha := (hs.start_iff hS.old_spliceable hS.model_spliceable (isOpen_fragmentRegion F)).2 h0
    have := hs.strictMono.injOn hm (left_mem_Icc.2 hs.lt.le) (e.symm.trans h0.symm)
    linarith
  · have hle := hs.strictMono.monotoneOn hm (right_mem_Icc.2 hs.lt.le) hm.2
    have h1 : σ c = 1 := le_antisymm (hs.mem_outsideTimes (right_mem_Icc.2 hs.lt.le)).1.2
      (e.ge.trans hle)
    have hc := (hs.finish_iff hS.old_spliceable hS.model_spliceable (isOpen_fragmentRegion F)).2 h1
    have := hs.strictMono.injOn hm (right_mem_Icc.2 hs.lt.le) (e.trans h1.symm)
    linarith

/-- Planar ribbons lie in the slice. -/
theorem slice (r : Fin H.graph.ribbons) (hr : H.IsPlanar r) (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
    (H.strand r s).2 = 0 := by
  rcases hS.ribbon_cases r with ⟨b, ρ, -, -, e, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
  · rw [e]
    exact (slitModel_planar h₀ b ((hS.isPlanar_inner_iff e).1 hr) s).1
  · rcases hS.continued_point hs hs' with ⟨h, -⟩ | ⟨hσ, hsame, -⟩
    · exact h
    · rw [hsame.1]
      exact hS.prepared.slice r' hp _ hσ

/-- After their starts they are inside the world sheet. -/
theorem inside (r : Fin H.graph.ribbons) (s : ℝ) (hs' : s ∈ Ioc (0 : ℝ) 1) :
    (H.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier := by
  have hI : ∀ {b x}, x ∈ F b '' frameRect → x ∈ (𝓡∂ 2).interior X.carrier := fun {b x} hx => by
    obtain ⟨q, hq, rfl⟩ := hx
    exact (F b).mapsTo_interior ((F b).rect_subset hq)
  rcases hS.ribbon_cases r with ⟨b, ρ, -, -, e, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
  · rw [e]
    exact hI (slitModel_mem_frame h₀ b ρ (Ioc_subset_Icc_self hs'))
  · rcases hS.continued_point hs (Ioc_subset_Icc_self hs') with ⟨-, -, b, h⟩ | ⟨hσ, hsame, h0, -⟩
    · exact hI h
    · rw [hsame.1]
      exact hS.prepared.inside r' hp _ ⟨h0 hs'.1, hσ.2⟩

/-- Their framings are vertical, save along negative legs. -/
theorem framing (r : Fin H.graph.ribbons) (hr : H.IsPlanar r)
    (hpos : ∀ q, H.IsBoundaryLeg q r →
      IsBoundaryPositive X.orientation (X.bdryPt q) (X.bdryVec q))
    (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) 1) : H.framing r s = (0, 1) := by
  rcases hS.ribbon_cases r with ⟨b, ρ, -, -, e, ef, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
  · rw [ef]
    exact (slitModel_planar h₀ b ((hS.isPlanar_inner_iff e).1 hr) s).2
  · rcases hS.continued_point hs (Ioo_subset_Icc_self hs') with
      ⟨-, h, -⟩ | ⟨-, hsame, h0, h1⟩
    · exact h
    · rw [hsame.2.1]
      exact hS.prepared.framing r' hp (fun q hq => hpos q ((hS.isBoundaryLeg_iff hs hp).2 hq)) _
        ⟨h0 hs'.1, h1 hs'.2⟩

/-- Each leg starts at its insertion, negative ones with their bands. -/
theorem leg (q : X.Bdry) (r : Fin H.graph.ribbons) (hl : H.IsBoundaryLeg q r) :
    H.strand r 0 = (X.bdryPt q, 0) ∧
    (¬ IsBoundaryPositive X.orientation (X.bdryPt q) (X.bdryVec q) → ∀ s ∈ Ioo (0 : ℝ) 1,
      (H.framing r s).1 = 0 ∨ IsPositivePair X.orientation (H.strand r s).1 (H.framing r s).1
        (curveVelocity (H.strand r) s).1) := by
  obtain ⟨r', a, c, σ, ha, hp, hl', hs⟩ := hS.exists_leg_source hl
  refine ⟨(hS.start_out hs ha).2.trans (hS.prepared.leg q r' hl').1, fun hneg s hs' => ?_⟩
  rcases hS.continued_point hs (Ioo_subset_Icc_self hs') with ⟨-, h, -⟩ | ⟨-, hsame, h0, h1⟩
  · exact Or.inl (congrArg Prod.fst h)
  obtain ⟨ep, ef, x, hx, ev⟩ := hsame
  rcases (hS.prepared.leg q r' hl').2 hneg (σ s) ⟨h0 hs'.1, h1 hs'.2⟩ with h | h
  · exact Or.inl (by rw [ef]; exact h)
  · right
    rw [ef, ev]
    have hpt : (H.strand r s).1 = (N.strand r' (σ s)).1 := congrArg Prod.fst ep
    rw [hpt]
    exact IsPositivePair.smul_right hx rfl h

/-- A standard column of the network over each side of each insertion. -/
theorem exists_old_column (b : X.Bulk) (above : Bool) :
    ∃ r₀, N.IsVertical b above r₀ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (slitModel h₀).strand (slitRibbon h₀ b (bif above then .left else .right)) s =
        N.strand r₀ s := by
  obtain ⟨hshape, hfield, -⟩ := hS.prepared.assembled
  obtain ⟨c, hk, -⟩ := hfield b
  obtain ⟨bot, top, ⟨hb, -⟩, hbc, -⟩ := hshape c
  rw [hk] at hbc
  have hlen : bot.length = 3 := by
    simpa [CouponKind.bottom] using congrArg List.length hbc
  set i : ℕ := if above then 0 else 2
  have hi : i < bot.length := by
    simp only [i, hlen]
    split <;> omega
  have hv : N.IsVertical b above bot[i] := by
    refine ⟨c, hk, ?_⟩
    rw [hb, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  refine ⟨bot[i], hv, fun s hs => ?_⟩
  rw [(hS.columns b above _ hv s hs).1, (fragmentModel_strand isBend_slitBend h₀ b _).1]
  cases above <;> rfl

/-- **The ribbons are in the region.** -/
theorem isInRegion : H.IsInRegion D := by
  refine ⟨fun r s hs' => ?_, fun be hb => ?_⟩
  · have hsI := Ioo_subset_Icc_self hs'
    have hflat : ∀ {b x}, x ∈ F b '' frameRect → (0 : ℝ) ^ 2 < D.height x := fun {b x} hx => by
      obtain ⟨q, hq, rfl⟩ := hx
      simpa using h₀.height_pos b hq
    rcases hS.ribbon_cases r with ⟨b, ρ, -, -, e, -⟩ | ⟨r', a, c, σ, -, -, hs⟩
    · rw [e]
      by_cases h : ρ.side = none
      · rw [(slitModel_planar h₀ b h s).1]
        exact hflat (slitModel_mem_frame h₀ b ρ hsI)
      · obtain ⟨above, rfl⟩ : ∃ above, ρ = bif above then .left else .right := by
          cases ρ <;> simp [ExitRibbon.side] at h <;>
            first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
        obtain ⟨r₀, -, he⟩ := hS.exists_old_column b above
        rw [he s hsI]
        exact hS.prepared.region.inner r₀ s hs'
    · rcases hS.continued_point hs hsI with ⟨h, -, b, hb⟩ | ⟨-, hsame, h0, h1⟩
      · rw [h]
        exact hflat hb
      · rw [hsame.1]
        exact hS.prepared.region.inner r' _ ⟨h0 hs'.1, h1 hs'.2⟩
  · obtain ⟨r, e⟩ := be
    obtain ⟨rfl, hv | hl⟩ := (hS.free r e).1 hb
    · obtain ⟨b, above, hv⟩ := hv
      obtain ⟨r₀, hv₀, he⟩ := hS.exists_old_column b above
      rw [hS.isVertical_iff.1 hv, he _ (level_mem_Icc _)]
      exact hS.prepared.region.free_end (r₀, false)
        ((hS.prepared.assembled.2.2.2.2.2 r₀ false).2 ⟨rfl, Or.inl ⟨b, above, hv₀⟩⟩)
    · obtain ⟨q, hl⟩ := hl
      obtain ⟨r', a, c, σ, ha, -, hl', hs⟩ := hS.exists_leg_source hl
      show (H.strand r 0).2 ^ 2 = D.height (H.strand r 0).1
      rw [(hS.start_out hs ha).2]
      exact hS.prepared.region.free_end (r', false)
        ((hS.prepared.assembled.2.2.2.2.2 r' false).2 ⟨rfl, Or.inr ⟨q, hl'⟩⟩)

/-- A shallow point is outside the frames. -/
theorem notMem_frame_of_le {x : X.carrier} (hx : depth x ≤ 1) (b : X.Bulk) :
    x ∉ F b '' frameRect := fun ⟨q, hq, e⟩ =>
  (hx.trans_lt (e ▸ hS.prepared.deep b q hq)).false

theorem notMem_region_of_le {x : X.carrier} (hx : depth x ≤ 1) : x ∉ fragmentRegion F := fun h =>
  let ⟨b, hb⟩ := mem_iUnion.1 h
  hS.notMem_frame_of_le hx b (image_mono coreRect_subset hb)

/-- Outside the region a ribbon of the network is continued. -/
theorem exists_continuation {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1)
    (h : (N.strand r' s).1 ∉ fragmentRegion F) :
    ∃ (r : Fin H.graph.ribbons) (a c : ℝ) (σ : ℝ → ℝ), ∃ τ ∈ Icc (0 : ℝ) 1,
      IsSplicedStrand (slitModel h₀) N.unpaired (fragmentRegion F) r' (H.strand r) (H.framing r)
        a c σ ∧ N.IsPlanar r' ∧ H.strand r τ = N.strand r' s := by
  obtain ⟨r, τ, hτ, -, hsame⟩ := hS.splice.ribbon_out r' s hs' h
  have hpt : H.strand r τ = N.strand r' s := hsame.1
  rcases hS.ribbon_cases r with ⟨b, ρ, h1, h2, e, -⟩ | ⟨r'', a, c, σ, -, hp, hs⟩
  · exact absurd (congrArg Prod.fst hpt ▸ inner_mem ⟨h1, h2⟩ e hτ) h
  · obtain ⟨rfl, -⟩ := hs.source_eq hτ (congrArg Prod.fst hpt ▸ h) hs' hpt
    exact ⟨r, a, c, σ, τ, hτ, hs, hp, hpt⟩

/-- Near the boundary the lines of the boundary stay. -/
theorem isOnBoundaryLine {x : X.carrier} (hx : depth x ≤ 1) (h : N.IsOnBoundaryLine x) :
    H.IsOnBoundaryLine x := by
  rcases h with ⟨r', hm, s, hs', rfl⟩ | ⟨d₀, hk, hx'⟩
  · obtain ⟨r, a, c, σ, τ, hτ, hs, hp, e⟩ :=
      hS.exists_continuation hs' (hS.notMem_region_of_le hx)
    exact Or.inl ⟨r, (hS.endsAsModule_iff hs hp).2 hm, τ, hτ, congrArg Prod.fst e⟩
  · obtain ⟨d, hd⟩ := hS.exists_old_copy (d₀ := d₀) fun b e => by simp [e] at hk
    refine Or.inr ⟨d, ?_, hd.plaque ▸ hx'⟩
    rw [hd.kind, N.unpaired_kind fun b e => by simp [e] at hk]
    exact hk

/-- **Near the boundary the network is the shifted boundary.** -/
theorem isShiftedBoundary : H.IsShiftedBoundary depth proj := by
  obtain ⟨hline, hmod, hcross, hcollar, hpart⟩ := hS.prepared.shifted
  have hleg : ∀ {q x}, depth x ≤ 1 →
      (∃ r', N.IsBoundaryLeg q r' ∧ x ∈ (fun s => (N.strand r' s).1) '' Icc 0 1) →
      ∃ r, H.IsBoundaryLeg q r ∧ x ∈ (fun s => (H.strand r s).1) '' Icc 0 1 := by
    rintro q x hx ⟨r', hl, s, hs', rfl⟩
    obtain ⟨r, a, c, σ, τ, hτ, hs, hp, e⟩ :=
      hS.exists_continuation hs' (hS.notMem_region_of_le hx)
    exact ⟨r, (hS.isBoundaryLeg_iff hs hp).2 hl, τ, hτ, congrArg Prod.fst e⟩
  refine ⟨fun x hx => hS.isOnBoundaryLine hx.le (hline x hx), fun r hr τ hτ => ?_,
    fun d hd => ?_, fun q x hx => ?_, fun x hx => ?_⟩
  · rcases hS.ribbon_cases r with ⟨b, ρ, h1, h2, e, -⟩ | ⟨r', a, c, σ, -, hp, hs⟩
    · exact absurd hr (hS.not_endsAt_outer_inner ⟨h1, h2⟩ e (P := CouponKind.IsOuter)
        (fun _ h => h) 0)
    · have hm := (hS.endsAsModule_iff hs hp).1 hr
      have hout : ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r' s).1 ∉ fragmentRegion F := fun s hs' =>
        hS.notMem_region_of_le (hmod r' hm s hs').le
      have ha : ¬ 0 < a := fun h =>
        hout 0 (left_mem_Icc.2 zero_le_one) ((hS.end_mem_iff hs).2.1.1 h)
      have hc : ¬ c < 1 := fun h =>
        hout 1 (right_mem_Icc.2 zero_le_one) ((hS.end_mem_iff hs).2.2.2.1 h)
      have hm' : τ ∈ Icc a c := ⟨(not_lt.1 ha).trans hτ.1, hτ.2.trans (not_lt.1 hc)⟩
      rw [(hs.same τ hm').1]
      exact hmod r' hm _ (hs.mem_outsideTimes hm').1
  · rcases hS.coupon_cases d with ⟨b, x, h⟩ | ⟨d₀, h, -⟩
    · exact absurd (kind_new h ▸ hd) (not_isOuter_fragmentKind b x)
    · have hk : N.kind d₀ = H.kind d := kind_old h rfl fun e => by simp [e] at hd
      obtain ⟨x₀, hx₀, hc, hy⟩ := hcross d₀ (hk ▸ hd)
      exact ⟨x₀, hx₀, h.plaque ▸ hc, fun y hy' => h.plaque ▸ hy y (hk.trans hy')⟩
  · rcases hcollar q x hx with h | ⟨d₀, hk, hx'⟩
    · exact Or.inl (hleg hx.1 h)
    · obtain ⟨d, hd⟩ := hS.exists_old_copy (d₀ := d₀) fun b => by simp [hk]
      exact Or.inr ⟨d, hd.kind.trans ((N.unpaired_kind fun b => by simp [hk]).trans hk),
        hd.plaque ▸ hx'⟩
  · obtain ⟨hsh, hdx⟩ := hx
    have htr : x ∈ H.trace := by
      rcases hsh with h | h
      · exact Or.inl h
      · obtain ⟨r, -, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion.2 ⟨r, h⟩)
    rcases hpart x ⟨(hS.mem_trace_iff_of_notMem (hS.notMem_frame_of_le hdx)).1 htr, hdx⟩ with
      h | ⟨q, h⟩
    · exact Or.inl (hS.isOnBoundaryLine hdx h)
    · exact Or.inr ⟨q, hleg hdx h⟩

end Network.IsSlitSplice

end DefectTQFT.FRS

end
