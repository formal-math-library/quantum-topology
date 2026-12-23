/-
One disc of a drawn network with the content of another drawn network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Exists
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Copy

/-!
# Replacing the content of a disc

Two networks drawn with a common disc are spliced along it.  Each ribbon of the splice ends as a
module ribbon, as the ribbon of a boundary field, or as a column of a bulk field exactly when its
sources do.

## Main definitions

* `DefectTQFT.FRS.IsReplacement`: such a splice, with all data.

## Main results

* `DefectTQFT.FRS.exists_isReplacement`: replacements exist.
* `DefectTQFT.FRS.IsReplacement.source`: the sources of a point of a spliced ribbon.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- A ribbon is the ribbon of one boundary field at most. -/
theorem Network.IsBoundaryLeg.unique {N : Network X} {b b' : X.Bdry}
    {r : Fin N.graph.ribbons} (h : N.IsBoundaryLeg b r) (h' : N.IsBoundaryLeg b' r) : b = b' := by
  obtain ⟨i, hi, hli⟩ := h
  obtain ⟨j, hj, hlj⟩ := h'
  have hij : i = j := by
    by_contra hne
    exact N.graph.legs_disjoint i false j false (fun e => hne (congrArg Prod.fst e))
      (List.mem_of_getElem? hli) (List.mem_of_getElem? hlj)
  rw [hij, hj] at hi
  exact (CouponKind.boundaryField.injEq _ _).mp hi.symm

/-- The splice `H` has the content of the disc of `q` in `K` and the rest of `K'`. -/
structure IsReplacement (P : Model D) (G V E : Set X.carrier)
    (disc : X.carrier → Net.Disc X.carrier) (K : Network X) (G' V' E' : Set X.carrier)
    (disc' : X.carrier → Net.Disc X.carrier) (K' : Network X) (q : X.carrier) (c : ℝ)
    (H : Network X) : Prop where
  drawn : IsDrawnAlong P G V E disc K
  drawn' : IsDrawnAlong P G' V' E' disc' K'
  side : (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E')
  disc_eq : disc' q = disc q
  near : ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G'
  net_eq : ∀ b, X.bulkPt b = q → G ∩ (disc q).carrier = G' ∩ (disc q).carrier
  half_lt : 1 / 2 < c
  lt_one : c < 1
  band : ∃ U, IsOpen U ∧ frontier (P.openReach c (disc q).openPart) ⊆ U ∧
    K.IsSpliceable (P.openReach c (disc q).openPart) U ∧
    K'.IsSpliceable (P.openReach c (disc q).openPart) U ∧
    Network.AgreeOn D.height K K' U ∧ ∀ x ∈ U, 0 < D.height x
  splice : Network.IsSplice (P.openReach c (disc q).openPart) K K' H
  coupon : ∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
    Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier)
  coupon' : ∀ i, K'.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
    Disjoint (K'.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier)

/-- **Replacements exist.** -/
theorem exists_isReplacement (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K')
    (hside : (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E')) (hd : disc' q = disc q)
    (hGG' : ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hbulk : ∀ b, X.bulkPt b = q → G ∩ (disc q).carrier = G' ∩ (disc q).carrier) :
    ∃ c H, IsReplacement P G V E disc K G' V' E' disc' K' q c H := by
  obtain ⟨c, hc, U, hU, hfr, hpos, hs, hs', hag, hcp, hcp'⟩ :=
    hK.exists_isSpliceable hK' hside hd hGG'
  obtain ⟨H, hH⟩ := Network.exists_isSplice hs hs' (P.isOpen_openReach hc.2 (disc q).isOpen_openPart)
    hU hfr hpos hag
  exact ⟨c, H, hK, hK', hside, hd, hGG', hbulk, hc.1, hc.2, ⟨U, hU, hfr, hs, hs', hag, hpos⟩,
    hH, hcp, hcp'⟩

namespace IsDrawnAlong

/-- **Crossing points.** A ribbon passes the frontier of the region over a disc at a rim point, or
at depth `c` as the ribbon of the boundary field at the centre. -/
theorem frontier_cases (hK : IsDrawnAlong P G V E disc K) (hq : q ∈ V ∪ E) (hc : 1 / 2 ≤ c)
    (hc1 : c < 1) {ρ : Fin K.graph.ribbons} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hfr : (K.strand ρ u).1 ∈ frontier (P.openReach c (disc q).openPart)) :
    (∃ x ∈ (disc q).rim, (K.strand ρ u).1 = P.push x) ∨
      (P.depth (K.strand ρ u).1 = c ∧
        ∃ b, K.IsBoundaryLeg b ρ ∧ P.proj (K.strand ρ u).1 = X.bdryPt b ∧ X.bdryPt b = q) := by
  rcases P.frontier_openReach_subset hc1 (disc q).isOpen_openPart hfr with
    ⟨x, hx, e⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨x, (disc q).frontier_openPart_subset hx, e.symm⟩
  · obtain ⟨b, -, hb⟩ := hK.strand_leg hu (hc.trans h1) h2
    exact absurd (hb ▸ Or.inr (mem_range_self b))
      (hK.notMem_markSet hq ((disc q).frontier_openPart_subset h3))
  · obtain ⟨b, hb, hpb⟩ := hK.strand_leg hu (h1 ▸ hc) (h1.trans_lt hc1)
    exact Or.inr ⟨h1, b, hb, hpb,
      hK.bdryPt_eq hq (hpb ▸ (disc q).closure_openPart_subset h2)⟩

/-- Module ribbons are those at depth `1` among the ribbons over pushed rim points. -/
theorem endsAsModule_iff_of_rim (hK : IsDrawnAlong P G V E disc K) (hq : q ∈ V ∪ E)
    {x : X.carrier} (hx : x ∈ (disc q).rim) {ρ : Fin K.graph.ribbons} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (e : (K.strand ρ u).1 = P.push x) :
    K.EndsAsModule ρ ↔ P.depth (P.push x) = 1 := by
  refine ⟨fun h => e ▸ hK.module_line ρ h u hu, fun h => ?_⟩
  exact (hK.planar.line ρ u hu (e.symm ▸ hK.push_mem_reach_rest hq hx) (e.symm ▸ h)).1

/-- A column stays in its zone, so it does not pass the frontier. -/
theorem not_isVertical_of_frontier (hK : IsDrawnAlong P G V E disc K) (hq : q ∈ V ∪ E)
    (hc : 1 / 2 ≤ c) (hc1 : c < 1) {ρ : Fin K.graph.ribbons} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hfr : (K.strand ρ u).1 ∈ frontier (P.openReach c (disc q).openPart)) (b : X.Bulk)
    (above : Bool) : ¬ K.IsVertical b above ρ := by
  intro h
  have hz := hK.column b ρ above h u hu
  rcases hK.frontier_cases hq hc hc1 hu hfr with ⟨x, hx, e⟩ | ⟨hd, -⟩
  · exact hK.notMem_zones hq hx
      (P.push_mem_zones_iff.1 (e ▸ mem_iUnion.2 ⟨b, hz⟩))
  · linarith [P.one_lt_depth_of_mem_zone ((P.zone b).openPart_subset_carrier hz)]

end IsDrawnAlong

namespace IsReplacement

variable (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
include h

theorem mem_union : q ∈ V ∪ E :=
  h.side.elim (fun e => Or.inl e.1) fun e => Or.inr e.1

theorem mem_union' : q ∈ V' ∪ E' :=
  h.side.elim (fun e => Or.inl e.2) fun e => Or.inr e.2

theorem isOpen_region : IsOpen (P.openReach c (disc q).openPart) :=
  P.isOpen_openReach h.lt_one (disc q).isOpen_openPart

theorem coupon_left (i : Fin K.graph.coupons) :
    K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K.plaque i '' RibbonGraphB.unitSquare)
        (closure (P.openReach c (disc q).openPart)) := by
  obtain ⟨U, -, -, hs, -⟩ := h.band
  exact hs.coupon i

theorem coupon_right (i : Fin K'.graph.coupons) :
    K'.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K'.plaque i '' RibbonGraphB.unitSquare)
        (closure (P.openReach c (disc q).openPart)) := by
  obtain ⟨U, -, -, -, hs', -⟩ := h.band
  exact hs'.coupon i

/-- **The sources of a point** have the colour, the point, the direction and the named ends of
the spliced ribbon. -/
theorem source (r : Fin H.graph.ribbons) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((H.strand r τ).1 ∈ P.openReach c (disc q).openPart ∧
      ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = K.colouring.ribbon ρ ∧
        SameAt (H.strand r) (H.framing r) τ (K.strand ρ) (K.framing ρ) s ∧
        (H.EndsAsModule r ↔ K.EndsAsModule ρ) ∧
        (∀ b, H.IsBoundaryLeg b r ↔ K.IsBoundaryLeg b ρ) ∧
        ∀ b above, H.IsVertical b above r ↔ K.IsVertical b above ρ) ∨
    ((H.strand r τ).1 ∉ P.openReach c (disc q).openPart ∧
      ∃ r', ∃ s ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = K'.colouring.ribbon r' ∧
        SameAt (H.strand r) (H.framing r) τ (K'.strand r') (K'.framing r') s ∧
        (H.EndsAsModule r ↔ K'.EndsAsModule r') ∧
        (∀ b, H.IsBoundaryLeg b r ↔ K'.IsBoundaryLeg b r') ∧
        ∀ b above, H.IsVertical b above r ↔ K'.IsVertical b above r') := by
  obtain ⟨U, -, -, hs, hs', -⟩ := h.band
  have hO := h.isOpen_region
  have hc1 := h.lt_one
  have hch := h.half_lt.le
  -- the named ends agree where ribbons cross
  have hmod : ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      (K.strand ρ u).1 ∈ frontier (P.openReach c (disc q).openPart) →
      K.strand ρ u = K'.strand r' t → (K.EndsAsModule ρ ↔ K'.EndsAsModule r') := by
    intro ρ u hu r' t ht hfr e
    rcases h.drawn.frontier_cases h.mem_union hch hc1 hu hfr with ⟨x, hx, hp⟩ | ⟨hd, -⟩
    · rw [h.drawn.endsAsModule_iff_of_rim h.mem_union hx hu hp,
        h.drawn'.endsAsModule_iff_of_rim h.mem_union' (h.disc_eq ▸ hx) ht (e ▸ hp)]
    · refine iff_of_false (fun hm => ?_) fun hm => ?_
      · linarith [h.drawn.module_line ρ hm u hu]
      · have := h.drawn'.module_line r' hm t ht
        rw [← e] at this
        linarith
  have hleg : ∀ b, ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      (K.strand ρ u).1 ∈ frontier (P.openReach c (disc q).openPart) →
      K.strand ρ u = K'.strand r' t → (K.IsBoundaryLeg b ρ ↔ K'.IsBoundaryLeg b r') := by
    intro b ρ u hu r' t ht hfr e
    rcases h.drawn.frontier_cases h.mem_union hch hc1 hu hfr with
      ⟨x, -, hp⟩ | ⟨hd, b₁, hb₁, hp₁, -⟩
    · refine iff_of_false (fun hl => ?_) fun hl => ?_
      · exact absurd (h.drawn.leg_depth b ρ hl u hu)
          (not_lt.2 (hp ▸ P.one_le_depth_push x))
      · exact absurd (h.drawn'.leg_depth b r' hl t ht)
          (not_lt.2 ((e ▸ hp : (K'.strand r' t).1 = P.push x) ▸ P.one_le_depth_push x))
    · have e1 : (K'.strand r' t).1 = (K.strand ρ u).1 := congrArg Prod.fst e.symm
      obtain ⟨b₂, hb₂, hp₂⟩ := h.drawn'.strand_leg ht (by rw [e1, hd]; exact hch)
        (by rw [e1, hd]; exact hc1)
      have hbb : b₁ = b₂ := X.bdryPt_injective (hp₁.symm.trans ((congrArg P.proj e1.symm).trans hp₂))
      constructor
      · intro hl
        rw [hl.unique hb₁, hbb]
        exact hb₂
      · intro hl
        rw [hl.unique hb₂, ← hbb]
        exact hb₁
  have hvert : ∀ b above, ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
      (K.strand ρ u).1 ∈ frontier (P.openReach c (disc q).openPart) →
      K.strand ρ u = K'.strand r' t → (K.IsVertical b above ρ ↔ K'.IsVertical b above r') :=
    fun b above ρ u hu r' t ht hfr e => iff_of_false
      (h.drawn.not_isVertical_of_frontier h.mem_union hch hc1 hu hfr b above)
      (h.drawn'.not_isVertical_of_frontier h.mem_union' hch hc1 ht
        (by rw [h.disc_eq, ← e]; exact hfr) b above)
  have em := h.splice.endsAt_iff_source hs hs' hO
    (fun k => (∃ x, k = .boundaryVertex x) ∨ ∃ b, k = .boundaryField b) 0 hmod r hτ
  have el := fun b => h.splice.endsAt_iff_source hs hs' hO (· = .boundaryField b) 1 (hleg b) r hτ
  have ev := fun b (above : Bool) => h.splice.endsAt_iff_source hs hs' hO (· = .bulkField b)
    (if above then 0 else 2) (hvert b above) r hτ
  by_cases hin : (H.strand r τ).1 ∈ P.openReach c (disc q).openPart
  · obtain ⟨ρ, s, hs₀, hcol, hsame⟩ := h.splice.exists_source_in r hτ hin
    exact Or.inl ⟨hin, ρ, s, hs₀, hcol, hsame, em.1 hin ρ s hs₀ hsame.1,
      fun b => (el b).1 hin ρ s hs₀ hsame.1, fun b above => (ev b above).1 hin ρ s hs₀ hsame.1⟩
  · obtain ⟨r', s, hs₀, hcol, hsame⟩ := h.splice.exists_source_out r hτ hin
    exact Or.inr ⟨hin, r', s, hs₀, hcol, hsame, em.2 hin r' s hs₀ hsame.1,
      fun b => (el b).2 hin r' s hs₀ hsame.1, fun b above => (ev b above).2 hin r' s hs₀ hsame.1⟩

end IsReplacement

end DefectTQFT.FRS

end
