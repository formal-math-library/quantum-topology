/-
The glued network follows the prescription nearly.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionShape

/-!
# The glued network follows the prescription nearly

The collars over the kept circles make up the collar of the sheet, in which the glued network is
the shifted boundary of the pieces.  Around a common circle the lines, the halves of the waiting
squares beside them, the two segments and the bubble make up a connected set, so that all faces
are discs.

## Main results

* `FieldTheoryResults.RTDefect.SeamFill.isNearlyFRS_network`: the prescription up to waiting squares.
-/

open Set Function CategoryTheory MonoidalCategory
open DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

namespace SeamPieces

variable (S : SeamPieces Y)

/-- A point inside a piece goes inside. -/
theorem map_mem_interior {i : S.Index} {x : (S.sheet i).carrier}
    (hx : x ∈ (𝓡∂ 2).interior (S.sheet i).carrier) :
    S.union.map i x ∈ (𝓡∂ 2).interior Y.carrier := by
  by_contra h
  exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx
    (((S.union.isLocalDiffeomorphAt i _ (S.ne_rim_of_interior hx)).isBoundaryPoint_iff
      (by simp)).2 ((𝓡∂ 2).compl_interior.subset h))

/-- The open strips are inside. -/
theorem openStrip_subset_interior (l : S.Seam) :
    S.openStrip l ⊆ (𝓡∂ 2).interior Y.carrier := by
  intro y hy
  obtain ⟨s, x, ⟨hx, -⟩, rfl⟩ := mem_iUnion.1 hy
  by_cases hb : x ∈ (𝓡∂ 2).boundary (S.sheet (S.union.own l s)).carrier
  · obtain ⟨z, hz⟩ := hx.2
    rw [(S.union.isCollar _).2.2.1 x hb] at hz
    exact hz ▸ S.union.seam_interior l s z
  · exact S.map_mem_interior (by
      by_contra h
      exact hb ((𝓡∂ 2).compl_interior.subset h))

/-- A point of an open strip is in no other strip. -/
theorem eq_of_openStrip {l l' : S.Seam} {s : Bool} {x : (S.sheet (S.union.own l s)).carrier}
    (hx : x ∈ S.union.strip l s) (h : S.union.map _ x ∈ S.openStrip l') : l' = l := by
  obtain ⟨s', x', ⟨hx', -⟩, e⟩ := mem_iUnion.1 h
  rcases S.union.eq_cases ⟨_, x'⟩ ⟨_, x⟩ e with e' | ⟨m, r, z, e', e''⟩
  · exact (S.union.strip_unique hx' hx e').1
  · exact (S.union.strip_unique hx' (S.union.rim_mem_strip m r z) e').1.trans
      (S.union.strip_unique hx (S.union.rim_mem_strip m (!r) z) e'').1.symm

/-- A line point of a piece is in its shadow. -/
theorem mem_shadow_of_onLine {i : S.Index} {x : (S.sheet i).carrier}
    (h : (S.net i).IsOnBoundaryLine x) : x ∈ (S.net i).shadow := by
  rcases h with ⟨r, -, hx⟩ | ⟨c, -, hx⟩
  · exact Or.inr (mem_iUnion₂.2 ⟨r, isPlanar_of_isEmpty r, hx⟩)
  · exact Or.inl (mem_iUnion.2 ⟨c, hx⟩)

/-- Beyond the open collar all points of the shadow stay. -/
theorem mem_core_iff_shadow {i : S.Index} {x : (S.sheet i).carrier}
    (hd : 1 ≤ S.union.depth i x) : x ∈ S.core i ↔ x ∈ (S.net i).shadow := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨r, -, h⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨r, isPlanar_of_isEmpty r, h⟩)
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨r, -, h⟩ := mem_iUnion₂.1 h
      refine Or.inr (mem_iUnion₂.2 ⟨r, fun ⟨j, hj⟩ => ?_, h⟩)
      obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨b, hb, -⟩ := S.slotRibbon_spec i j
      rw [hj] at hb
      exact not_lt.2 hd
        (depth_leg_lt_one (S.isFRS i) (S.shifted i) hb hu (S.union.isCollar i))

/-- A boundary coupon with a point in a strip links it to the line there. -/
theorem exists_link_coupon {l : S.Seam} {s : Bool} {c : Fin (S.net _).graph.coupons}
    (hc : IsBoundaryCoupon (S.net (S.union.own l s)) c) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hx : (S.net _).plaque c q ∈ S.union.strip l s) :
    ∃ H, IsPreconnected H ∧ (S.net _).plaque c q ∈ H ∧ H ⊆ S.core _ ∩ S.union.strip l s ∧
      ∃ z ∈ H, S.union.depth _ z = 1 := by
  obtain ⟨x₀, hx₀, hcr, -⟩ := exists_crossing (S.isFRS _) (S.shifted _) hc
  obtain ⟨hS, hle, hmem⟩ := isPreconnected_collarSquare hx₀ hcr
  have hz : ((x₀, 0) : ℝ × ℝ) ∈ Icc x₀ 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, hx₀.2.le⟩, left_mem_Icc.2 zero_le_one⟩
  have hsub : Icc x₀ 1 ×ˢ Icc (0 : ℝ) 1 ⊆ unitSquare :=
    prod_mono (Icc_subset_Icc_left hx₀.1.le) Subset.rfl
  refine ⟨_, hS, mem_image_of_mem _ (hmem q hq hx.1), ?_, _, mem_image_of_mem _ hz,
    (hcr _ (hsub hz)).1.2 rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  refine ⟨Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ (hsub hq')⟩),
    hle _ (mem_image_of_mem _ hq'), ?_⟩
  have h := proj_mem_component (S.union.isCollar _) hS hle (mem_image_of_mem _ hq')
    (mem_image_of_mem _ (hmem q hq hx.1))
  obtain ⟨z, hz'⟩ := hx.2
  rw [← hz'] at h
  have he := connectedComponentIn_eq ((S.union.range_rim l s).subset (mem_range_self z))
  rw [← he, ← S.union.range_rim] at h
  exact h

/-- The line of a strip. -/
def stripLine (l : S.Seam) (s : Bool) : Set (S.sheet (S.union.own l s)).carrier :=
  {x | x ∈ S.union.strip l s ∧ S.union.depth _ x = 1}

/-- It stays. -/
theorem stripLine_subset_core (l : S.Seam) (s : Bool) : S.stripLine l s ⊆ S.core _ :=
  fun x hx => (S.mem_core_iff_shadow hx.2.ge).2
    (S.mem_shadow_of_onLine ((S.shifted _).1 x hx.2))

/-- It is connected. -/
theorem isPreconnected_stripLine (l : S.Seam) (s : Bool) :
    IsPreconnected (S.stripLine l s) := by
  have h : S.stripLine l s = S.union.lift l s '' (({1} : Set ℝ) ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      obtain ⟨q, h1, -, h2⟩ := S.union.exists_lift_eq hx
      exact ⟨q, ⟨h1.trans hd, trivial⟩, h2⟩
    · rintro ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
      obtain rfl : t = 1 := ht
      obtain ⟨h1, h2, -⟩ := S.union.lift_spec l s (q := (1, z)) (right_mem_Icc.2 zero_le_one)
      exact ⟨h1, h2⟩
  rw [h]
  exact (isPreconnected_singleton.prod isPreconnected_univ).image _
    ((S.union.continuousOn_lift l s).mono
      (prod_mono (singleton_subset_iff.2 (right_mem_Icc.2 zero_le_one)) Subset.rfl))

/-- **Every point which stays in a strip is linked to its line there.** -/
theorem exists_link {l : S.Seam} {s : Bool} {x : (S.sheet (S.union.own l s)).carrier}
    (hx : x ∈ S.core _) (hs : x ∈ S.union.strip l s) :
    ∃ H, IsPreconnected H ∧ x ∈ H ∧ H ⊆ S.core _ ∩ S.union.strip l s ∧
      ∃ z ∈ H, S.union.depth _ z = 1 := by
  have hshadow : x ∈ (S.net _).shadow := by
    rcases hx with h | h
    · exact Or.inl h
    · obtain ⟨r, -, h⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨r, isPlanar_of_isEmpty r, h⟩)
  rcases (S.shifted _).2.2.2.2 x ⟨hshadow, hs.1⟩ with
    (⟨r, hr, u, hu, rfl⟩ | ⟨c, hc, q, hq, rfl⟩) | ⟨b, r, hb, u, hu, rfl⟩
  · exact ⟨_, isPreconnected_singleton, rfl, singleton_subset_iff.2 ⟨hx, hs⟩, _, rfl,
      (S.shifted _).2.1 r hr u hu⟩
  · exact S.exists_link_coupon hc hq hs
  · have hsl : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ((S.net _).strand r t).2 = 0 :=
      (S.isPlacedPiece (S.union.own l s)).slice
    by_cases hr : r ∈ range (S.slotRibbon _)
    · obtain ⟨c, q, hq, he⟩ : ∃ c, ∃ q ∈ unitSquare,
          (S.net _).plaque c q = ((S.net _).strand r u).1 := by
        rcases hx with h | h
        · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 h
          exact ⟨c, q, hq, he⟩
        · obtain ⟨r', hr', u', hu', he⟩ := mem_iUnion₂.1 h
          exact absurd ((S.net _).strand_injective r' r u' hu' u hu
            (Prod.ext he ((hsl r' u' hu').trans (hsl r u hu).symm))).1
            (fun e => hr' (e ▸ hr))
      obtain ⟨e, top, hm, -, -⟩ :=
        (S.net _).strand_plaque r c u hu q hq (Prod.ext he.symm (hsl r u hu))
      obtain ⟨c₀, hc₀, hr₀⟩ := id hb
      obtain rfl : top = false := by
        cases top
        · rfl
        · obtain rfl := (S.isPlacedPiece _).upward c true _ hm
          exact absurd hm ((((S.isFRS _).1.2.2.2.2.2 r false).2
            ⟨rfl, Or.inr ⟨b, hb⟩⟩).2 c true)
      obtain rfl := (S.isPlacedPiece _).upward c false _ hm
      obtain rfl := coupon_eq_of_mem_legs hm (List.mem_of_getElem? hr₀)
      dsimp only at hs ⊢
      rw [← he] at hs ⊢
      exact S.exists_link_coupon (Or.inr ⟨b, hc₀⟩) hq hs
    · exact absurd hs (S.union.notMem_strip ⟨hs.1, (S.mem_kept_iff_of_component
        (proj_leg_mem (S.isFRS _) (S.union.isCollar _) (S.shifted _) hb hu)).2
        (S.mem_kept_of_leg hr hb)⟩)

end SeamPieces

namespace SeamFill

variable {S : SeamPieces Y} (F : SeamFill S)

/-- An inner ribbon of a piece runs along its image. -/
theorem strand_side {i : S.Index} {r : Fin (S.net i).graph.ribbons}
    (hr : r ∉ range (S.slotRibbon i)) (u : ℝ) :
    F.network.strand (F.sideRibbon i r) u = (S.union.map i ((S.net i).strand r u).1, 0) := by
  rw [F.sideRibbon_inner hr]
  exact F.gluing.network_strand _ u

/-- The shadow is all of the network. -/
theorem shadow_eq_trace : F.network.shadow = F.network.trace := by
  have := S.wall'.isEmpty_bulk
  exact congrArg₂ (· ∪ ·) rfl (iUnion_congr fun r =>
    iSup_pos (isPlanar_of_isEmpty r))

/-- After their starts the ribbons are inside. -/
theorem inside (R : Fin F.network.graph.ribbons) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (F.network.strand R u).1 ∈ (𝓡∂ 2).interior Y.carrier := by
  obtain ⟨⟨i | l, r⟩ | ⟨l, s⟩, rfl⟩ := F.gluing.ribbonEquiv.surjective R
  · rw [congrArg Prod.fst (F.gluing.network_strand _ u)]
    exact S.map_mem_interior (((S.isFRS i).2.1.1 r.1 (isPlanar_of_isEmpty _)).2 u hu)
  · rw [congrArg Prod.fst (F.gluing.network_strand _ u)]
    exact S.openStrip_subset_interior l
      (F.bubble_strip l ((F.bubble l).core_mem_image r (Ioc_subset_Icc_self hu)))
  · rw [congrArg Prod.fst (F.gluing.network_strand _ u)]
    exact S.openStrip_subset_interior l (F.seg_strip l s u (Ioc_subset_Icc_self hu))

/-- A line point over a kept circle is one of the whole. -/
theorem onLine_side {i : S.Index} {x : (S.sheet i).carrier} (h : (S.net i).IsOnBoundaryLine x)
    (hx : x ∈ collarOver (S.union.depth i) (S.union.proj i) (S.union.kept i)) :
    F.network.IsOnBoundaryLine (S.union.map i x) := by
  rcases h with ⟨r, hr, u, hu, rfl⟩ | ⟨c, hc, q, hq, rfl⟩
  · obtain ⟨c, hc, hrc⟩ := id hr
    obtain ⟨p, hp⟩ := S.exists_isOver hc
    refine Or.inl ⟨_, F.endsAsModule_side hp
      ((S.proj_module_mem (List.mem_of_getElem? hrc) hr hp hu).1 hx.2) hrc, u, hu, ?_⟩
    exact congrArg Prod.fst (F.strand_side (S.notMem_range_of_module hr) u)
  · obtain ⟨p, hp⟩ := S.exists_isOver hc
    refine Or.inr ⟨F.sideCoupon i c, ?_, q, hq, by rw [plaque_side]; rfl⟩
    simpa only [kind_side] using
      (S.kept_coupon_iff hp).2 ((S.proj_mem_of_isOver hp hq hx.1).1 hx.2)

/-- Around a common circle the network is connected. -/
theorem isPreconnected_annulus (l : S.Seam) :
    IsPreconnected (F.network.trace ∩ ⋃ s, S.union.map _ '' S.union.strip l s) := by
  classical
  set Z := F.network.trace ∩ ⋃ s, S.union.map _ '' S.union.strip l s
  have hcont : ∀ s, ContinuousOn (S.union.map (S.union.own l s)) univ := fun s =>
    (S.union.continuous_map _).continuousOn
  have hcore : ∀ s, ∀ H ⊆ S.core _ ∩ S.union.strip l s, S.union.map _ '' H ⊆ Z := by
    rintro s H hH _ ⟨x, hx, rfl⟩
    exact ⟨by rw [F.trace_eq]; exact Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (hH hx).1⟩),
      mem_iUnion.2 ⟨s, mem_image_of_mem _ (hH hx).2⟩⟩
  have hopen : S.openStrip l ⊆ ⋃ s, S.union.map _ '' S.union.strip l s :=
    iUnion_mono fun s => image_mono fun x hx => hx.1
  have hbub : (F.bubble l).image ⊆ Z := fun y hy =>
    ⟨by rw [F.trace_eq]; exact Or.inr (Or.inl (mem_iUnion.2 ⟨l, hy⟩)),
      hopen (F.bubble_strip l hy)⟩
  have hseg : ∀ s, F.seg l s '' Icc 0 1 ⊆ Z := by
    rintro s _ ⟨u, hu, rfl⟩
    exact ⟨by rw [F.trace_eq]; exact Or.inr (Or.inr (mem_iUnion.2 ⟨(l, s), u, hu, rfl⟩)),
      hopen (F.seg_strip l s u hu)⟩
  have hline : ∀ s, S.stripLine l s ⊆ S.core _ ∩ S.union.strip l s := fun s x hx =>
    ⟨S.stripLine_subset_core l s hx, hx.1⟩
  have hend : ∀ s, ((S.net _).strand (S.leg l s) 1).1 ∈ S.core _ ∩ S.union.strip l s := by
    intro s
    have hb := S.isBoundaryLeg_leg l s
    obtain ⟨c, hc, hr⟩ := id hb
    obtain ⟨q, hq, he⟩ := S.exists_end_plaque (List.mem_of_getElem? hr)
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rw [show (level true : ℝ) = 1 from rfl] at he
    refine ⟨Or.inl (mem_iUnion.2 ⟨c, q, hq, he.symm⟩),
      (depth_leg_lt_one (S.isFRS _) (S.shifted _) hb h1 (S.union.isCollar _)).le, ?_⟩
    have h := proj_leg_mem (S.isFRS _) (S.union.isCollar _) (S.shifted _) hb h1
    rw [S.bdryPt_port, ← S.union.range_rim] at h
    exact h
  choose H hHc hHmem hHsub z hz hzd using fun s => S.exists_link (hend s).1 (hend s).2
  set M₁ : Bool → Set Y.carrier := fun s => F.seg l s '' Icc 0 1 ∪
    (S.union.map _ '' H s ∪ S.union.map _ '' S.stripLine l s)
  have hM₁ : ∀ s, IsPreconnected (M₁ s) := fun s => by
    refine IsPreconnected.union (S.union.map _ ((S.net _).strand (S.leg l s) 1).1)
      ⟨1, right_mem_Icc.2 zero_le_one, F.seg_one l s⟩
      (Or.inl (mem_image_of_mem _ (hHmem s)))
      (isPreconnected_Icc.image _ (F.seg_smooth l s).continuousOn) ?_
    exact IsPreconnected.union' ⟨S.union.map _ (z s), mem_image_of_mem _ (hz s),
      mem_image_of_mem _ ⟨(hHsub s (hz s)).2, hzd s⟩⟩
      ((hHc s).image _ ((hcont s).mono (subset_univ _)))
      ((S.isPreconnected_stripLine l s).image _ ((hcont s).mono (subset_univ _)))
  have hM₁sub : ∀ s, M₁ s ⊆ Z := fun s =>
    union_subset (hseg s) (union_subset (hcore s _ (hHsub s)) (hcore s _ (hline s)))
  have hstart : ∀ s, F.bubblePt l (sideSlot s) ∈ M₁ s ∧
      F.bubblePt l (sideSlot s) ∈ (F.bubble l).image := fun s =>
    ⟨Or.inl ⟨0, left_mem_Icc.2 zero_le_one, F.seg_zero l s⟩, (F.bubble l).pt_mem_image _⟩
  set M := (F.bubble l).image ∪ M₁ false ∪ M₁ true
  have hM : IsPreconnected M :=
    (((F.bubble_connected l).union' ⟨_, (hstart false).2, (hstart false).1⟩ (hM₁ false))).union'
      ⟨_, Or.inl (hstart true).2, (hstart true).1⟩ (hM₁ true)
  have hMsub : M ⊆ Z := union_subset (union_subset hbub (hM₁sub false)) (hM₁sub true)
  have hM₁M : ∀ s, M₁ s ⊆ M := by
    intro s
    cases s
    exacts [fun y hy => Or.inl (Or.inr hy), fun y hy => Or.inr hy]
  refine isPreconnected_of_forall (F.bubblePt l (sideSlot false)) fun y hy => ?_
  have hx₀ : F.bubblePt l (sideSlot false) ∈ M := hM₁M _ (hstart false).1
  obtain ⟨s, x, hx, rfl⟩ := mem_iUnion.1 hy.2
  have hT := hy.1
  rw [F.trace_eq] at hT
  rcases hT with hT | hT
  · obtain ⟨j, x', hx', e⟩ := mem_iUnion.1 hT
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (S.eq_of_map_core hx' e)
    obtain rfl := eq_of_heq e'
    obtain ⟨H', hc', hm', hs', z', hz', hzd'⟩ := S.exists_link hx' hx
    refine ⟨M ∪ S.union.map _ '' H', union_subset hMsub (hcore s _ hs'), Or.inl hx₀,
      Or.inr (mem_image_of_mem _ hm'), ?_⟩
    exact hM.union' ⟨S.union.map _ z', hM₁M s (Or.inr (Or.inr (mem_image_of_mem _
      ⟨(hs' hz').2, hzd'⟩))), mem_image_of_mem _ hz'⟩
      (hc'.image _ ((hcont s).mono (subset_univ _)))
  · refine ⟨M, hMsub, hx₀, ?_, hM⟩
    rcases hT with hT | hT
    · obtain ⟨l', hl'⟩ := mem_iUnion.1 hT
      obtain rfl := S.eq_of_openStrip hx (F.bubble_strip l' hl')
      exact Or.inl (Or.inl hl')
    · obtain ⟨⟨l', s'⟩, u, hu, he⟩ := mem_iUnion.1 hT
      obtain rfl := S.eq_of_openStrip hx (he ▸ F.seg_strip l' s' u hu)
      exact hM₁M s' (Or.inl ⟨u, hu, he⟩)

/-- **The glued network follows the prescription nearly.** -/
theorem isNearlyFRS_network [T2Space Y.carrier] [CompactSpace Y.carrier] :
    IsNearlyFRS F.network := by
  obtain ⟨D, Pr, hcol, hD, hDP⟩ := S.union.exists_isCollar
  refine ⟨F.shape, F.field, F.target, F.free, fun R u _ => rfl, fun R u hu => F.inside R hu,
    fun R u _ => rfl, ?_, D, Pr, hcol, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b' R hR
    obtain ⟨i, b, r, hk, hb, rfl, rfl⟩ := F.exists_of_isBoundaryLeg hR
    rw [F.strand_side (S.notMem_range_of_leg hb hk), ((S.isFRS i).2.1.2.2.1 b r hb).1,
      S.bdryPt_insertion]
  · intro y hy
    obtain ⟨i, x, hx, rfl⟩ := (hD y).1 hy.le
    rw [(hDP i x hx).1] at hy
    exact F.onLine_side ((S.shifted i).1 x hy) hx
  · intro R hR u hu
    obtain ⟨i, c, r, p, hp, hk, hm, hr, rfl⟩ := F.exists_of_endsAsModule hR
    have hd := (S.shifted i).2.1 r hm u hu
    rw [F.strand_side (S.notMem_range_of_module hm),
      (hDP i _ ⟨hd.le, (S.proj_module_mem (List.mem_of_getElem? hr) hm hp hu).2 hk⟩).1, hd]
  · intro K hK
    rcases F.coupon_cases K with ⟨i, c, rfl⟩ | ⟨l, c, rfl⟩
    swap
    · simp only [kind_bubble] at hK
      rcases F.bubble_shape l c with ⟨hk, -⟩ | ⟨hk, -⟩ <;> simp [hk] at hK
    simp only [kind_side] at hK ⊢
    obtain ⟨p, hp⟩ := S.exists_isOver (S.isBoundaryCoupon_of_sideKind hK)
    have hk := (S.kept_coupon_iff hp).1 hK
    obtain ⟨x₀, hx₀, hcr, hy₀⟩ := (S.shifted i).2.2.1 c (S.isBoundaryCoupon_of_sideKind hK)
    have hcollar : ∀ q ∈ unitSquare, S.union.depth i ((S.net i).plaque c q) ≤ 1 →
        (S.net i).plaque c q ∈ collarOver (S.union.depth i) (S.union.proj i) (S.union.kept i) :=
      fun q hq h => ⟨h, (S.proj_mem_of_isOver hp hq h).2 hk⟩
    rw [plaque_side]
    refine ⟨x₀, hx₀, fun q hq => ?_, fun y' hy' => ?_⟩
    · show (D (S.union.map i _) = 1 ↔ _) ∧ (D (S.union.map i _) < 1 ↔ _)
      rcases le_or_gt (S.union.depth i ((S.net i).plaque c q)) 1 with h | h
      · rw [(hDP i _ (hcollar q hq h)).1]
        exact hcr q hq
      · have h' : 1 < D (S.union.map i ((S.net i).plaque c q)) := not_le.1 fun hle =>
          not_lt.2 ((S.depth_le_iff hD).1 hle).1 h
        exact ⟨⟨fun e => absurd e h'.ne', fun e => absurd ((hcr q hq).1.2 e) h.ne'⟩,
          ⟨fun e => absurd e h'.not_gt, fun e => absurd ((hcr q hq).2.2 e) h.not_gt⟩⟩
    · rcases hp with ⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩
      · simp only [SeamPieces.sideKind, hy, dif_pos hk, CouponKind.boundaryVertex.injEq] at hy'
        obtain ⟨t, ht, hty⟩ := hy₀ y hy
        have hq : ((x₀, t) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
        refine ⟨t, ht, ?_⟩
        show Pr (S.union.map i _) = _
        rw [(hDP i _ (hcollar _ hq ((hcr _ hq).1.2 rfl).le)).2, hty, ← hy']
      · simp [SeamPieces.sideKind, hb, hk] at hy'
  · rintro b' y ⟨hyd, hyp⟩
    obtain ⟨i, x, hx, rfl⟩ := (hD y).1 hyd
    obtain ⟨j, b, hk, rfl⟩ := S.exists_insertion b'
    rw [(hDP i x hx).2, S.bdryPt_insertion] at hyp
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (S.union.eq_of_map_eq
      (p := ⟨i, S.union.proj i x⟩) (q := ⟨j, (S.sheet j).bdryPt b⟩) hyp
      ((S.union.mem_kept_iff _ _).1 hx.2).2)
    rcases (S.shifted i).2.2.2.1 b x ⟨hx.1, eq_of_heq e⟩ with
      ⟨r, hr, u, hu, rfl⟩ | ⟨c, hc, q, hq, rfl⟩
    · exact Or.inl ⟨_, F.isBoundaryLeg_side hr hk, u, hu,
        congrArg Prod.fst (F.strand_side (S.notMem_range_of_leg hr hk) u)⟩
    · exact Or.inr ⟨F.sideCoupon i c, by simp [kind_side, SeamPieces.sideKind, hc, hk], q, hq,
        by rw [plaque_side]; rfl⟩
  · rintro y ⟨hy, hyd⟩
    obtain ⟨i, x, hx, rfl⟩ := (hD y).1 hyd
    rw [F.shadow_eq_trace, F.trace_iff (Or.inr hx)] at hy
    have hsh : x ∈ (S.net i).shadow := by
      rcases hy with h | h
      · exact Or.inl h
      · obtain ⟨r, -, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨r, isPlanar_of_isEmpty r, h⟩)
    rcases (S.shifted i).2.2.2.2 x ⟨hsh, hx.1⟩ with h | ⟨b, r, hb, u, hu, rfl⟩
    · exact Or.inl (F.onLine_side h hx)
    · have hk := (S.mem_kept_iff_of_component
        (proj_leg_mem (S.isFRS _) (S.union.isCollar _) (S.shifted _) hb hu)).1 hx.2
      exact Or.inr ⟨_, _, F.isBoundaryLeg_side hb hk, u, hu,
        congrArg Prod.fst (F.strand_side (S.notMem_range_of_leg hb hk) u)⟩
  · refine S.union.hasDiscFaces (fun i x hx => (hDP i x hx).1)
      (by rw [F.shadow_eq_trace]; exact F.network.isClosed_trace)
      (S := fun i => (S.net i).shadow) (fun i => ?_) S.faces
      (fun i x hx => S.mem_shadow_of_onLine ((S.shifted i).1 x hx))
      (fun i x hx => by rw [F.shadow_eq_trace, F.trace_iff (Or.inl hx), S.mem_core_iff_shadow hx])
      fun l => by rw [F.shadow_eq_trace]; exact F.isPreconnected_annulus l
    rw [show (S.net i).shadow = (S.net i).trace from congrArg₂ (· ∪ ·) rfl
      (iUnion_congr fun r => iSup_pos (isPlanar_of_isEmpty r))]
    exact (S.net i).isClosed_trace
  · rintro K ⟨hK, -⟩ q hq
    refine not_le.1 fun hle => ?_
    rcases F.coupon_cases K with ⟨i, c, rfl⟩ | ⟨l, c, rfl⟩
    · rw [plaque_side] at hle
      have hx := (S.depth_le_iff hD).1 hle
      by_cases hc : IsBoundaryCoupon (S.net i) c
      · obtain ⟨p, hp⟩ := S.exists_isOver hc
        have h := (S.kept_coupon_iff hp).2 ((S.proj_mem_of_isOver hp hq hx.1).1 hx.2)
        rw [← kind_side F, hK] at h
        simp at h
      · exact not_lt.2 hx.1 (one_lt_depth_plaque (S.isFRS i) (S.shifted i) hc hq)
    · rw [plaque_bubble] at hle
      obtain ⟨i, x, hx, e⟩ := (hD _).1 hle
      exact (notMem_of_openStrip (S := S) (l := l) (i := i) (x := x)
        (e ▸ F.bubble_strip l ((F.bubble l).plaque_mem_image c hq))).2 hx

end SeamFill

end FieldTheoryResults.RTDefect

end
