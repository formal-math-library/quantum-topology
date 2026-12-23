/-
Splices at fringes are planar and pass the discs as drawn networks do.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.SplicedRibbon
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Legs

/-!
# Properties of networks spliced at fringes

The splice of an outer part with a drawn network along the fringe is planar outside the zones,
its ribbons start, end and pass the discs as those of drawn networks, and its free ends are in
the fixed part.

## Main results

* `DefectTQFT.FRS.IsFringeSplice.planar`, `DefectTQFT.FRS.IsFringeSplice.starts`,
  `DefectTQFT.FRS.IsFringeSplice.ends`, `DefectTQFT.FRS.IsFringeSplice.interval`: the laws along
  the ribbons.
* `DefectTQFT.FRS.IsFringeSplice.free_end`: the free ends.
* `DefectTQFT.FRS.IsFringeSplice.module_spec`, `DefectTQFT.FRS.IsFringeSplice.leg_line`,
  `DefectTQFT.FRS.IsFringeSplice.leg`: module ribbons and legs of boundary fields.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The time at which a spliced ribbon follows the time `τ`. -/
theorem clamp_mem_Icc {a b : ℝ} (h : a ≤ b) (τ : ℝ) : max a (min τ b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D}

/-- The collar and the pushed surface over the rest of the zones avoid the zones. -/
theorem Model.notMem_zones_of_mem_reach {y : X.carrier} (h : y ∈ P.reach P.zonesᶜ) :
    y ∉ P.zones := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨-, h1, -⟩
  · exact fun h => hx (P.push_mem_zones_iff.1 h)
  · exact P.notMem_zones_of_depth_lt h1

/-- Below the line the reach of a set is the collar over it. -/
theorem Model.mem_reach_iff_of_depth_lt {S : Set X.carrier} {y : X.carrier}
    (h : P.depth y < 1) : y ∈ P.reach S ↔ 1 / 2 ≤ P.depth y ∧ P.proj y ∈ S :=
  ⟨fun h' => ⟨P.le_depth_of_mem_reach h', P.proj_mem_of_mem_reach h' h.le⟩,
    fun h' => Or.inr ⟨h'.1, h, h'.2⟩⟩

namespace IsFringeSplice

variable {G₁ V₁ E₁ G V E : Set X.carrier} {disc₁ disc : X.carrier → Net.Disc X.carrier}
  {t : X.Bulk → ℝ → ℝ} {ε : ℝ} {K₁ K H : Network X}
  (S : IsFringeSplice P G₁ V₁ E₁ disc₁ G V E disc t ε K₁ K H)
include S

/-- A spliced ribbon is the leg of a boundary field with the ribbon it comes from. -/
theorem isBoundaryLeg_of_spliced {r : Fin H.graph.ribbons} {r' : Fin K.graph.ribbons} {a b : ℝ}
    {σ : ℝ → ℝ} (hs : Network.IsSplicedStrand K₁ K (P.inside ε) r' (H.strand r) (H.framing r) a b σ)
    {i : X.Bdry} (h : K.IsBoundaryLeg i r') : H.IsBoundaryLeg i r := by
  obtain ⟨c₀, hk, hget⟩ := h
  obtain ⟨c, hc⟩ := S.splice.coupon_out c₀ (S.outer.coupon c₀).1
  exact ⟨c, hc.kind.trans hk, (hc.getElem?_eq_iff (b := (r, true)) rfl
    (S.level_eq hs (e := true) (S.outer.end_out (List.mem_of_getElem? hget))).2.2).2 hget⟩

/-- A spliced ribbon ends as a module ribbon with the ribbon it comes from. -/
theorem endsAsModule_of_spliced {r : Fin H.graph.ribbons} {r' : Fin K.graph.ribbons} {a b : ℝ}
    {σ : ℝ → ℝ} (hs : Network.IsSplicedStrand K₁ K (P.inside ε) r' (H.strand r) (H.framing r) a b σ)
    (h : K.EndsAsModule r') : H.EndsAsModule r := by
  obtain ⟨c₀, hk, hget⟩ := h
  obtain ⟨c, hc⟩ := S.splice.coupon_out c₀ (S.outer.coupon c₀).1
  exact ⟨c, hc.kind ▸ hk, (hc.getElem?_eq_iff (b := (r, true)) rfl
    (S.level_eq hs (e := true) (S.outer.end_out (List.mem_of_getElem? hget))).2.2).2 hget⟩

/-- The legs of boundary fields of the splice come from those of the outer part. -/
theorem exists_of_isBoundaryLeg {i : X.Bdry} {r : Fin H.graph.ribbons}
    (h : H.IsBoundaryLeg i r) : ∃ r' a b σ, K.IsBoundaryLeg i r' ∧
      Network.IsSplicedStrand K₁ K (P.inside ε) r' (H.strand r) (H.framing r) a b σ := by
  obtain ⟨c, hk, hget⟩ := h
  obtain ⟨c₀, hc⟩ := S.copy_of_leg (List.mem_of_getElem? hget) fun c₀ hc ρ e hρ => by
    obtain ⟨ρ', hget', -, hsame⟩ := hc.exists_getElem? hget
    obtain rfl := (K₁.strand_injective ρ ρ' _ (Network.level_mem_Icc true) _
      (Network.level_mem_Icc true) (e.symm.trans hsame.1)).1
    exact (S.drawn.leg_depth i ρ ⟨c₀, hc.kind ▸ hk, hget'⟩ 1
      (right_mem_Icc.2 zero_le_one)).le
  obtain ⟨r', hget', -, hsame⟩ := hc.exists_getElem? hget
  obtain ⟨a, b, σ, -, hs, -⟩ := S.exists_spliced_of_eq (Network.level_mem_Icc true)
    (Network.level_mem_Icc true) (S.outer.end_out (List.mem_of_getElem? hget')) hsame.1
  exact ⟨r', a, b, σ, ⟨c₀, hc.kind ▸ hk, hget'⟩, hs⟩

/-- **Planarity.** -/
theorem planar : H.IsPlanarNearBoundary P P.zonesᶜ := by
  have hsource : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (H.strand r s).1 ∈ P.reach P.zonesᶜ →
      ∃ (N : Network X) (r₀ : Fin N.graph.ribbons), N.IsPlanarNearBoundary P P.zonesᶜ ∧
        ∃ s₀ ∈ Icc (0 : ℝ) 1, H.colouring.ribbon r = N.colouring.ribbon r₀ ∧
          SameAt (H.strand r) (H.framing r) s (N.strand r₀) (N.framing r₀) s₀ := by
    intro r s hs _
    by_cases hin : (H.strand r s).1 ∈ P.inside ε
    · obtain ⟨ρ, u, hu, hcol, hsame⟩ := S.splice.exists_source_in r hs hin
      exact ⟨K₁, ρ, S.drawn.planar, u, hu, hcol, hsame⟩
    · obtain ⟨r', u, hu, hcol, hsame⟩ := S.splice.exists_source_out r hs hin
      exact ⟨K, r', S.outer.planar, u, hu, hcol, hsame⟩
  refine ⟨fun c q hq hmem => ?_, fun r s hs hmem => ?_, fun r s hs hmem => ?_,
    fun r s hs hmem hd => ?_, fun r s hs hmem hd => ?_, fun r s hs hmem hd => ?_⟩
  · rcases S.coupon_cases c with ⟨hsub, -⟩ | ⟨-, c₀, hc⟩
    · exact absurd (hsub (mem_image_of_mem _ hq)) (P.notMem_zones_of_mem_reach hmem)
    rw [hc.plaque] at hmem ⊢
    rcases S.outer.planar.coupon c₀ q hq hmem with ⟨hf, hd⟩ | ⟨hb, x₀, hx₀, hx, hy, hd⟩
    · exact Or.inl ⟨hc.isFanOrEdge hf, hd⟩
    · exact Or.inr ⟨hb.imp hc.isBoundaryFan hc.isBoundaryFieldCoupon, x₀, hx₀, hx,
        fun y e => hy y (hc.kind ▸ e), hd⟩
  · obtain ⟨N, r₀, hN, u, hu, -, hsame⟩ := hsource r s hs hmem
    rw [hsame.1] at hmem ⊢
    exact hN.slice r₀ u hu hmem
  · obtain ⟨N, r₀, hN, u, hu, -, hsame⟩ := hsource r s hs hmem
    rw [hsame.1] at hmem
    exact hsame.2.1.trans (hN.framing r₀ u hu hmem)
  · obtain ⟨N, r₀, hN, u, hu, hcol, hsame⟩ := hsource r s hs hmem
    rw [hsame.1] at hmem hd
    exact hcol.trans (hN.inner r₀ u hu hmem hd)
  · have hout : (H.strand r s).1 ∉ P.inside ε := fun hin => by
      obtain ⟨i, hi⟩ := S.fringe.exists_ring_of_one_le hin hd.ge
      linarith [S.fringe.one_lt_depth_of_mem_ring (P.ring_mono Iio_subset_Iic_self hi)]
    obtain ⟨r', u, hu, -, hsame⟩ := S.splice.exists_source_out r hs hout
    obtain ⟨a, b, σ, hcol, hsp, -⟩ :=
      S.exists_spliced_of_eq hs hu (hsame.1 ▸ hout) hsame.1
    rw [hsame.1] at hmem hd
    obtain ⟨hm, hy⟩ := S.outer.planar.line r' u hu hmem hd
    exact ⟨S.endsAsModule_of_spliced hsp hm, fun y e =>
      hcol.trans (hy y (by rw [← hsame.1]; exact e))⟩
  · have h2 := P.le_depth_of_mem_reach hmem
    by_cases hout : (H.strand r s).1 ∉ P.inside ε
    · obtain ⟨r', u, hu, -, hsame⟩ := S.splice.exists_source_out r hs hout
      obtain ⟨a, b, σ, -, hsp, -⟩ := S.exists_spliced_of_eq hs hu (hsame.1 ▸ hout) hsame.1
      rw [hsame.1] at hmem hd ⊢
      obtain ⟨i, hi, hp⟩ := S.outer.planar.outer r' u hu hmem hd
      exact ⟨i, S.isBoundaryLeg_of_spliced hsp hi, hp⟩
    rcases S.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r', a, b, σ, -, hsp⟩
    · rw [e1] at h2 hd
      rcases S.fringe.kept_cases S.drawn hT with h | ⟨i, h⟩
      · exact absurd h2 (not_le.2 (h s hs))
      · exact absurd hd (not_lt.2 (S.fringe.one_lt_depth_of_mem_ring (h s hs)).le)
    · by_cases hleg : ∃ i, K.IsBoundaryLeg i r'
      · obtain ⟨i, hi⟩ := hleg
        exact ⟨i, S.isBoundaryLeg_of_spliced hsp hi,
          ((S.leg_ribbon hsp hi).2.2.2.1 s hs).1⟩
      push Not at hleg
      rcases S.clamp_cases hsp hleg hs with hm | ⟨i, hi, -⟩
      · exact absurd (hsp.notMem_of_mem_Icc hm) hout
      · exact absurd hd (not_lt.2 (S.fringe.one_lt_depth_of_mem_ring hi).le)

/-- **Every ribbon is outside each disc during one interval.** -/
theorem interval {q : X.carrier} (hq : q ∈ V ∪ E) (r : Fin H.graph.ribbons) :
    OrdConnected {s ∈ Icc (0 : ℝ) 1 | (H.strand r s).1 ∉ P.reach (disc q).openPart} := by
  have hring : ∀ {i : X.Bulk} {y y' : X.carrier},
      y ∈ P.ring i (Iic ((P.zone i).radius + ε)) → y' ∈ P.ring i (Iic ((P.zone i).radius + ε)) →
      y ∈ P.reach (disc q).openPart → y' ∈ P.reach (disc q).openPart := fun hy hy' h => by
    obtain rfl := S.eq_bulkPt hq hy (P.reach_mono (disc q).openPart_subset_carrier h)
    exact Or.inl (S.ring_subset_push hy')
  rcases S.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r', a, b, σ, -, hsp⟩
  · refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun hzR => hx.2 ?_⟩⟩
    have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
    rw [e1] at hzR ⊢
    rcases S.fringe.kept_cases S.drawn hT with h | ⟨i, h⟩
    · exact absurd (P.le_depth_of_mem_reach hzR) (not_le.2 (h z hz1))
    · exact hring (h z hz1) (h x hx.1) hzR
  by_cases hleg : ∃ i, K.IsBoundaryLeg i r'
  · obtain ⟨i, hi⟩ := hleg
    obtain ⟨-, -, hmono, hline, -⟩ := S.leg_ribbon hsp hi
    refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun hzR => hy.2 ?_⟩⟩
    have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
    rw [P.mem_reach_iff_of_depth_lt (hline z hz1).2, (hline z hz1).1] at hzR
    rw [P.mem_reach_iff_of_depth_lt (hline y hy.1).2, (hline y hy.1).1]
    exact ⟨hzR.1.trans (hmono.monotoneOn hz1 hy.1 hz.2), hzR.2⟩
  push Not at hleg
  have hab := hsp.lt.le
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, (H.strand r τ).1 ∈ P.reach (disc q).openPart ↔
      (K.strand r' (σ (max a (min τ b)))).1 ∈ P.reach (disc q).openPart := by
    intro τ hτ
    rw [← (hsp.same _ (clamp_mem_Icc hab τ)).1]
    rcases S.clamp_cases hsp hleg hτ with hm | ⟨i, h1, h2⟩
    · rw [min_eq_left hm.2, max_eq_right hm.1]
    · exact ⟨hring h1 h2, hring h2 h1⟩
  have hmono : ∀ {x y : ℝ}, x ≤ y → σ (max a (min x b)) ≤ σ (max a (min y b)) := fun h =>
    hsp.strictMono.monotoneOn (clamp_mem_Icc hab _) (clamp_mem_Icc hab _)
      (max_le_max le_rfl (min_le_min h le_rfl))
  have hI : ∀ x, σ (max a (min x b)) ∈ Icc (0 : ℝ) 1 := fun x =>
    (hsp.mem_outsideTimes (clamp_mem_Icc hab x)).1
  refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩
  rw [key z ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩]
  exact ((S.outer.interval q hq r').out ⟨hI x, fun h => hx.2 ((key x hx.1).2 h)⟩
    ⟨hI y, fun h => hy.2 ((key y hy.1).2 h)⟩ ⟨hmono hz.1, hmono hz.2⟩).2

/-- **The ribbons of the algebra start in the discs of vertices.** -/
theorem starts {q : X.carrier} (hq : q ∈ V) (r : Fin H.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hA : H.colouring.ribbon r = A)
    (hmem : (H.strand r s).1 ∈ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart))
    (hd : 1 < P.depth (H.strand r s).1) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) (hle : s' ≤ s) :
    (H.strand r s').1 ∈ P.reach (disc q).carrier := by
  have hqV : q ∈ V ∪ E := Or.inl hq
  have hreach : (H.strand r s).1 ∈ P.reach (disc q).carrier :=
    Or.inl (image_mono sdiff_subset hmem)
  rcases S.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r', a, b, σ, hcol, hsp⟩
  · rw [e1] at hd hreach ⊢
    rcases S.fringe.kept_cases S.drawn hT with h | ⟨i, h⟩
    · linarith [h s hs]
    · obtain rfl := S.eq_bulkPt hqV (h s hs) hreach
      exact P.reach_mono (disc _).openPart_subset_carrier (Or.inl (S.ring_subset_push (h s' hs')))
  by_cases hleg : ∃ i, K.IsBoundaryLeg i r'
  · obtain ⟨i, hi⟩ := hleg
    linarith [((S.leg_ribbon hsp hi).2.2.2.1 s hs).2]
  push Not at hleg
  have hab := hsp.lt.le
  set c := max a (min s b) with hc
  have hcI : c ∈ Icc a b := clamp_mem_Icc hab s
  have hK : (K.strand r' (σ c)).1 ∈ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart) ∧
      1 < P.depth (K.strand r' (σ c)).1 := by
    rw [← (hsp.same c hcI).1]
    rcases S.clamp_cases hsp hleg hs with hm | ⟨i, h1, h2⟩
    · rw [hc, min_eq_left hm.2, max_eq_right hm.1]
      exact ⟨hmem, hd⟩
    · obtain rfl := S.eq_bulkPt hqV h1 hreach
      obtain ⟨y, hy, e⟩ := S.ring_subset_push h2
      refine ⟨⟨y, ⟨(disc _).openPart_subset_carrier hy, fun hz => ?_⟩, e⟩,
        S.fringe.one_lt_depth_of_mem_ring h2⟩
      exact hsp.notMem_of_mem_Icc hcI
        (S.fringe.zones_subset_inside (e ▸ P.push_mem_zones_iff.2 hz))
  have hle' : σ (max a (min s' b)) ≤ σ c :=
    hsp.strictMono.monotoneOn (clamp_mem_Icc hab s') hcI
      (max_le_max le_rfl (min_le_min hle le_rfl))
  have h' := S.outer.starts q hq r' (σ c) (hsp.mem_outsideTimes hcI).1 (hcol ▸ hA) hK.1 hK.2 _
    (hsp.mem_outsideTimes (clamp_mem_Icc hab s')).1 hle'
  rw [← (hsp.same _ (clamp_mem_Icc hab s')).1] at h'
  rcases S.clamp_cases hsp hleg hs' with hm | ⟨j, h1, h2⟩
  · rwa [min_eq_left hm.2, max_eq_right hm.1] at h'
  · obtain rfl := S.eq_bulkPt hqV h2 h'
    exact P.reach_mono (disc _).openPart_subset_carrier (Or.inl (S.ring_subset_push h1))

/-- **The ribbons end in the discs of edges.** -/
theorem ends {q : X.carrier} (hq : q ∈ E) (r : Fin H.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hmem : (H.strand r s).1 ∈ P.push '' (disc q).carrier) {s' : ℝ}
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hle : s ≤ s') :
    (H.strand r s').1 ∈ P.push '' (disc q).carrier := by
  have hno : ∀ {i : X.Bulk} {y : X.carrier},
      y ∈ P.ring i (Iic ((P.zone i).radius + ε)) → y ∉ P.push '' (disc q).carrier := fun hy h => by
    obtain rfl := S.eq_bulkPt (Or.inr hq) hy (Or.inl h)
    exact disjoint_left.1 S.division.disjoint (S.division.marks (Or.inl (mem_range_self _))) hq
  have hd : 1 ≤ P.depth (H.strand r s).1 := by
    obtain ⟨y, -, e⟩ := hmem
    exact e ▸ P.one_le_depth_push y
  rcases S.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r', a, b, σ, -, hsp⟩
  · rw [e1] at hd hmem
    rcases S.fringe.kept_cases S.drawn hT with h | ⟨i, h⟩
    · linarith [h s hs]
    · exact absurd hmem (hno (h s hs))
  by_cases hleg : ∃ i, K.IsBoundaryLeg i r'
  · obtain ⟨i, hi⟩ := hleg
    linarith [((S.leg_ribbon hsp hi).2.2.2.1 s hs).2]
  push Not at hleg
  obtain hm | ⟨i, hi, -⟩ := S.clamp_cases hsp hleg hs
  swap
  · exact absurd hmem (hno hi)
  rw [(hsp.same s hm).1] at hmem
  have hK : ∀ u ∈ Icc a b, s ≤ u → (H.strand r u).1 ∈ P.push '' (disc q).carrier := fun u hu h => by
    rw [(hsp.same u hu).1]
    exact S.outer.ends q hq r' (σ s) (hsp.mem_outsideTimes hm).1 hmem _
      (hsp.mem_outsideTimes hu).1 (hsp.strictMono.monotoneOn hm hu h)
  by_contra hne
  rcases le_or_gt s' b with h | h
  · exact hne (hK s' ⟨hm.1.trans hle, h⟩ hle)
  · obtain ⟨i, hi⟩ := S.exit_ring hsp (h.trans_le hs'.2)
    exact hno (hi b (left_mem_Icc.2 hsp.le_one)) (hK b (right_mem_Icc.2 hsp.lt.le) hm.2)

/-- **The free ends are in the fixed part.** -/
theorem free_end (b : Fin H.graph.ribbons × Bool) (hfree : H.graph.IsFree b) :
    (H.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.fixedPart := by
  obtain ⟨r, e⟩ := b
  rcases S.splice.exists_source_level r e with
    ⟨hin, ρ, -, hsame⟩ | ⟨hout, r', -, hsame⟩
  · show (H.strand r (RibbonGraphB.level e)).1 ∈ P.fixedPart
    rw [hsame.1] at hin ⊢
    by_contra hne
    have hleg : ¬ K₁.graph.IsFree (ρ, e) := fun h => hne (S.drawn.free_end (ρ, e) h)
    simp only [RibbonGraphB.IsFree, K₁.annular_eq, true_and, not_forall, not_not] at hleg
    obtain ⟨c₀, top, hleg⟩ := hleg
    obtain ⟨x, hx, hp⟩ := K₁.leg_point hleg
    have hmem := mem_image_of_mem (K₁.plaque c₀) (Network.mk_level_mem_unitSquare hx top)
    rw [hp] at hin
    rcases S.fringe.coupon c₀ with hsub | hd
    · obtain ⟨c, hc⟩ := S.splice.coupon_in c₀ (hsub.trans S.fringe.zones_subset_inside)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hleg
      exact hfree.2 c top (List.mem_of_getElem?
        ((hc.getElem?_eq_iff (b := (r, e)) rfl hsame.1).2 hi))
    · exact disjoint_left.1 hd hmem (subset_closure hin)
  · rw [hsame.1] at hout
    have hleg : ¬ K.graph.IsFree (r', e) := fun h => hout (S.outer.free_end (r', e) h)
    simp only [RibbonGraphB.IsFree, K.annular_eq, true_and, not_forall, not_not] at hleg
    obtain ⟨c₀, top, hleg⟩ := hleg
    obtain ⟨c, hc⟩ := S.splice.coupon_out c₀ (S.outer.coupon c₀).1
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hleg
    exact absurd (List.mem_of_getElem? ((hc.getElem?_eq_iff (b := (r, e)) rfl hsame.1).2 hi))
      (hfree.2 c top)

/-- **The module ribbons** are those of the outer part. -/
theorem module_spec {r : Fin H.graph.ribbons} (h : H.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.depth (H.strand r s).1 = 1 ∧
      ∀ n : TangentSpace (𝓡∂ 2) (H.strand r s).1,
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (H.strand r s).1 n) < 0 →
        IsPositivePair X.orientation (H.strand r s).1 n (curveVelocity (H.strand r) s).1 := by
  obtain ⟨c, hk, hget⟩ := h
  obtain ⟨c₀, hc⟩ := S.copy_of_leg (List.mem_of_getElem? hget) fun c₀ hc ρ e hρ => by
    obtain ⟨ρ', hget', -, hsame⟩ := hc.exists_getElem? hget
    obtain rfl := (K₁.strand_injective ρ ρ' _ (Network.level_mem_Icc true) _
      (Network.level_mem_Icc true) (e.symm.trans hsame.1)).1
    exact (S.drawn.module_line ρ ⟨c₀, hc.kind ▸ hk, hget'⟩ 1 (right_mem_Icc.2 zero_le_one)).le
  obtain ⟨r', hget', -, hsame⟩ := hc.exists_getElem? hget
  obtain ⟨a, b, σ, -, hsp, -⟩ := S.exists_spliced_of_eq (Network.level_mem_Icc true)
    (Network.level_mem_Icc true) (S.outer.end_out (List.mem_of_getElem? hget')) hsame.1
  have hm : K.EndsAsModule r' := ⟨c₀, hc.kind ▸ hk, hget'⟩
  have hline := S.outer.module_line r' hm
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, (K.strand r' u).1 ∉ P.inside ε := fun u hu hin => by
    obtain ⟨i, hi⟩ := S.fringe.exists_ring_of_one_le hin (hline u hu).ge
    linarith [S.fringe.one_lt_depth_of_mem_ring (P.ring_mono Iio_subset_Iic_self hi), hline u hu]
  have hT : σ a = 0 ∧ σ b = 1 := by
    have h0 : (0 : ℝ) ∈ Icc (σ a) (σ b) :=
      hsp.range ▸ ⟨left_mem_Icc.2 zero_le_one, hout 0 (left_mem_Icc.2 zero_le_one)⟩
    have h1 : (1 : ℝ) ∈ Icc (σ a) (σ b) :=
      hsp.range ▸ ⟨right_mem_Icc.2 zero_le_one, hout 1 (right_mem_Icc.2 zero_le_one)⟩
    exact ⟨le_antisymm h0.1 (hsp.mem_outsideTimes (left_mem_Icc.2 hsp.lt.le)).1.1,
      le_antisymm (hsp.mem_outsideTimes (right_mem_Icc.2 hsp.lt.le)).1.2 h1.2⟩
  obtain rfl := (hsp.start_iff S.outer.spliceable S.fringe.spliceable (P.isOpen_inside ε)).2 hT.1
  obtain rfl := (hsp.finish_iff S.outer.spliceable S.fringe.spliceable (P.isOpen_inside ε)).2 hT.2
  obtain ⟨e, -, x, hx, hv⟩ := hsp.same s hs
  have hu := (hsp.mem_outsideTimes hs).1
  refine ⟨by rw [e]; exact hline _ hu, fun n hn => ?_⟩
  have hv' : (curveVelocity (H.strand r) s).1 = x • (curveVelocity (K.strand r') (σ s)).1 :=
    congrArg Prod.fst hv
  have key : ∀ p : X.carrier, p = (K.strand r' (σ s)).1 → ∀ m : TangentSpace (𝓡∂ 2) p,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth p m) < 0 →
      IsPositivePair X.orientation p m (x • (curveVelocity (K.strand r') (σ s)).1) := by
    rintro p rfl m hm'
    exact IsPositivePair.smul_right hx rfl (S.outer.module_forward r' hm (σ s) hu m hm')
  rw [hv']
  exact key _ (congrArg Prod.fst e) n hn

/-- **The legs of boundary fields** go up their lines. -/
theorem leg_line {i : X.Bdry} {r : Fin H.graph.ribbons} (h : H.IsBoundaryLeg i r) :
    StrictMonoOn (fun s => P.depth (H.strand r s).1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, P.proj (H.strand r s).1 = X.bdryPt i ∧
        P.depth (H.strand r s).1 < 1 := by
  obtain ⟨r', a, b, σ, hi, hsp⟩ := S.exists_of_isBoundaryLeg h
  obtain ⟨-, -, hmono, hline, -⟩ := S.leg_ribbon hsp hi
  exact ⟨hmono, hline⟩

/-- **Each boundary insertion has a leg starting at it.** -/
theorem leg (i : X.Bdry) : ∃ r, H.IsBoundaryLeg i r ∧ H.strand r 0 = (X.bdryPt i, 0) := by
  obtain ⟨r', hi, h0⟩ := S.outer.leg i
  have h1 : (K.strand r' 1).1 ∉ P.inside ε := by
    obtain ⟨c₀, -, hget⟩ := hi
    exact S.outer.end_out (List.mem_of_getElem? hget)
  obtain ⟨r, τ, hτ, -, hsame⟩ := S.splice.ribbon_out r' 1 (right_mem_Icc.2 zero_le_one) h1
  obtain ⟨a, b, σ, -, hsp, -⟩ :=
    S.exists_spliced_of_eq hτ (right_mem_Icc.2 zero_le_one) h1 hsame.1
  refine ⟨r, S.isBoundaryLeg_of_spliced hsp hi, ?_⟩
  have ha : 0 < a := lt_of_le_of_ne hsp.nonneg fun e => by
    have := hsp.mem_outsideTimes (left_mem_Icc.2 hsp.lt.le)
    rw [hsp.start e.symm] at this
    exact this.2 (Or.inl (show P.depth _ < _ by rw [h0]; linarith [S.fringe.pos]))
  obtain ⟨ρ, hρ, e0, u, hu, hdu⟩ := (S.leg_ribbon hsp hi).2.2.2.2 ha
  rw [e0]
  obtain ⟨ρ₀, hρ₀, e₀⟩ := S.drawn.leg i
  have hd0 : P.depth (K₁.strand ρ₀ 0).1 = 0 := by
    rw [e₀]
    exact (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary i)
  have hout₀ := S.fringe.leg_out S.drawn hρ₀
  obtain ⟨v, hv, hdv⟩ := intermediate_value_Icc zero_le_one
    (P.continuous_depth.comp_continuousOn (K₁.continuousOn_fst_strand ρ₀))
    (show 1 / 2 + ε ∈ Icc (P.depth (K₁.strand ρ₀ 0).1) (P.depth (K₁.strand ρ₀ 1).1) from
      ⟨by rw [hd0]; linarith [S.fringe.pos], not_lt.1 fun h => hout₀ (Or.inl h)⟩)
  replace hdv : P.depth (K₁.strand ρ₀ v).1 = 1 / 2 + ε := hdv
  have hlt : ∀ {y}, P.depth y = 1 / 2 + ε → P.depth y < 1 := fun h => by
    linarith [S.fringe.small, S.fringe.pos]
  have hflat : ∀ {ρ' : Fin K₁.graph.ribbons} {u' : ℝ}, u' ∈ Icc (0 : ℝ) 1 →
      P.depth (K₁.strand ρ' u').1 = 1 / 2 + ε → (K₁.strand ρ' u').2 = 0 := fun hu' h =>
    (S.drawn.slice_framing hu' (by linarith [S.fringe.pos])
      (P.notMem_zones_of_depth_lt (hlt h))).1
  have hfst : (K₁.strand ρ u).1 = (K₁.strand ρ₀ v).1 :=
    P.isCollar.2.2.2.2.injOn (hlt hdu).le (hlt hdv).le
      (Prod.ext (((S.drawn.leg_line i ρ hρ).2 u hu).trans
        ((S.drawn.leg_line i ρ₀ hρ₀).2 v hv).symm) (hdu.trans hdv.symm))
  obtain rfl := (K₁.strand_injective ρ ρ₀ u hu v hv
    (Prod.ext hfst ((hflat hu hdu).trans (hflat hv hdv).symm))).1
  exact e₀

end IsFringeSplice

end DefectTQFT.FRS

end
