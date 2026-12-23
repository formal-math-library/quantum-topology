/-
Changes of networks in rings around points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Circle
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# Splices in rings

Where a network in a ring is one planar ribbon along a radius, a planar network which agrees with it
near the two circles can be spliced into it along both.  Arcs of circles around the centre and their
signs are kept by planar networks which agree.

## Main results

* `DefectTQFT.FRS.Network.isSpliceable_of_line`: cutting along a circle across a radial ribbon.
* `DefectTQFT.FRS.Network.exists_ringSplice`: splicing along the two circles of a ring.
* `DefectTQFT.FRS.Network.IsArcAt.of_agreeOn`, `DefectTQFT.FRS.Network.Heads.of_agreeOn`: arcs and
  signs in agreeing networks.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {W : Net.Disc X.carrier} {M : Network X}

omit [RightRigidCategory C] in
/-- The circle of a concentric disc lies in each ring around its radius. -/
theorem rim_shrink_subset_openRing {u₁ u₂ c : ℝ} (hc : c ∈ Ioo u₁ u₂) (hc0 : 0 < c)
    (hcW : c ≤ W.radius) : (W.shrink c hc0 hcW).rim ⊆ W.openRing u₁ u₂ := by
  rintro x ⟨hxs, hx⟩
  refine ⟨hxs, ?_⟩
  show dist (W.coord x) W.centre ∈ Ioo u₁ u₂
  rw [show dist (W.coord x) W.centre = c from mem_sphere.1 hx]
  exact hc

/-- **A network crossing a circle on a radius can be cut there.** -/
theorem isSpliceable_of_line (hoff : W.radius < W.centre 0) {u₁ u₂ c β : ℝ} (hc0 : 0 < c)
    (hc : c ∈ Ioo u₁ u₂) (hu : u₂ ≤ W.radius)
    (hband : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (M.strand r s).1 ∈ W.openRing u₁ u₂ →
      (M.strand r s).2 = 0 ∧ M.framing r s = (0, 1))
    (hcoupon : ∀ i, Disjoint (M.plaque i '' unitSquare) (W.openRing u₁ u₂))
    (hend : ∀ r e, (M.strand r (level e)).1 ∉ W.openRing u₁ u₂)
    (hline : ∀ ρ ∈ Ioo u₁ u₂, ∀ φ,
      W.coord.symm (Net.polar W.centre ρ φ) ∈ M.trace ↔ Net.dir φ = Net.dir β) :
    M.IsSpliceable (W.shrink c hc0 (hc.2.le.trans hu)).openPart (W.openRing u₁ u₂) := by
  have hsub := rim_shrink_subset_openRing (W := W) hc hc0 (hc.2.le.trans hu)
  have hpt : ∀ x ∈ M.trace ∩ (W.shrink c hc0 (hc.2.le.trans hu)).rim,
      x = W.coord.symm (Net.polar W.centre c β) := by
    rintro x ⟨hxt, hx⟩
    obtain ⟨α, hα⟩ := Net.Disc.exists_polar_eq_of_mem_openRing (hsub hx)
    rw [show dist (W.coord x) W.centre = c from mem_sphere.1 hx.2] at hα
    have hdir := (hline c hc α).1 (by rw [hα]; exact hxt)
    rw [← hα, Net.polar, Net.polar, hdir]
  refine isSpliceable_openPart hsub hband
    (fun i => (hcoupon i).mono_right hsub) (fun r e h => hend r e (hsub h))
    (fun x hx y hy => (hpt x hx).trans (hpt y hy).symm) fun x hx => ?_
  rw [hpt x hx]
  have hcI : c ∈ Icc 0 W.radius := ⟨hc0.le, hc.2.le.trans hu⟩
  set f := fun ρ => W.coord.symm (Net.polar W.centre ρ β) with hf
  have hmaps : MapsTo f (Ioo c u₂) (M.trace \ (W.shrink c hc0 (hc.2.le.trans hu)).carrier) := by
    intro ρ hρ
    refine ⟨(hline ρ ⟨hc.1.trans hρ.1, hρ.2⟩ β).2 rfl, fun h => ?_⟩
    have hd := (Net.Disc.polar_mem_openRing (W := W) (a := u₁) (b := u₂) hoff
      ⟨hc0.le.trans hρ.1.le, hρ.2.le.trans hu⟩ β).2
    have hle : dist (W.coord (f ρ)) W.centre ≤ c := mem_closedBall.1 h.2
    linarith [hρ.1]
  have hcont : ContinuousWithinAt f (Icc c u₂) c := by
    have hup : MapsTo (fun ρ => Net.polar W.centre ρ β) (Icc c u₂)
        (closedBall W.centre W.radius ∩ Net.upper) := fun ρ hρ => by
      have hρI : ρ ∈ Icc 0 W.radius := ⟨hc0.le.trans hρ.1, hρ.2.trans hu⟩
      obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff hρI β
      refine ⟨mem_closedBall.2 ?_, by simpa only [h2] using W.coord_nonneg h1.1⟩
      rw [Net.dist_polar, abs_of_nonneg hρI.1]
      exact hρI.2
    exact (W.continuousOn_coord_symm.comp (f := fun ρ => Net.polar W.centre ρ β)
      (by unfold Net.polar; fun_prop) hup) c (left_mem_Icc.2 hc.2.le)
  exact (hcont.mono Ioo_subset_Icc_self).mem_closure
    (by rw [closure_Ioo hc.2.ne]; exact left_mem_Icc.2 hc.2.le) hmaps

/-- **Splices in rings.**  A network `N` which in the ring is one planar ribbon along a radius can
be changed in the ring to a planar one `L` which agrees with it in bands around both circles. -/
theorem exists_ringSplice {D : Double X} (hoff : W.radius < W.centre 0) {a' a a₁ b₁ b b' β : ℝ}
    (ha0 : 0 < a') (ha : a ∈ Ioo a' a₁) (h₁ : a₁ ≤ b₁) (hb : b ∈ Ioo b₁ b')
    (hb' : b' ≤ W.radius) (hpos : ∀ x ∈ W.openRing a' b', 0 < D.height x)
    {N L : Network X} (hN : N.IsInRegion D) (hNp : N.IsPlanarIn (W.openRing a' b'))
    (hNc : ∀ c, Disjoint (N.plaque c '' unitSquare) (W.openRing a' b'))
    (hNe : ∀ r e, (N.strand r (level e)).1 ∉ W.openRing a' b')
    (hline : ∀ ρ ∈ Ioo a' b', ∀ φ,
      W.coord.symm (Net.polar W.centre ρ φ) ∈ N.trace ↔ Net.dir φ = Net.dir β)
    (hLp : L.IsPlanarIn (W.openRing a' b'))
    (hLin : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (L.strand r s).2 ^ 2 < D.height (L.strand r s).1)
    (hLc : ∀ c, Disjoint (L.plaque c '' unitSquare) (W.openRing a' a₁ ∪ W.openRing b₁ b'))
    (hLe : ∀ r e, (L.strand r (level e)).1 ∉ W.openRing a' a₁ ∪ W.openRing b₁ b')
    (hLf : ∀ i, L.graph.IsFree i → (L.strand i.1 (level i.2)).1 ∉ W.openRing a' b')
    (hagree : AgreeOn D.height N L (W.openRing a' a₁ ∪ W.openRing b₁ b')) :
    ∃ K : Network X, K.IsInRegion D ∧
      AgreeOn D.height K N (W.coord.symm '' (closedBall W.centre b \ ball W.centre a))ᶜ ∧
      AgreeOn D.height K L (W.openRing a' b') ∧
      ∀ S, W.openRing a' b' ⊆ S → N.IsPlanarIn S → K.IsPlanarIn S := by
  have hab : a < b := ha.2.trans_le (h₁.trans hb.1.le)
  have hb0 : 0 < b := ha0.trans (ha.1.trans hab)
  have haW : a ≤ W.radius := hab.le.trans (hb.2.le.trans hb')
  have hsubA : W.openRing a' a₁ ⊆ W.openRing a' b' := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.trans_le (h₁.trans (hb.1.le.trans hb.2.le))⟩
  have hsubB : W.openRing b₁ b' ⊆ W.openRing a' b' := fun x hx =>
    ⟨hx.1, (ha.1.trans (ha.2.trans_le h₁)).trans hx.2.1, hx.2.2⟩
  set Ob := (W.shrink b hb0 (hb.2.le.trans hb')).openPart with hOb
  set Oa := (W.shrink a (ha0.trans ha.1) haW).openPart with hOa
  have mb : ∀ {x}, x ∈ Ob ↔ x ∈ W.chart.source ∧ dist (W.coord x) W.centre < b := Iff.rfl
  have ma : ∀ {x}, x ∈ Oa ↔ x ∈ W.chart.source ∧ dist (W.coord x) W.centre < a := Iff.rfl
  have mring : ∀ {x u₁ u₂}, x ∈ W.openRing u₁ u₂ ↔
      x ∈ W.chart.source ∧ u₁ < dist (W.coord x) W.centre ∧ dist (W.coord x) W.centre < u₂ :=
    Iff.rfl
  have hAB : W.openRing a' a₁ ⊆ Ob := fun x hx =>
    mb.2 ⟨hx.1, hx.2.2.trans (h₁.trans_lt hb.1)⟩
  -- the radius in the other network
  have hLline : ∀ U ⊆ W.openRing a' a₁ ∪ W.openRing b₁ b', ∀ x ∈ U,
      x ∈ L.trace ↔ x ∈ N.trace := fun U hU x hx =>
    (hagree.mem_trace_iff hNp hLp ((union_subset hsubA hsubB) (hU hx)) (hU hx)
      (hpos _ ((union_subset hsubA hsubB) (hU hx)))).symm
  -- the first circle
  have hNb := isSpliceable_of_line hoff hb0 hb hb'
    (fun r s hs hx => ⟨hNp.slice r s hs (hsubB hx), hNp.framing r s hs (hsubB hx)⟩)
    (fun c => (hNc c).mono_right hsubB) (fun r e h => hNe r e (hsubB h))
    fun ρ hρ => hline ρ ⟨(ha.1.trans (ha.2.trans_le h₁)).trans hρ.1, hρ.2⟩
  have hLb := isSpliceable_of_line (M := L) hoff hb0 hb hb'
    (fun r s hs hx => ⟨hLp.slice r s hs (hsubB hx), hLp.framing r s hs (hsubB hx)⟩)
    (fun c => (hLc c).mono_right subset_union_right) (fun r e h => hLe r e (Or.inr h))
    (β := β) fun ρ hρ φ => by
      rw [← hline ρ ⟨(ha.1.trans (ha.2.trans_le h₁)).trans hρ.1, hρ.2⟩ φ]
      exact hLline _ subset_union_right _
        ((Net.Disc.polar_mem_openRing hoff ⟨by linarith [hρ.1, hb.1, ha.1, ha.2],
          hρ.2.le.trans hb'⟩ φ).1.2 hρ)
  have hfrb : frontier Ob ⊆ W.openRing b₁ b' :=
    (Net.Disc.frontier_openPart_subset _).trans (rim_shrink_subset_openRing hb hb0 _)
  obtain ⟨H₁, hH₁⟩ := exists_isSplice hLb hNb (Net.Disc.isOpen_openPart _)
    (W.isOpen_openRing _ _) hfrb (fun x hx => hpos x (hsubB hx))
    (hagree.symm.mono subset_union_right)
  -- its planar parts
  have hpl₁ : ∀ S, W.openRing a' b' ⊆ S → N.IsPlanarIn S →
      H₁.IsPlanarIn (W.openRing a' b' ∪ S \ Ob) := fun S hS hp =>
    hH₁.isPlanarIn (by rw [union_inter_distrib_right, sdiff_inter_self, union_empty])
      (by
        ext x
        simp only [Set.mem_sdiff, mem_union]
        exact ⟨fun h => ⟨h.1.elim (fun h' => hS h') And.left, h.2⟩,
          fun h => ⟨Or.inr h, h.2⟩⟩) hLp hp
  have hH₁ring : H₁.IsPlanarIn (W.openRing a' b') := by
    simpa [union_eq_left.2 (sdiff_subset : W.openRing a' b' \ Ob ⊆ _)] using hpl₁ _ subset_rfl hNp
  have hag₁ : AgreeOn D.height H₁ L Ob := hH₁.agreeOn_in hLb.coupon
  -- the second circle
  have hNa := isSpliceable_of_line hoff (ha0.trans ha.1) ha
    ((h₁.trans (hb.1.le.trans hb.2.le)).trans hb') (fun r s hs hx => ⟨hNp.slice r s hs (hsubA hx), hNp.framing r s hs (hsubA hx)⟩)
    (fun c => (hNc c).mono_right hsubA) (fun r e h => hNe r e (hsubA h))
    fun ρ hρ => hline ρ ⟨hρ.1, hρ.2.trans_le (h₁.trans (hb.1.le.trans hb.2.le))⟩
  have hHa := isSpliceable_of_line (M := H₁) hoff (ha0.trans ha.1) ha
    ((h₁.trans (hb.1.le.trans hb.2.le)).trans hb') (fun r s hs hx => ⟨hH₁ring.slice r s hs (hsubA hx), hH₁ring.framing r s hs (hsubA hx)⟩)
    (fun c => disjoint_left.2 fun x hx hxA => by
      obtain ⟨q, hq, rfl⟩ := hx
      obtain ⟨c₀, h⟩ := hH₁.exists_copy_in hq (hAB hxA)
      rw [h.plaque] at hxA
      exact disjoint_left.1 (hLc c₀) (mem_image_of_mem _ hq) (Or.inl hxA))
    (fun r e h => by
      rcases hH₁.exists_source_level r e with ⟨-, ρ, -, hs⟩ | ⟨hout, -⟩
      · rw [hs.1] at h
        exact hLe ρ e (Or.inl h)
      · exact hout (hAB h))
    (β := β) fun ρ hρ φ => by
      have hm : W.coord.symm (Net.polar W.centre ρ φ) ∈ W.openRing a' a₁ :=
        (Net.Disc.polar_mem_openRing hoff ⟨ha0.le.trans hρ.1.le,
          hρ.2.le.trans ((h₁.trans (hb.1.le.trans hb.2.le)).trans hb')⟩ φ).1.2 hρ
      rw [← hline ρ ⟨hρ.1, hρ.2.trans_le (h₁.trans (hb.1.le.trans hb.2.le))⟩ φ,
        hag₁.mem_trace_iff hH₁ring hLp (hsubA hm) (hAB hm) (hpos _ (hsubA hm))]
      exact hLline _ subset_union_left _ hm
  have hfra : frontier Oa ⊆ W.openRing a' a₁ :=
    (Net.Disc.frontier_openPart_subset _).trans (rim_shrink_subset_openRing ha (ha0.trans ha.1) _)
  have hagA : AgreeOn D.height H₁ N (W.openRing a' a₁) :=
    (hag₁.mono hAB).trans (hagree.symm.mono subset_union_left)
  obtain ⟨K, hK⟩ := exists_isSplice hNa hHa (Net.Disc.isOpen_openPart _)
    (W.isOpen_openRing _ _) hfra (fun x hx => hpos x (hsubA hx)) hagA.symm
  refine ⟨K, ?_, ?_, ?_, fun S hS hp => hK.isPlanarIn (S₂ := W.openRing a' b' ∪ S \ Ob) rfl ?_ hp
    (hpl₁ S hS hp)⟩
  · refine hK.isInRegion hNa hHa (Net.Disc.isOpen_openPart _) hN.inner
      (fun r s hs => hH₁.strand_sq_lt hNb (Net.Disc.isOpen_openPart _) hLin hN.inner r hs)
      (fun i hi _ => hN.free_end i hi) fun i hi hia => ?_
    rcases hH₁.isFree_source hLb hNb hi with ⟨hm, ρ, hf, e⟩ | ⟨-, ρ, hf, e⟩
    · refine absurd (mring.2 ⟨(mb.1 hm).1, ?_, (mb.1 hm).2.trans hb.2⟩) (e ▸ hLf (ρ, i.2) hf)
      exact ha.1.trans_le (not_lt.1 fun h' => hia (ma.2 ⟨(mb.1 hm).1, h'⟩))
    · rw [e]
      exact hN.free_end (ρ, i.2) hf
  · refine ((hK.agreeOn_in hNa.coupon).sup ((hK.agreeOn_out hHa.coupon).mono ?_ |>.trans
      (hH₁.agreeOn_out hNb.coupon))).mono fun x hx => ?_
    · exact compl_subset_compl.2 fun x hx => mb.2 ⟨(ma.1 hx).1, (ma.1 hx).2.trans hab⟩
    · by_cases hxb : x ∈ Ob
      · refine Or.inl (ma.2 ⟨(mb.1 hxb).1, not_le.1 fun hle => hx ⟨W.coord x, ⟨?_, ?_⟩, ?_⟩⟩)
        · exact mem_closedBall.2 (mb.1 hxb).2.le
        · exact fun h => absurd (mem_ball.1 h) (not_lt.2 hle)
        · exact W.coord.left_inv (by rw [W.coord_source]; exact (mb.1 hxb).1)
      · exact Or.inr hxb
  · -- the ring
    have h1 : AgreeOn D.height K L (W.openRing a' a₁) :=
      ((hK.agreeOn_in hNa.coupon).sup ((hK.agreeOn_out hHa.coupon).mono (sdiff_subset_compl
        (W.openRing a' a₁) Oa) |>.trans (hagA.mono sdiff_subset))).mono (fun x hx => by
          by_cases h : x ∈ Oa
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩) |>.trans (hagree.mono subset_union_left)
    have h2 : AgreeOn D.height K L (Ob \ Oa) :=
      ((hK.agreeOn_out hHa.coupon).mono (sdiff_subset_compl Ob Oa)).trans (hag₁.mono sdiff_subset)
    have h3 : AgreeOn D.height K L (W.openRing b₁ b' \ Ob) :=
      ((hK.agreeOn_out hHa.coupon).mono fun x hx h => hx.2 (mb.2 ⟨(ma.1 h).1,
        (ma.1 h).2.trans hab⟩)).trans ((hH₁.agreeOn_out hNb.coupon).mono (sdiff_subset_compl _ _))
        |>.trans (hagree.mono (sdiff_subset.trans subset_union_right))
    refine ((h1.sup h2).sup h3).mono fun x hx => ?_
    by_cases hxb : x ∈ Ob
    · by_cases hxa : x ∈ Oa
      · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, (ma.1 hxa).2.trans ha.2⟩)
      · exact Or.inl (Or.inr ⟨hxb, hxa⟩)
    · exact Or.inr ⟨⟨hx.1, hb.1.trans_le (not_lt.1 fun h => hxb (mb.2 ⟨hx.1, h⟩)), hx.2.2⟩, hxb⟩
  · ext x
    simp only [Set.mem_sdiff, mem_union]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.elim (fun h' => hS h') And.left, h.2⟩⟩
    by_cases hxb : x ∈ Ob
    · exact Or.inl (mring.2 ⟨(mb.1 hxb).1, ha.1.trans_le (not_lt.1 fun h' =>
        h.2 (ma.2 ⟨(mb.1 hxb).1, h'⟩)), (mb.1 hxb).2.trans hb.2⟩)
    · exact Or.inr ⟨h.1, hxb⟩

variable {K L : Network X} {x : X.carrier} {U : Set X.carrier}

/-- **An arc in an agreeing network.** -/
theorem IsArcAt.of_agreeOn {D : Double X} (h : L.IsArcAt W x) (hU : IsOpen U) (hxU : x ∈ U)
    (hpos : ∀ y ∈ U, 0 < D.height y) (e : AgreeOn D.height K L U) (hK : K.IsPlanarIn U)
    (hL : L.IsPlanarIn U) (hreg : K.IsInRegion D) : K.IsArcAt W x := by
  refine ⟨h.mem, h.ne_centre, ⟨U, hU, hxU, hK⟩, fun i hi => ?_, fun c hc => ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have hxi : (K.strand i.1 (level i.2)).1 ∈ U := hi ▸ hxU
    have h0 := hK.slice i.1 (level i.2) (level_mem_Icc i.2) hxi
    have := hreg.free_end i ⟨K.annular_eq i.1, fun c top hm => hnot c top hm⟩
    rw [h0] at this
    have hp := hpos _ hxi
    linarith
  · obtain ⟨q, hq, rfl⟩ := hc
    obtain ⟨c', hsub⟩ := e.exists_plaque hq hxU
    exact h.coupon c' (hsub (mem_image_of_mem _ hq))
  · filter_upwards [h.germ, hU.mem_nhds hxU] with y hy hyU
    rw [← hy]
    exact e.mem_trace_iff hK hL hyU hyU (hpos y hyU)

/-- **The sign of an arc in an agreeing network.** -/
theorem Heads.of_agreeOn {D : Double X} {σ : ℝ} (h : L.Heads W x σ) (hK : K.IsArcAt W x)
    (hxU : x ∈ U) (hpos : 0 < D.height x) (e : AgreeOn D.height K L U) (hKp : K.IsPlanarIn U)
    (hLp : L.IsPlanarIn U) : K.Heads W x σ := by
  obtain ⟨r, s, hs, rfl, hσ⟩ := h
  have hsI := Ioo_subset_Icc_self hs
  have h0 := hLp.slice r s hsI hxU
  obtain ⟨r', s', hs', hp, -, a, β, γ, ha, -, hv, -⟩ := e.symm.exists_source hsI
    (by rw [h0, zero_pow two_ne_zero]; exact hpos) hxU
  have hx' : (K.strand r' s').1 = (L.strand r s).1 := congrArg Prod.fst hp.symm
  have hne : ∀ i : Fin K.graph.ribbons × Bool, (K.strand i.1 (level i.2)).1 ≠ (L.strand r s).1 :=
    fun i hi => by
      obtain ⟨c, top, hm⟩ := hK.ends i hi
      exact hK.coupon c (hi ▸ K.point_mem_plaque_of_mem_legs hm)
  have hs'I : s' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hs'.1 fun h => hne (r', false) ?_,
      lt_of_le_of_ne hs'.2 fun h => hne (r', true) ?_⟩
    · rw [← hx', ← h]; rfl
    · rw [← hx', h]; rfl
  refine Heads.of_sameAt hs'I hx' (W.openPart_subset_carrier hK.mem).1 hs ⟨hp.symm, ?_, a⁻¹,
    inv_pos.2 ha, ?_⟩ hσ
  · rw [hKp.framing r' s' hs' (hx' ▸ hxU), hLp.framing r s hsI hxU]
  · rw [hv, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

end DefectTQFT.FRS.Network

end
