/-
Agreement of networks after squeezing a zone.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkDrawn

/-!
# Agreement after squeezing a zone

Two squeezes of one zone agree on it and rest on the other fixed parts; so networks which agree on
the fixed part go to networks which agree on the new fixed part.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.plaque_subset_zone`: a coupon which enters a zone lies in it.
* `DefectTQFT.FRS.Model.IsShrinking.agreeOn`: the agreement.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The square without a point is connected. -/
theorem isPreconnected_unitSquare_sdiff_singleton (p : ℝ × ℝ) :
    _root_.IsPreconnected (RibbonGraphB.unitSquare \ {p}) := by
  obtain ⟨x₀, hx₀, hxp⟩ : ∃ x₀ ∈ Icc (0 : ℝ) 1, x₀ ≠ p.1 := by
    by_cases h : p.1 = 0
    exacts [⟨1, by simp, by simp [h]⟩, ⟨0, by simp, Ne.symm h⟩]
  obtain ⟨y₀, hy₀, hyp⟩ : ∃ y₀ ∈ Icc (0 : ℝ) 1, y₀ ≠ p.2 := by
    by_cases h : p.2 = 0
    exacts [⟨1, by simp, by simp [h]⟩, ⟨0, by simp, Ne.symm h⟩]
  have hH : ∀ y, _root_.IsPreconnected (Icc (0 : ℝ) 1 ×ˢ ({y} : Set ℝ)) := fun y =>
    isPreconnected_Icc.prod isPreconnected_singleton
  have hV : ∀ x, _root_.IsPreconnected (({x} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := fun x =>
    isPreconnected_singleton.prod isPreconnected_Icc
  set C := ({x₀} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ ({y₀} : Set ℝ) with hC
  have hCp : _root_.IsPreconnected C :=
    (hV x₀).union (x₀, y₀) ⟨rfl, hy₀⟩ ⟨hx₀, rfl⟩ (hH y₀)
  have hCsub : C ⊆ RibbonGraphB.unitSquare \ {p} := by
    rintro q (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [mem_singleton_iff] at *
    · exact ⟨⟨h1 ▸ hx₀, h2⟩, fun e => hxp (h1 ▸ congrArg Prod.fst e)⟩
    · exact ⟨⟨h1, h2 ▸ hy₀⟩, fun e => hyp (h2 ▸ congrArg Prod.snd e)⟩
  refine isPreconnected_of_forall (x₀, y₀) fun q hq => ?_
  by_cases h2 : q.2 = p.2
  · have h1 : q.1 ≠ p.1 := fun h1 => hq.2 (Prod.ext h1 h2)
    refine ⟨{q.1} ×ˢ Icc (0 : ℝ) 1 ∪ C, union_subset (fun z hz => ⟨⟨?_, hz.2⟩, fun e => ?_⟩) hCsub,
      Or.inr (Or.inl ⟨rfl, hy₀⟩), Or.inl ⟨rfl, hq.1.2⟩, (hV q.1).union (q.1, y₀) ⟨rfl, hy₀⟩
        (Or.inr ⟨hq.1.1, rfl⟩) hCp⟩
    · rw [show z.1 = q.1 from hz.1]; exact hq.1.1
    · exact h1 (hz.1.symm.trans (congrArg Prod.fst (mem_singleton_iff.1 e)))
  · refine ⟨Icc (0 : ℝ) 1 ×ˢ {q.2} ∪ C, union_subset (fun z hz => ⟨⟨hz.1, ?_⟩, fun e => ?_⟩) hCsub,
      Or.inr (Or.inl ⟨rfl, hy₀⟩), Or.inl ⟨hq.1.1, rfl⟩, (hH q.2).union (x₀, q.2) ⟨hx₀, rfl⟩
        (Or.inl ⟨rfl, hq.1.2⟩) hCp⟩
    · rw [show z.2 = q.2 from hz.2]; exact hq.1.2
    · exact h2 (hz.2.symm.trans (congrArg Prod.snd (mem_singleton_iff.1 e)))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}

/-- A coupon which enters a zone lies in its disc, as it can pass at one point only. -/
theorem IsDrawnAlong.plaque_subset_zone (hK : IsDrawnAlong P G V E disc K)
    {c : Fin K.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) {b : X.Bulk}
    (hin : K.plaque c q ∈ (P.zone b).openPart) :
    K.plaque c '' RibbonGraphB.unitSquare ⊆ (P.zone b).carrier := by
  set Z := P.zone b
  rintro _ ⟨q', hq', rfl⟩
  by_contra hout
  have hrim : ∀ z ∈ RibbonGraphB.unitSquare, K.plaque c z ∈ Z.rim →
      K.plaque c z ∈ K.trace ∩ Z.rim := fun z hz hr =>
    ⟨Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hz⟩), hr⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, ∀ z ∈ RibbonGraphB.unitSquare, K.plaque c z ∈ Z.rim → z = p := by
    by_cases h : ∃ z ∈ RibbonGraphB.unitSquare, K.plaque c z ∈ Z.rim
    · obtain ⟨p, hp, hpr⟩ := h
      exact ⟨p, fun z hz hr => (K.plaque_injective c c z hz p hp
        ((hK.zone_exit b).1 (hrim z hz hr) (hrim p hp hpr))).2⟩
    · exact ⟨(2, 2), fun z hz hr => absurd ⟨z, hz, hr⟩ h⟩
  by_cases hpq : q = p ∨ q' = p
  · have hnot : ∀ z ∈ RibbonGraphB.unitSquare, K.plaque c z ∉ Z.rim := fun z hz hr => by
      obtain rfl := hp z hz hr
      rcases hpq with rfl | rfl
      exacts [(mem_ball.1 hin.2).ne (mem_sphere.1 hr.2), hout (Z.rim_subset_carrier hr)]
    have hpre : _root_.IsPreconnected (K.plaque c '' RibbonGraphB.unitSquare) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (K.plaque_contMDiffOn c).continuousOn
    refine hout (Z.openPart_subset_carrier (hpre.subset_left_of_subset_union Z.isOpen_openPart
      Z.isClosed_carrier.isOpen_compl (disjoint_compl_right.mono_left Z.openPart_subset_carrier) ?_
      ⟨_, mem_image_of_mem _ hq, hin⟩ (mem_image_of_mem _ hq')))
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : K.plaque c z ∈ Z.carrier
    · exact Or.inl ((Z.openPart_union_rim.symm ▸ h).resolve_right (hnot z hz))
    · exact Or.inr h
  · obtain ⟨hqp, hqp'⟩ := not_or.1 hpq
    have hpre : _root_.IsPreconnected (K.plaque c '' (RibbonGraphB.unitSquare \ {p})) :=
      (isPreconnected_unitSquare_sdiff_singleton p).image _
        ((K.plaque_contMDiffOn c).continuousOn.mono sdiff_subset)
    refine hout (Z.openPart_subset_carrier (hpre.subset_left_of_subset_union Z.isOpen_openPart
      Z.isClosed_carrier.isOpen_compl (disjoint_compl_right.mono_left Z.openPart_subset_carrier) ?_
      ⟨_, mem_image_of_mem _ (show q ∈ RibbonGraphB.unitSquare \ {p} from ⟨hq, hqp⟩), hin⟩
      (mem_image_of_mem _ (show q' ∈ RibbonGraphB.unitSquare \ {p} from ⟨hq', hqp'⟩))))
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : K.plaque c z ∈ Z.carrier
    · exact Or.inl ((Z.openPart_union_rim.symm ▸ h).resolve_right fun hr =>
        hz.2 (hp z hz.1 hr))
    · exact Or.inr h

namespace Model.IsShrinking

variable {K₀ : Network X} {b₀ : X.Bulk} {c a b : ℝ}
  {ψ ψ₀ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier}
  (h : P.IsShrinking K b₀ c a b ψ) (h₀ : P.IsShrinking K₀ b₀ c a b ψ₀)

include h h₀ in
/-- Two squeezes agree on the fixed part. -/
theorem eqOn_fixedPart (σ : ℝ) : EqOn (ψ.toFun σ) (ψ₀.toFun σ) P.fixedPart := by
  intro x hx
  have hcase : x ∈ (P.zone b₀).carrier ∨ (x ∉ ψ.support ∧ x ∉ ψ₀.support) := by
    rcases hx with hx | hx
    · have hlt : P.depth x < 1 := lt_trans hx (by norm_num)
      exact Or.inr ⟨fun hs => (h.deep x hs).not_gt hlt, fun hs => (h₀.deep x hs).not_gt hlt⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hx
      have hd' := (P.zone d).openPart_subset_carrier hd
      rcases eq_or_ne d b₀ with rfl | hne
      exacts [Or.inl hd',
        Or.inr ⟨disjoint_right.1 (h.apart d hne) hd', disjoint_right.1 (h₀.apart d hne) hd'⟩]
  rcases hcase with hZ | ⟨h1, h2⟩
  · obtain ⟨e1, e2⟩ := h.squeeze.apply_of_mem σ hZ
    obtain ⟨f1, f2⟩ := h₀.squeeze.apply_of_mem σ hZ
    exact (P.zone b₀).coord.injOn (by rw [Net.Disc.coord_source]; exact e1)
      (by rw [Net.Disc.coord_source]; exact f1) (e2.trans f2.symm)
  · rw [ψ.fixed σ x h1, ψ₀.fixed σ x h2]

include h in
/-- The open region is kept. -/
theorem slabLift_lt_iff (p : X.carrier × ℝ) :
    (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 p).2 ^ 2 <
        D.height (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 p).1 ↔
      p.2 ^ 2 < D.height p.1 := by
  by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
  · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
    rw [slabLift_apply]
    exact iff_of_true (hlt.trans (h.height _ (ψ.mapsTo_support _ hp.1)))
      (hlt.trans (h.height _ hp.1))
  · rw [slabLift_eq_self]
    rcases not_and_or.1 hp with h' | h'
    exacts [Or.inl h', Or.inr (heightCutoff_of_le_abs h.pos.le h.lt (not_lt.1 h'))]

include h in
/-- The ribbons of the moved network over the new fixed part. -/
theorem strandFigure_fixedPart (ref : Network X) :
    {z ∈ h.network.strandFigure D.height | z.1.1 ∈ (h.model ref).fixedPart} =
      movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) ''
        {z ∈ K.strandFigure D.height | z.1.1 ∈ P.fixedPart} := by
  have hfig : h.network.strandFigure D.height =
      movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) ''
        K.strandFigure D.height :=
    (K.slabMotion ψ h.pos h.lt).strandFigure_moved h.slabLift_lt_iff
  have key : ∀ z ∈ K.strandFigure D.height,
      (movePoint (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) z).1.1 ∈
        (h.model ref).fixedPart ↔ z.1.1 ∈ P.fixedPart := by
    rintro z ⟨r, s, hs, -, _, -, _, -, _, rfl⟩
    show (slabLift ψ _ (contDiff_heightCutoff a b) 1 (K.strand r s)).1 ∈ _ ↔ _
    rw [slabLift_apply, _root_.one_mul]
    exact h.mem_fixedPart_iff ref (h.strand_mem_zone_iff r hs)
  rw [hfig]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, ⟨hy, (key y hy).1 hz⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (key y hy).2 hz⟩

include h in
/-- The coupons of the moved network which meet the new fixed part. -/
theorem couponFigure_fixedPart (ref : Network X) :
    {w ∈ h.network.couponFigure | ∃ q, (w.1 q).1 ∈ (h.model ref).fixedPart} =
      (fun w => (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 ∘ w.1, w.2)) ''
        {w ∈ K.couponFigure | ∃ q, (w.1 q).1 ∈ P.fixedPart} := by
  have hfig : h.network.couponFigure =
      (fun w => (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 ∘ w.1, w.2)) ''
        K.couponFigure :=
    (K.slabMotion ψ h.pos h.lt).couponFigure_moved
  have key : ∀ w ∈ K.couponFigure, ∀ q,
      ((slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) (w.1 q)).1 ∈
        (h.model ref).fixedPart ↔ (w.1 q).1 ∈ P.fixedPart := by
    rintro w ⟨d, -, ρ, hρ, -⟩ q
    rw [hρ q, slabLift_apply, _root_.one_mul]
    show ψ.toFun (heightCutoff a b 0) _ ∈ _ ↔ _
    rw [heightCutoff_of_abs_le h.pos.le h.lt (by simpa using h.pos.le)]
    exact h.mem_fixedPart_iff ref (h.apply_one_mem_zone_iff _)
  rw [hfig]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy, rfl⟩, q, hq⟩
    exact ⟨y, ⟨hy, q, (key y hy q).1 hq⟩, rfl⟩
  · rintro ⟨y, ⟨hy, q, hq⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, q, (key y hy q).2 hq⟩

include h h₀ in
/-- **The agreement goes over.** -/
theorem agreeOn (hK : IsDrawnAlong P G V E disc K) (ref : Network X)
    (hagree : Network.AgreeOn D.height K K₀ P.fixedPart) :
    Network.AgreeOn D.height h.network h₀.network (h.model ref).fixedPart := by
  refine ⟨?_, ?_⟩
  · rw [h.strandFigure_fixedPart ref,
      show {z ∈ h₀.network.strandFigure D.height | z.1.1 ∈ (h.model ref).fixedPart} = _ from
        h₀.strandFigure_fixedPart ref, ← hagree.1]
    refine image_congr fun z hz => ?_
    have hopen : IsOpen (P.fixedPart) :=
      (isOpen_lt P.continuous_depth continuous_const).union
        (isOpen_iUnion fun d => (P.zone d).isOpen_openPart)
    have hev : ⇑(slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1) =ᶠ[𝓝 z.1]
        slabLift ψ₀ (heightCutoff a b) (contDiff_heightCutoff a b) 1 := by
      filter_upwards [(hopen.preimage continuous_fst).mem_nhds hz.2] with p hp
      rw [slabLift_apply, slabLift_apply, h.eqOn_fixedPart h₀ _ hp]
    exact Network.figurePoint_ext hev.self_of_nhds
      (congrArg (fun L => L z.2.1)
        (hev.mfderiv_eq (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))))
      (congrArg (fun L => L z.2.2.1)
        (hev.mfderiv_eq (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))))
  · rw [h.couponFigure_fixedPart ref,
      show {w ∈ h₀.network.couponFigure | ∃ q, (w.1 q).1 ∈ (h.model ref).fixedPart} = _ from
        h₀.couponFigure_fixedPart ref, ← hagree.2]
    refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
    obtain ⟨⟨d, -, ρ, hρ, -⟩, q₀, hq₀⟩ := hw
    show slabLift ψ _ (contDiff_heightCutoff a b) 1 (w.1 q) =
      slabLift ψ₀ _ (contDiff_heightCutoff a b) 1 (w.1 q)
    rw [hρ q, slabLift_apply, slabLift_apply]
    refine Prod.ext ?_ rfl
    set y := K.plaque d (ρ q : ℝ × ℝ)
    by_cases hy : y ∈ P.fixedPart
    · exact h.eqOn_fixedPart h₀ _ hy
    by_cases hyZ : y ∈ (P.zone b₀).carrier
    · obtain ⟨e1, e2⟩ := h.squeeze.apply_of_mem (1 * heightCutoff a b (y, (0 : ℝ)).2) hyZ
      obtain ⟨f1, f2⟩ := h₀.squeeze.apply_of_mem (1 * heightCutoff a b (y, (0 : ℝ)).2) hyZ
      exact (P.zone b₀).coord.injOn (by rw [Net.Disc.coord_source]; exact e1)
        (by rw [Net.Disc.coord_source]; exact f1) (e2.trans f2.symm)
    rw [hρ q₀] at hq₀
    have hq' : ((ρ q₀ : RibbonGraphB.unitSquare) : ℝ × ℝ) ∈ RibbonGraphB.unitSquare := (ρ q₀).2
    suffices y ∉ ψ.support ∧ y ∉ ψ₀.support by rw [ψ.fixed _ _ this.1, ψ₀.fixed _ _ this.2]
    suffices ∀ φ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier, (∀ x ∈ φ.support, 1 < P.depth x) →
        (∀ d, d ≠ b₀ → Disjoint φ.support (P.zone d).carrier) → y ∉ φ.support from
      ⟨this ψ h.deep h.apart, this ψ₀ h₀.deep h₀.apart⟩
    intro φ hdeep hapart hs
    obtain ⟨d', hd'⟩ : ∃ d', K.plaque d (ρ q₀ : ℝ × ℝ) ∈ (P.zone d').openPart := by
      refine mem_iUnion.1 (hq₀.resolve_left fun hlt => ?_)
      have hin : y ∈ P.reach (⋃ d, (P.zone d).openPart)ᶜ := P.mem_reach_compl_zones_iff.2
        ⟨((by norm_num : (1 : ℝ) / 2 < 1).trans (hdeep y hs)).le, fun hU => hy (Or.inr hU)⟩
      rcases hK.planar.coupon d _ (ρ q).2 hin with ⟨-, h2⟩ | ⟨-, x₀, -, -, -, h2⟩
      · exact lt_asymm (h2 _ hq') (lt_trans hlt (by norm_num))
      · exact lt_asymm (h2 _ hq') hlt
    have hmem := hK.plaque_subset_zone hq' hd' (mem_image_of_mem _ (ρ q).2)
    rcases eq_or_ne d' b₀ with rfl | hne
    exacts [hyZ hmem, disjoint_left.1 (hapart d' hne) hs hmem]

end Model.IsShrinking

end DefectTQFT.FRS

end
