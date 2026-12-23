/-
Two gluing cobordisms of the same caps are diffeomorphic.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscNormal
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.EndProduct
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.Stretch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingMarks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.EndNormal
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.Quotient

/-!
# Uniqueness of the gluing cobordism

Parametrisations with coupons of one width that are products with the collars near the marked
points and straight near the glued discs give a homeomorphism which is a local diffeomorphism at
the graph and carries the figure to the figure.  So the cobordisms are diffeomorphic.

## Main results

* `DefectTQFT.FRS.IsGluingParam.IsNormal`: normalised parametrisations.
* `DefectTQFT.FRS.IsGluingParam.exists_normal`: they exist.
* `DefectTQFT.FRS.IsGluingParam.isDiffeomorphic_of_normal`: they give diffeomorphisms.
* `DefectTQFT.FRS.IsFoldedCobordism.isDiffeomorphic`: uniqueness.
-/

open CategoryTheory DGGPR Set Filter Topology
  Manifold
open Metric (ball)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N N' : DecoratedCobordism S T}
  {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {q' : Icc (0 : ℝ) 1 × S.surface.carrier → N'.toBordismB.carrier} {δ : ℝ}

/-- A marked point in a cap is its centre. -/
theorem ArcPairs.mem_centres_of_mem_closedCaps {p : MarkedPoint C S.surface} (hp : p ∈ S.marks)
    (h : p.pt ∈ P.closedCaps) : p.pt ∈ P.centres := by
  obtain ⟨i, b, x, hx, e⟩ := P.exists_of_mem_closedCaps h
  obtain rfl := P.mark_unique i b x hx p hp e.symm
  exact ⟨(i, b), e⟩

namespace IsGluingParam

/-- A parametrisation that is a product with the collars near the marked points. -/
def IsProductNearMarks (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier)
    (N : DecoratedCobordism S T)
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier) : Prop :=
  (∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
    q (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y)) ∧
  ∀ p ∈ T.marks, ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∃ y, y ∉ P.closedCaps ∧ glue y = z ∧
    ∀ t : Icc (0 : ℝ) 1, 1 - r < t →
      q (t, y) = N.toBordismB.outCollar (halfLineMk (1 - (t : ℝ)), z)

/-- A parametrisation whose sides are, near each glued disc, the two halves of a chart. -/
def IsStraightNearDiscs (P : ArcPairs S) (δ : ℝ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) :
    Prop :=
  ∀ i, ∃ (β : ℝ × EuclideanSpace ℝ (Fin 2) → X) (ε : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2))),
    0 < ε ∧ IsOpen W ∧ discSegment δ ⊆ W ∧ W ⊆ ball 0 1 ∧ InjOn β (Ioo (-ε) ε ×ˢ W) ∧
    (∀ z ∈ Ioo (-ε) ε ×ˢ W,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞ β z) ∧
    ∀ b, ∀ s ∈ Ico 0 ε, ∀ w ∈ W, P.capSide q i b (s, w) = β (side b * s, w)

/-- Normalised parametrisations. -/
def IsNormal (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier)
    (N : DecoratedCobordism S T)
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier) (δ : ℝ) : Prop :=
  IsGluingParam P glue N q δ ∧ IsProductNearMarks P glue N q ∧ IsStraightNearDiscs P δ q

/-- Every component of a gluing cobordism meets the incoming end. -/
theorem exists_inEnd_mem_connectedComponent (h : IsGluingParam P glue N q δ)
    (x : N.toBordismB.carrier) : ∃ y, N.toBordismB.inEnd y ∈ connectedComponent x := by
  obtain ⟨⟨t, s⟩, rfl⟩ := h.surjective x
  have hc := isPreconnected_univ.image (fun u : Icc (0 : ℝ) 1 => q (u, s))
    (h.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact ⟨s, hc.subset_connectedComponent (mem_image_of_mem _ (mem_univ t))
    ⟨_, mem_univ _, h.inEnd s⟩⟩

/-- **Normalised parametrisations give diffeomorphic cobordisms.** -/
theorem isDiffeomorphic_of_normal (hq : IsNormal P glue N q δ) (hq' : IsNormal P glue N' q' δ)
    (hw : N.weight = N'.weight) : N.IsDiffeomorphic N' := by
  obtain ⟨h, ⟨hi, ho⟩, hd⟩ := hq
  obtain ⟨h', ⟨hi', ho'⟩, hd'⟩ := hq'
  obtain ⟨e, he, hein, heout⟩ := h.exists_homeomorph h'
  refine isDiffeomorphic_of_product_near_marks e hein heout ?_ ?_ ?_
    h.exists_inEnd_mem_connectedComponent ?_ hw
  · intro x hx hb
    obtain ⟨a, rfl⟩ := h.surjective x
    rcases a.1.2.1.eq_or_lt with h0 | h0
    · refine absurd ?_ hb
      rw [show a = (⟨0, left_mem_Icc.2 zero_le_one⟩, a.2) from Prod.ext (Subtype.ext h0.symm) rfl,
        h.inEnd]
      exact BordismB.inEnd_mem_boundary _ _
    rcases a.1.2.2.eq_or_lt with h1 | h1
    swap
    · exact h.isLocalDiffeomorphAt_homeomorph h' he ⟨h0, h1⟩
    have ha : a = (⟨1, right_mem_Icc.2 zero_le_one⟩, a.2) := Prod.ext (Subtype.ext h1) rfl
    by_cases hO : a.2 ∈ P.openCaps
    swap
    · refine absurd ?_ hb
      rw [ha, h.outEnd _ hO]
      exact BordismB.outEnd_mem_boundary _ _
    obtain ⟨i, b, w, hwb, hws⟩ := P.exists_capCoord_eq hO
    have hside : q a = P.capSide q i b ((0 : ℝ), w) := by
      rw [P.capSide_eq_depth, ha, ← hws]
      exact congrArg (fun t => q (t, _)) (Subtype.ext (by
        simp))
    -- the point lies under a coupon
    have hseg : w ∈ discSegment δ := by
      rcases hx with (hx | hx) | hx
      · rw [N.graph.iUnion_chart_image_support_eq] at hx
        rcases hx with ⟨z, hz, hzx⟩ | hx
        · rw [h.figure_fst_eq] at hz
          simp only [mem_iUnion] at hz
          obtain ⟨p, -, v, hv, hz⟩ := hz
          have e := h.eq_of_lt_one (a := (projIcc (0 : ℝ) 1 zero_le_one v, p.pt)) (b := a)
            (by rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv.1)]; exact hv.1.2)
            ((fst_of_mem_coreFigure hz).symm.trans hzx)
          have e1 : v = (a.1 : ℝ) := by
            rw [← e, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv.1)]
          exact absurd (e1.trans h1) hv.1.2.ne
        · rw [h.figure_snd] at hx
          simp only [mem_iUnion, mem_range] at hx
          obtain ⟨c, ⟨j, -, ρ, hρ, -, -⟩, u, hu⟩ := hx
          rw [hρ, ArcPairs.couponSquare_eq_capSide] at hu
          set x := δ * ((ρ u : ℝ × ℝ).1 - 1 / 2)
          have hxI : x ∈ Icc (-(δ / 2)) (δ / 2) :=
            ⟨show _ ≤ δ * ((ρ u : ℝ × ℝ).1 - 1 / 2) by
                nlinarith [mul_nonneg h.width.1.le (ρ u).2.1.1],
              show δ * ((ρ u : ℝ × ℝ).1 - 1 / 2) ≤ _ by
                nlinarith [mul_le_mul_of_nonneg_left (ρ u).2.1.2 h.width.1.le]⟩
          have hxb := discSegment_subset_ball h.width (mem_image_of_mem meridianPt hxI)
          have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
          split_ifs at hu with hle
          · obtain ⟨-, e, -⟩ := h.capSide_eq (z := ((0 : ℝ), w))
              (z' := (1 / 4 - (ρ u : ℝ × ℝ).2 / 2, meridianPt x)) h01 hwb
              ⟨by linarith [(ρ u).2.2.1], by linarith [(ρ u).2.2.1]⟩ hxb
              (hside.symm.trans hu.symm)
            rw [show w = meridianPt x from congrArg Prod.snd e]
            exact mem_image_of_mem _ hxI
          · obtain ⟨-, e, -⟩ := h.capSide_eq (z := ((0 : ℝ), w))
              (z' := (((ρ u : ℝ × ℝ).2 - 1 / 2) / 2, meridianPt x)) h01 hwb
              ⟨by linarith, by linarith [(ρ u).2.2.2]⟩ hxb (hside.symm.trans hu.symm)
            rw [show w = meridianPt x from congrArg Prod.snd e]
            exact mem_image_of_mem _ hxI
      · obtain ⟨y, -, hy⟩ := hx
        exact absurd (hy ▸ BordismB.inEnd_mem_boundary _ y) hb
      · obtain ⟨y, -, hy⟩ := hx
        exact absurd (hy ▸ BordismB.outEnd_mem_boundary _ y) hb
    -- near it the homeomorphism is the change between the two charts
    obtain ⟨β, ε, W, hε, hW, hδW, -, -, hβ, hβq⟩ := hd i
    obtain ⟨β', ε', W', hε', hW', hδW', -, -, hβ', hβq'⟩ := hd' i
    set O : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Ioo (-min ε ε') (min ε ε') ×ˢ (W ∩ W') with hOdef
    have hOopen : IsOpen O := isOpen_Ioo.prod (hW.inter hW')
    have hm : 0 < min ε ε' := lt_min hε hε'
    have hwO : ((0 : ℝ), w) ∈ O := ⟨⟨by linarith, hm⟩, hδW hseg, hδW' hseg⟩
    have heβ : ∀ z ∈ O, e (β z) = β' z := by
      rintro ⟨σ, u⟩ ⟨hσ, hu, hu'⟩
      have key : ∀ b s, 0 ≤ s → s < min ε ε' → e (β (side b * s, u)) = β' (side b * s, u) := by
        intro b s h0 hs
        rw [← hβq b s ⟨h0, hs.trans_le (min_le_left _ _)⟩ u hu,
          ← hβq' b s ⟨h0, hs.trans_le (min_le_right _ _)⟩ u hu', P.capSide_eq_depth,
          P.capSide_eq_depth, he]
      rcases le_total 0 σ with hs | hs
      · simpa [side] using key true σ hs hσ.2
      · simpa [side] using key false (-σ) (by linarith) (by linarith [hσ.1])
    have hwε : ((0 : ℝ), w) ∈ Ioo (-ε) ε ×ˢ W := ⟨⟨by linarith, hε⟩, hδW hseg⟩
    have hwε' : ((0 : ℝ), w) ∈ Ioo (-ε') ε' ×ˢ W' := ⟨⟨by linarith, hε'⟩, hδW' hseg⟩
    have hβw : β ((0 : ℝ), w) = q a := by
      rw [hside, hβq b 0 ⟨le_rfl, hε⟩ w (hδW hseg), mul_zero]
    obtain ⟨Φ, hwΦ, hΦ⟩ := hβ _ hwε
    have hqa : q a ∈ Φ.target := hβw ▸ hΦ hwΦ ▸ Φ.map_source hwΦ
    have hinv : Φ.toPartialEquiv.symm (q a) = ((0 : ℝ), w) := by
      rw [← hβw, hΦ hwΦ]
      exact Φ.left_inv hwΦ
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (f := fun x => β' (Φ.toPartialEquiv.symm x)) ?_ ?_
    · exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) N'.toBordismB.carrier
        (Φ.symm.isLocalDiffeomorphAt _ _ _ hqa) (hinv.symm ▸ hβ' _ hwε')
    · filter_upwards [Φ.open_target.mem_nhds hqa,
        (Φ.contMDiffOn_invFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds hqa)).preimage_mem_nhds (hOopen.mem_nhds
            (show Φ.toPartialEquiv.symm (q a) ∈ O from hinv.symm ▸ hwO))] with y hy hyO
      show e y = β' (Φ.toPartialEquiv.symm y)
      have hyO' : Φ.toPartialEquiv.symm y ∈ O := hyO
      rw [← heβ _ hyO', hΦ (Φ.map_target hy), Φ.right_inv hy]
  · intro p hp
    obtain ⟨r, hr, hev⟩ := hi p hp
    obtain ⟨r', hr', hev'⟩ := hi' p hp
    refine ⟨min (min r r') 1, lt_min (lt_min hr hr') one_pos, ?_⟩
    filter_upwards [hev, hev'] with y hy hy' s h0 hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨h0, (hs.trans_le (min_le_right _ _)).le⟩
    have hsr : s < min r r' := hs.trans_le (min_le_left _ _)
    rw [← hy ⟨s, hs1⟩ (hsr.trans_le (min_le_left _ _)), he,
      hy' ⟨s, hs1⟩ (hsr.trans_le (min_le_right _ _))]
  · intro p hp
    obtain ⟨r, hr, hev⟩ := ho p hp
    obtain ⟨r', hr', hev'⟩ := ho' p hp
    refine ⟨min (min r r') 1, lt_min (lt_min hr hr') one_pos, ?_⟩
    filter_upwards [hev, hev'] with z ⟨y, hy, hgy, hq₁⟩ ⟨y', hy', hgy', hq₂⟩ s h0 hs
    have hyy : y = y' := by
      have e1 := h.outEnd y fun h' => hy (P.openCaps_subset_closedCaps h')
      have e2 := h.outEnd y' fun h' => hy' (P.openCaps_subset_closedCaps h')
      rw [hgy, ← hgy', ← e2] at e1
      rcases (h.eq_iff _ _).1 e1 with e3 | ⟨-, -, e3⟩
      · exact congrArg Prod.snd e3
      · exact absurd (ArcPairs.Identified.mem_closedCaps e3) hy
    subst hyy
    have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hs.trans_le (min_le_right _ _)], by linarith⟩
    have hsr : s < min r r' := hs.trans_le (min_le_left _ _)
    have f₁ := hq₁ ⟨1 - s, hs1⟩ (by linarith [hsr.trans_le (min_le_left r r')])
    have f₂ := hq₂ ⟨1 - s, hs1⟩ (by linarith [hsr.trans_le (min_le_right r r')])
    simp only [sub_sub_cancel] at f₁ f₂
    rw [← f₁, he, f₂]
  · refine Prod.ext ?_ ?_
    · show _ '' N.graph.figure.1 = _
      rw [h.figure_fst_eq, h'.figure_fst_eq, image_iUnion₂]
      refine iUnion_congr fun p => iUnion_congr fun hp => ?_
      rw [image_iUnion₂]
      refine iUnion_congr fun v => iUnion_congr fun hv => ?_
      refine image_coreFigure (j := e) (Ψ := cylinderLift q) (Ψ' := cylinderLift q') (f := id)
        ?_ (h.mdifferentiableAt_lift hv.1 _) (h'.mdifferentiableAt_lift hv.1 _) (hasDerivAt_id v)
        one_pos (Eventually.of_forall fun z => he _)
      refine (h.isLocalDiffeomorphAt_homeomorph h' he
        (a := (projIcc (0 : ℝ) 1 zero_le_one v, p.pt)) ?_).mdifferentiableAt (by simp)
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv.1)]
      exact hv.1
    · show _ '' N.graph.figure.2 = _
      rw [h.figure_snd, h'.figure_snd]
      have hsq : ∀ i u, e (P.couponSquare q δ i u) = P.couponSquare q' δ i u := fun i u => by
        unfold ArcPairs.couponSquare
        dsimp only
        split_ifs <;> exact he _
      refine Set.ext fun w => ⟨?_, ?_⟩
      · rintro ⟨c, ⟨i, hc, ρ, hρ, h2, h3⟩, rfl⟩
        exact ⟨i, hc, ρ, fun u => (congrArg e (hρ u)).trans (hsq i _), h2, h3⟩
      · rintro ⟨i, hc, ρ, hρ, h2, h3⟩
        refine ⟨(fun u => P.couponSquare q δ i (ρ u), w.2), ⟨i, hc, ρ, fun _ => rfl, h2, h3⟩,
          Prod.ext (funext fun u => ?_) rfl⟩
        exact (hsq i _).trans (hρ u).symm

/-- **A parametrisation can be normalised** at the same width. -/
theorem exists_normal (h : IsGluingParam P glue N q δ) :
    ∃ f, IsNormal P glue N f δ := by
  obtain ⟨f₁, hf₁, hin, hout⟩ :=
    h.exists_product_near_marks fun p hp => ArcPairs.mem_centres_of_mem_closedCaps hp
  obtain ⟨f₂, hf₂, hsame, hd⟩ := hf₁.exists_disc_normal
  refine ⟨f₂, hf₂, ⟨fun p hp => ?_, fun p hp => ?_⟩, hd⟩
  · obtain ⟨r, hr, hev⟩ := hin p hp
    refine ⟨min r (3 / 4), lt_min hr (by norm_num), hev.mono fun y hy t ht => ?_⟩
    rw [hsame _ (Or.inl (ht.le.trans (min_le_right _ _))), hy t (ht.trans_le (min_le_left _ _))]
  · obtain ⟨r, hr, hev⟩ := hout p hp
    refine ⟨r, hr, hev.mono fun z ⟨y, hy, hg, hy'⟩ => ⟨y, hy, hg, fun t ht => ?_⟩⟩
    rw [hsame _ (Or.inr fun h' => hy (P.openCaps_subset_closedCaps h')), hy' t ht]

end IsGluingParam

/-- **Two gluing cobordisms of the same caps are diffeomorphic.** -/
theorem IsFoldedCobordism.isDiffeomorphic
    (h : IsFoldedCobordism P glue N) (h' : IsFoldedCobordism P glue N') :
    N.IsDiffeomorphic N' := by
  obtain ⟨h0, q, δ, hq⟩ := h.exists_param
  obtain ⟨h0', q', δ', hq'⟩ := h'.exists_param
  obtain ⟨q'₁, hq'₁⟩ :=
    hq'.exists_stretch (fun p hp => ArcPairs.mem_centres_of_mem_closedCaps hp) hq.width
  obtain ⟨f, hf⟩ := hq.exists_normal
  obtain ⟨f', hf'⟩ := hq'₁.exists_normal
  exact IsGluingParam.isDiffeomorphic_of_normal hf hf' (h0.trans h0'.symm)

end DefectTQFT.FRS

end
