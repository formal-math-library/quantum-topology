/-
The spliced network of the uncut sheet over the band.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Uncut
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.UncutShown

/-!
# The straight picture of the spliced network

The layout of the uncut sheet has in the band only the three coupons of the strip, the two
segments between them and segments on the boundary: the old pieces and segments stay off the
half-discs with their margins.  So its drawn network shows the straight picture there.

## Main results

* `DefectTQFT.FRS.IsChordCollar.mem_strip_of_band`: what is moved into the band or lies over it.
* `DefectTQFT.FRS.FootSegments.showsEdge`: what the spliced network has in the band.
* `DefectTQFT.FRS.FootSegments.isShownOver`: the band part of its figures.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open DefectTQFT.FrobeniusNetwork (coaction pairing)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ w : ℝ}

omit [RightRigidCategory C] in
/-- What the collar moves into a band of width at most `φ₁ / 50`, and what the points of the band
near the boundary lie over, is in the strip of the width `φ₁ / 8`. -/
theorem IsChordCollar.mem_strip_of_band (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r)
    (hf : IsIntervalCollar X f ε M N) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hw : w ≤ φ₁ / 50) {x : X.carrier}
    (hx : x ∈ f '' closedBand w) :
    (∀ y, c.push y = x → y ∈ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8}) ∧
      (c.depth x < 1 → c.proj x ∈ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8}) := by
  obtain ⟨z, ⟨hz, hzw⟩, rfl⟩ := hx
  have key : ∀ z : ℝ × ℝ, z ∈ unitDisc → |z.2| ≤ φ₁ / 50 → ∀ y, c.push y = f z →
      y ∈ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := fun z hz hz2 y hy => by
    obtain ⟨z', hz', hz'2, rfl⟩ := hc.exists_eq_of_push_eq hf hr hφ₁ hz
      (hz2.trans (by linarith [hφ₁.1])) hy
    exact mem_image_of_mem f ⟨hz', by linarith⟩
  refine ⟨key z hz (hzw.trans hw), fun hd => ?_⟩
  rcases le_or_gt |z.1| (2 / 5) with h | h
  · obtain ⟨y, -, -, hy, -⟩ := hc.exists_push_eq hr hφ₁ hf h (hzw.trans hw)
    exact absurd (hy ▸ c.range_push.le (mem_range_self (f y))) (not_le.2 hd)
  obtain ⟨t, ht, m, he, hlt, -, h1⟩ := hc.exists_line hr hφ₁ hf hz
    ((hzw.trans hw).trans (by linarith [hφ₁.1])) (by linarith)
  rw [← he, c.proj_point]
  have hk : 2 / 5 / |z.1| ≤ 1 := (div_le_one (by linarith)).2 h.le
  have hk0 : 0 ≤ 2 / 5 / |z.1| := by positivity
  refine key ((2 / 5 / |z.1|) • z) ?_ ?_ (c.point 0 m)
    ((c.push_point_of_le le_rfl zero_le_one m).trans (by rw [zero_add, h1]))
  · show (2 / 5 / |z.1| * z.1) ^ 2 + (2 / 5 / |z.1| * z.2) ^ 2 ≤ 1
    have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz
    calc _ = (2 / 5 / |z.1|) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hk0 hk) hz' (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · show |2 / 5 / |z.1| * z.2| ≤ _
    rw [abs_mul, abs_of_nonneg hk0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hzw.trans hw)

namespace FootSegments

variable {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'} {cY : BoundaryCollar Y.sheet.carrier}
  {G : Set X.carrier} {b c₀ : ℝ} {L : Layout cY} {P : SheetPatch Y.sheet X}
  {site : Bool → L.Site} {S : StripPieces f c b φ₁ edgeTurnHeight G}
  (F : FootSegments L P site c₀ S) (hf : IsIntervalCollar X f ε M N) (hF : P.Follows cY c)
  (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
  (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x)
  (hbulk : Function.Surjective P.bulk) (hr : IsLineRadius r) (hc : IsChordCollar f c r a φ₁)
  (hφ₁ : 0 < φ₁) (hc₀ : φ₁ ≤ c₀) (hc₀ε : c₀ < ε) (hb : b ∈ Ioc 0 (φ₁ / 100))
  (hG : G = P.toPart '' (L.carrier ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪
    edgeArc f c b edgeTurnHeight)
  (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
  (hsite : ∀ b', L.point (site b') = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b')) ∧
    L.region (site b') = Y.capRegion c₀ b' ∧ (L.disc (site b')).carrier ⊆ Y.capRegion 0 b' ∧
    ∀ j, (L.disc (site b')).rayCurve (L.angle (site b')) j ((L.piece (site b')).a j) ∈
      (𝓡∂ 2).boundary Y.sheet.carrier)
  (hmarks : ∀ b', L.marks (site b') = ∅)
  (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
  (harc : edgeArc f c b edgeTurnHeight ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8})
  {D : Double X} {D' : Double Y.sheet} {Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier}
  {O : Y.sheet.Bulk → Set (ℝ × ℝ)}
  {g : ∀ i, (L.piece i).part.Inner → ℝ → Y.sheet.carrier × ℝ}
  {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (hM : P.Matches D' D)
  (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
  (hΦ : ∀ p, IsFieldChart p (Φ p) (O p)) (hO : ∀ p, MapsTo (Φ p) (O p) P.toPart.source)
  (h : ∀ i ∉ range site, (L.piece i).part.IsDrawn D' Φ O (g i) (ν i))
  (T : Layout.Splice.NewDrawing
    (F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hb isEdgeHeight_edgeTurnHeight hG hfaces
      hsite hmarks hapart harc) D)
  (hΦoff : ∀ p b', Disjoint (Φ p '' O p) (Y.capRegion c₀ b'))
  (hw : w ≤ φ₁ / 50) (hins : ∀ β, ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → X.bdryPt β ≠ f z)
  {Γ : ColumnChart X}
  (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(b * (p.2 - 1 / 2))))

include hΦoff hw hins hΓ in
/-- **What the spliced network has in the band.** -/
theorem showsEdge :
    Network.ShowsEdge
      (Layout.Splice.splicedNetwork
        (F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hb isEdgeHeight_edgeTurnHeight hG hfaces
          hsite hmarks hapart harc) hM hΦd hΦ hO h T) D c f w Γ := by
  let Sp := F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hb isEdgeHeight_edgeTurnHeight hG
    hfaces hsite hmarks hapart harc
  let K := Sp.splicedNetwork hM hΦd hΦ hO h T
  have hφ : φ₁ ∈ Ioo 0 ε := ⟨hφ₁, hc₀.trans_lt hc₀ε⟩
  have hgrid : ∀ p : ℝ × ℝ, Γ (p.1 / 40, p.2 / 40) = f (stripPoint b p) := fun p => by
    rw [hΓ]
    exact congrArg f (Prod.ext (by simp [stripPoint]; ring) (by simp [stripPoint]; ring))
  -- old things are off the strip
  have hstrip : ∀ {x}, (∀ b', x ∉ Y.capRegion c₀ b') →
      P.toPart x ∉ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := fun hx =>
    (Y.apply_notMem_strip hf hPs hP (show φ₁ / 8 ≤ c₀ by linarith) hc₀ε (hφ₁.le.trans hc₀) hx).2
  have hband : ∀ (i : {i // i ∉ Sp.dropped}), ∀ x ∈ (Sp.carriedPiece i).part.image,
      x ∉ f '' closedBand w := by
    rintro ⟨i, hi⟩ x hx hxb
    have hold : ∀ y ∈ L.region i, ∀ b', y ∉ Y.capRegion c₀ b' := fun y hy b' hy' => by
      rw [← (hsite b').2.1] at hy'
      exact disjoint_left.1 (L.region_apart _ _ fun e => hi ⟨b', e.symm⟩) hy hy'
    obtain ⟨hpush, hproj⟩ := hc.mem_strip_of_band hr hf hφ hw hxb
    rcases (Sp.carriedPiece ⟨i, hi⟩).image_subset hx with ⟨_, ⟨y, hy, rfl⟩, e⟩ | ⟨hd, y, hy, e⟩
    · exact hstrip (hold y hy) (hpush _ e)
    · exact hstrip (hold y hy) (e.symm ▸ hproj hd)
  obtain ⟨hFRS, hshift, -⟩ := Sp.layout.isFRS_drawnNetwork
    (Sp.disjoint_extendChart hΦd hO T) (Sp.isDrawn_extend hM hΦ hO h T) fun p => by
      by_cases hp : p ∈ range P.bulk
      · obtain ⟨q, rfl⟩ := hp
        rw [P.extendChart_bulk, P.bulk_injective.extend_apply]
        exact (hΦ q).carry P (hO q)
      · exact absurd (hbulk p) hp
  refine ⟨hFRS.1, hFRS.2.1, hshift, ?_, ?_⟩
  · -- the coupons
    have hend : ∀ σ : Bool, ∃ d, ∃ x, (S.piece (some σ)).part.kind d = .boundaryVertex x :=
      fun σ => by
      obtain ⟨d, -⟩ := (S.piece (some σ)).part.slot_leg (S.arm σ)
      by_cases hd : ((S.piece (some σ)).part.kind d).IsOnLine
      · rcases hd with ⟨x, hx⟩ | ⟨β, hβ⟩
        · exact ⟨d, x, hx⟩
        · exact absurd (((S.piece _).boundaryField_at β d hβ).trans (S.point_end σ))
            (hins β _ (by show (side σ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1; cases σ <;> simp [side])
              (by simp; linarith))
      · exfalso
        have hq : ((2 / 3, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
          norm_num [unitSquare]
        have hdeep := (S.piece (some σ)).deeper d hd _ hq
        obtain ⟨-, h1, -⟩ := hc.depth_stripDraw hr hφ hf hb σ (z := !₂[10, 0])
          (by norm_num) (by norm_num)
        have e : (S.piece (some σ)).part.plaque d (2 / 3, 1 / 2) = stripDraw f b σ !₂[10, 0] := by
          rw [S.plaque_end σ d hq]
          refine congrArg (fun p => f (stripPoint b p)) ?_
          cases σ <;> norm_num [side]
        rw [e, h1.2 (by norm_num)] at hdeep
        exact lt_irrefl _ hdeep
    have hmid : ∃ d, (S.piece none).part.kind d = .edge := by
      obtain ⟨d, -, h2⟩ := (S.piece none).bottom_slot (S.mid true) (S.out_arm true).2
      refine ⟨d, (h2 fun hb' => ?_).1⟩
      exact S.seg_notMem_boundary true (right_mem_Icc.2 zero_le_one) ((S.seg_one true).symm ▸ hb')
    choose dv xv hxv using hend
    obtain ⟨dm, hdm⟩ := hmid
    set cpn : Fin 3 → Fin K.graph.coupons :=
      ![Sp.layout.coupon (.inr (some true)) (dv true),
        Sp.layout.coupon (.inr (some false)) (dv false),
        Sp.layout.coupon (.inr none) dm]
    have hplaque : ∀ n d, K.plaque (Sp.layout.coupon (.inr n) d) = (S.piece n).part.plaque d :=
      fun n d => Sp.layout.plaque_coupon (.inr n) d
    refine ⟨cpn, fun d q hq => ?_, fun σ => ⟨xv σ, ?_⟩,
      (Sp.layout.kind_coupon (.inr none) dm).trans hdm, fun d hd q hq => ?_⟩
    · fin_cases d
      · exact ((congrFun (hplaque _ _) q).trans (S.plaque_end true _ hq)).trans (hgrid _).symm
      · exact ((congrFun (hplaque _ _) q).trans (S.plaque_end false _ hq)).trans (hgrid _).symm
      · exact ((congrFun (hplaque _ _) q).trans (S.plaque_middle _ hq)).trans (hgrid _).symm
    · cases σ
      · exact (Sp.layout.kind_coupon (.inr (some false)) _).trans (hxv false)
      · exact (Sp.layout.kind_coupon (.inr (some true)) _).trans (hxv true)
    · obtain ⟨i, d', rfl⟩ := Sp.layout.exists_coupon d
      rcases i with i | n
      · exact hband i _ (congrFun (Sp.layout.plaque_coupon (.inl i) d') q ▸
          (Sp.carriedPiece i).part.plaque_mem_image d' hq)
      · -- one coupon at a new place
        exfalso
        have hq₀ : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
        rcases n with _ | _ | _
        · exact hd ⟨2, congrArg (Sp.layout.coupon (.inr none)) ((S.piece none).part.plaque_injective
            dm d' _ hq₀ _ hq₀ ((S.plaque_middle dm hq₀).trans (S.plaque_middle d' hq₀).symm)).1⟩
        · exact hd ⟨1, congrArg (Sp.layout.coupon (.inr (some false)))
            ((S.piece (some false)).part.plaque_injective (dv false) d' _ hq₀ _ hq₀
              ((S.plaque_end _ _ hq₀).trans (S.plaque_end _ d' hq₀).symm)).1⟩
        · exact hd ⟨0, congrArg (Sp.layout.coupon (.inr (some true)))
            ((S.piece (some true)).part.plaque_injective (dv true) d' _ hq₀ _ hq₀
              ((S.plaque_end _ _ hq₀).trans (S.plaque_end _ d' hq₀).symm)).1⟩
  · -- the ribbons
    set rA : Bool → Fin K.graph.ribbons := fun σ => Sp.layout.ribbon (.inr (.inr (.inr σ)))
    have hstr : ∀ σ, K.strand (rA σ) = fun s => (c.push (S.seg σ s), (0 : ℝ)) := fun σ =>
      Sp.layout.drawnNetwork_strand_inr (Sp.disjoint_extendChart hΦd hO T)
        (Sp.isDrawn_extend hM hΦ hO h T) (.inr (.inr σ))
    have hfr : ∀ σ, K.framing (rA σ) = fun _ => (0, 1) := fun σ =>
      Sp.layout.drawnNetwork_framing_inr (Sp.disjoint_extendChart hΦd hO T)
        (Sp.isDrawn_extend hM hΦ hO h T) (.inr (.inr σ))
    refine ⟨rA, fun σ => ⟨fun s _ =>
      ⟨congrArg Prod.snd (congrFun (hstr σ) s), congrFun (hfr σ) s⟩, ?_, ?_⟩, ?_⟩
    · rw [hstr]
      refine (S.push_seg σ).trans ?_
      rw [show Γ ∘ straightCurve (endArm σ) = (fun p => f (stripPoint b p)) ∘
        straightPoint (endArm σ) from funext fun s => hgrid _, image_comp, straightPoint_image]
      cases σ <;> simp [endArm, straightRibbon, image_image]
    · rw [hstr]
      show c.push (S.seg σ 0) = _
      rw [S.seg_zero, S.push_arm, straightCurve_endArm_zero]
      refine ((congrArg Γ ?_).trans (hgrid _)).symm
      cases σ <;> norm_num [endVertex, straightSquare]
    · intro r' hr' hmod s hs hxb
      obtain ⟨x, rfl⟩ := Sp.layout.gluing.ribbonEquiv.surjective r'
      have hns : ∀ τ, x = .inr τ → ¬ ∀ s ∈ Icc (0 : ℝ) 1,
          Sp.layout.curve τ s ∈ (𝓡∂ 2).boundary X.carrier := fun τ e hb' =>
        hmod ((Sp.layout.endsAsModule_iff x).2 ⟨τ, e, hb'⟩)
      rcases x with ⟨i | n, ρ⟩ | τ | τ | σ
      · have e : K.strand (Sp.layout.ribbon (.inl ⟨.inl i, ρ⟩)) =
            fun s => (P.toPart (g i.1 ρ s).1, (g i.1 ρ s).2) :=
          Sp.splicedNetwork_strand_old hM hΦd hΦ hO h T i ρ
        rw [e] at hxb
        have hd := h i.1 i.2
        by_cases hv : ∀ p above, ¬ (L.piece i.1).part.IsVertical p above ρ
        · rw [hd.planar ρ hv] at hxb
          exact hband i _ ((Sp.carriedPiece i).part.core_mem_image ρ hs) hxb
        · simp only [not_forall, not_not] at hv
          obtain ⟨p, above, hp⟩ := hv
          obtain ⟨q, hq, e'⟩ := (hd.column p above ρ hp).2.2.1 s hs
          obtain ⟨z, hz, hze⟩ := hxb
          refine hstrip (fun b' hb' => disjoint_left.1 (hΦoff p b')
            (mem_image_of_mem _ hq) hb') ⟨z, ⟨hz.1, hz.2.trans (by linarith)⟩, ?_⟩
          simp only at hze
          rw [hze, e']
      · exact (S.isEmpty_inner n).false ρ
      · have e : K.strand (Sp.layout.ribbon (.inr (.inl τ))) =
            fun s => (c.push (P.toPart (L.curve τ.1 s)), (0 : ℝ)) :=
          Sp.layout.drawnNetwork_strand_inr (Sp.disjoint_extendChart hΦd hO T)
            (Sp.isDrawn_extend hM hΦ hO h T) (.inl τ)
        rw [e] at hxb
        exact hstrip (F.kept_off τ.1 (fun e' he' => τ.2 ⟨e', he'⟩) s hs)
          ((hc.mem_strip_of_band hr hf hφ hw hxb).1 _ rfl)
      · exact hns (.inr (.inl τ)) rfl fun s hs => (F.on_boundary τ s hs).1
      · exact hr' ⟨σ, rfl⟩

include hΦoff hw hins hΓ in
/-- **The band part of the spliced network**: the straight picture of the edge, continued by the
lines of the two modules. -/
theorem isShownOver (hbw : b / 2 ≤ w) (hwb : w ≤ 2 * b)
    (hdom : ∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (b * (p.2 - 1 / 2)) ^ 2 < 1 →
      |b * (p.2 - 1 / 2)| < ε → p ∈ Γ.dom) :
    IsShownOver (f '' closedBand w)
      ((Layout.Splice.splicedNetwork
          (F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hb isEdgeHeight_edgeTurnHeight hG hfaces
            hsite hmarks hapart harc) hM hΦd hΦ hO h T).strandFigure D.height,
        (Layout.Splice.splicedNetwork
          (F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hb isEdgeHeight_edgeTurnHeight hG hfaces
            hsite hmarks hapart harc) hM hΦd hΦ hO h T).couponFigure) Γ
      ((⋃ i, curveLines (straightCurve i) (Icc 0 1)
        ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).ribbon i)) ∪
        bandLines M.X N.X (w / b))
      (range fun d => ((fun z : unitSquare => straightSquare d z),
        Arrow.mk ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).coupon d))) :=
  (F.showsEdge hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hb hG hfaces hsite hmarks hapart harc hM hΦd
    hΦ hO h T hΦoff hw hins hΓ).isShownOver hc hf hr ⟨hφ₁, hc₀.trans_lt hc₀ε⟩ hb hbw hwb hΓ hdom
    fun β z hz hz2 => (hins β z hz hz2).symm

end FootSegments

end DefectTQFT.FRS

end
