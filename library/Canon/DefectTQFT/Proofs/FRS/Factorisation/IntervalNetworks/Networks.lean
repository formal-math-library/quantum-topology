/-
The networks for the factorisation along an interval.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Cut
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.CutSide
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.MatchedDouble
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.RestFigure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.SplicedFigure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Turned
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Uncut
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.UncutPicture
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.ChordCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.LegCot
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPiecesExist
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.UncutCarrier
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.UncutSeam
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.StripChart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval

/-!
# Networks of a sheet and of its cuts along an interval

A sheet with an interval has a network which near the interval is, after a motion in space, the
picture of the edge between the two boundary lines, and which off a band around the interval is
that of a network of each cut sheet, whose half-discs show the pictures of the caps.

## Main results

* `DefectTQFT.FRS.exists_intervalNetworks`: the networks.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB DGGPR BordismB Set Filter Function
open DefectTQFT.FrobeniusNetwork (coaction pairing)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ → X.carrier} {r₀ : ℝ} {M N : Mod C A}

section Pieces

variable {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r₀ M N U U' ψ ψ'}

omit [RigidCategory C] in
/-- A layout on the collar of the half-discs with the piece of the field at a pole has that piece
at a site whose disc, coupons and ribbons lie in the half-disc. -/
theorem IntervalCut.CapCollar.pole_site {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ) (hδ : 0 < δ)
    (L : Layout K.collar) {b : Bool} {c₀ : ℝ} {W : Net.Disc Y.sheet.carrier}
    {P : Piece K.collar L.carrier (Y.capRegion c₀ b) ∅
      (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b))) W Net.lineAngles}
    (hW : W.carrier ⊆ Y.capRegion 0 b)
    (hcut : ∀ j, W.rayCurve Net.lineAngles j (P.a j) ∈ (𝓡∂ 2).boundary Y.sheet.carrier)
    (hkind : ∀ d, P.part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b)))
    (hplaque : ∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b)
    (hcore : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2))) {i : L.Site}
    (hplaced : L.placed i = ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)),
      Y.capRegion c₀ b, ∅, 2, W, Net.lineAngles, P⟩) :
    (L.point i = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧ L.region i = Y.capRegion c₀ b ∧
      (L.disc i).carrier ⊆ Y.capRegion 0 b ∧
      ∀ j, (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) ∈
        (𝓡∂ 2).boundary Y.sheet.carrier) ∧ L.marks i = ∅ ∧
    (∀ d, ∀ q ∈ unitSquare, (L.piece i).part.plaque d q ∈ Y.capRegion 0 b) ∧
    (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (L.piece i).part.core e s ∈ Y.capRegion 0 b) ∧
    ∀ p above e, ¬ (L.piece i).part.IsVertical p above e := by
  suffices key : ∀ Q : PlacedPiece K.collar,
      Q = ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)),
        Y.capRegion c₀ b, ∅, 2, W, Net.lineAngles, P⟩ →
      (Q.2.1 = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧ Q.2.2.1 = Y.capRegion c₀ b ∧
        Q.2.2.2.2.2.1.carrier ⊆ Y.capRegion 0 b ∧
        ∀ j, Q.2.2.2.2.2.1.rayCurve Q.2.2.2.2.2.2.1 j (Q.2.2.2.2.2.2.2.a j) ∈
          (𝓡∂ 2).boundary Y.sheet.carrier) ∧ Q.2.2.2.1 = ∅ ∧
      (∀ d, ∀ q ∈ unitSquare, Q.2.2.2.2.2.2.2.part.plaque d q ∈ Y.capRegion 0 b) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, Q.2.2.2.2.2.2.2.part.core e s ∈ Y.capRegion 0 b) ∧
      ∀ p above e, ¬ Q.2.2.2.2.2.2.2.part.IsVertical p above e from key _ hplaced
  intro Q hQ
  subst hQ
  refine ⟨⟨rfl, rfl, hW, hcut⟩, rfl, ?_, ?_, ?_⟩
  · intro d q hq
    rw [hplaque d]
    exact ⟨_, ⟨(poleSquare_inside b hq).1.le, by linarith [(poleSquare_inside b hq).2]⟩, rfl⟩
  · intro e s hs
    rw [hcore e s hs]
    exact K.point_mem_capRegion hδ b ⟨(CapBand.mul_legTime_mem (b := b) hs).2.1,
      (CapBand.mul_legTime_mem (b := b) hs).2.2.trans (by norm_num)⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rintro p above e ⟨d, hd, -⟩
    simp [hkind] at hd

/-- **The uncut sheet off a band.**  Off a band which contains the new pieces the network of the
spliced layout has the figure of the network of the cut sheet. -/
theorem FootSegments.figureOver_splice {cY : BoundaryCollar Y.sheet.carrier}
    {cX : BoundaryCollar X.carrier} {G : Set X.carrier} {h φ₁ c₀ w : ℝ} {e : ℝ → ℝ}
    {L : Layout cY} {P : SheetPatch Y.sheet X} {site : Bool → L.Site}
    {S : StripPieces f cX h φ₁ e G} (F : FootSegments L P site c₀ S)
    (hf : IsIntervalCollar X f r₀ M N) (hF : P.Follows cY cX)
    (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x)
    (hbulk : Function.Surjective P.bulk) {r : ℝ → ℝ} (hr : IsLineRadius r) {a : ℝ}
    (hc : IsChordCollar f cX r a φ₁) (hφ₁ : 0 < φ₁) (hc₀ : φ₁ ≤ c₀) (hc₀ε : c₀ < r₀)
    (hh : h ∈ Ioc 0 (φ₁ / 100)) (he : IsEdgeHeight e)
    (hG : G = P.toPart '' (L.carrier ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪
      edgeArc f cX h e)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
    (hsite : ∀ b, L.point (site b) = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧
      L.region (site b) = Y.capRegion c₀ b ∧ (L.disc (site b)).carrier ⊆ Y.capRegion 0 b ∧
      ∀ j, (L.disc (site b)).rayCurve (L.angle (site b)) j ((L.piece (site b)).a j) ∈
        (𝓡∂ 2).boundary Y.sheet.carrier)
    (hmarks : ∀ b, L.marks (site b) = ∅)
    (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
    (harc : edgeArc f cX h e ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8})
    (hw : h ≤ w ∧ w < r₀) {T : Layout.Splice L P cX}
    (hT : T = F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hh he hG hfaces hsite hmarks hapart
      harc)
    {D' : Double Y.sheet} {D : Double X} (hM : P.Matches D' D)
    {Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier} {O : Y.sheet.Bulk → Set (ℝ × ℝ)}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (hΦ : ∀ p, IsFieldChart p (Φ p) (O p)) (hO : ∀ p, MapsTo (Φ p) (O p) P.toPart.source)
    {g : ∀ i, (L.piece i).part.Inner → ℝ → Y.sheet.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hd : ∀ i, (L.piece i).part.IsDrawn D' Φ O (g i) (ν i)) (Tnew : T.NewDrawing D)
    (hplaque : ∀ b d, ∀ q ∈ unitSquare,
      (L.piece (site b)).part.plaque d q ∈ Y.capRegion 0 b)
    (hcore : ∀ b e, ∀ s ∈ Icc (0 : ℝ) 1, (L.piece (site b)).part.core e s ∈ Y.capRegion 0 b)
    (hvert : ∀ b p above e, ¬ (L.piece (site b)).part.IsVertical p above e) :
    figureOver (f '' closedBand w)ᶜ
        ((T.splicedNetwork hM hΦd hΦ hO (fun i _ => hd i) Tnew).strandFigure D.height,
          (T.splicedNetwork hM hΦd hΦ hO (fun i _ => hd i) Tnew).couponFigure) =
      pushRead (fun p : Y.sheet.carrier × ℝ => (P.toPart p.1, p.2))
        (figureOver (⋃ b, Y.capRegion w b)ᶜ ((L.drawnNetwork hΦd hd).strandFigure D'.height,
          (L.drawnNetwork hΦd hd).couponFigure)) := by
  subst hT
  have hw0 : 0 ≤ w := hh.1.le.trans hw.1
  have hsub0 : ∀ b, Y.capRegion 0 b ⊆ Y.capRegion w b := fun b =>
    image_mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩
  have hΩ : (⋃ b, Y.capRegion w b)ᶜ ⊆ P.toPart.source := fun y hy => hPs.symm ▸ fun hm =>
    let ⟨b, hb'⟩ := mem_iUnion.1 hm
    hy (mem_iUnion.2 ⟨b, hsub0 b hb'⟩)
  have himg : P.toPart '' (⋃ b, Y.capRegion w b)ᶜ = (f '' closedBand w)ᶜ :=
    Y.image_patch_compl hf hP ⟨hw0, hw.2⟩
  have hstrip : ∀ {u v : ℝ}, u ∈ Icc (9 : ℝ) 32 → v ∈ Icc (0 : ℝ) 40 →
      f (stripPoint h (u, v)) ∉ P.toPart '' (⋃ b, Y.capRegion w b)ᶜ := by
    intro u v hu hv hm
    rw [himg] at hm
    refine hm (mem_image_of_mem f ?_)
    have h2 : |h * (20 - v) / 40| ≤ h / 2 := abs_le.2
      ⟨by nlinarith [hv.2, hh.1], by nlinarith [hv.1, hh.1]⟩
    have h3 : |(u - 20) / 25| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h4 : h ≤ 1 := hw.1.trans (hw.2.le.trans (hf.width.2.le.trans (by norm_num)))
    refine ⟨show ((u - 20) / 25) ^ 2 + (h * (20 - v) / 40) ^ 2 ≤ 1 from ?_, ?_⟩
    · rw [← sq_abs, ← sq_abs (h * (20 - v) / 40)]
      nlinarith [abs_nonneg ((u - 20) / 25), abs_nonneg (h * (20 - v) / 40)]
    · exact h2.trans (by linarith [hw.1, hh.1])
  have hplaqueX : ∀ (n : Option Bool) d, ∀ q ∈ unitSquare,
      (S.piece n).part.plaque d q ∉ P.toPart '' (⋃ b, Y.capRegion w b)ᶜ := by
    rintro (_ | right) d q ⟨⟨h1, h2⟩, h3, h4⟩
    · rw [S.plaque_middle d ⟨⟨h1, h2⟩, h3, h4⟩]
      exact hstrip ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · rw [S.plaque_end right d ⟨⟨h1, h2⟩, h3, h4⟩]
      cases right <;> exact hstrip ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [← himg]
  refine (F.splice hf hF hPs hP hbulk hr hc hφ₁ hc₀ hc₀ε hh he hG hfaces hsite hmarks hapart
    harc).figureOver_splicedNetwork hM hΦd hΦ hO hd Tnew hΩ ?_ ?_
    (fun n ρ => ((S.isEmpty_inner n).false ρ).elim) ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ ρ s hs hm
    rw [(hd _).planar ρ fun p above => hvert b p above ρ] at hm
    exact hm (mem_iUnion.2 ⟨b, hsub0 b (hcore b ρ s hs)⟩)
  · rintro _ ⟨b, rfl⟩ d
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
    exact ⟨_, h0, fun hm => hm (mem_iUnion.2 ⟨b, hsub0 b (hplaque b d _ h0)⟩)⟩
  · intro n d
    exact ⟨((0 : ℝ), (0 : ℝ)), by simp [unitSquare], hplaqueX n d _ (by simp [unitSquare])⟩
  · rintro (τ | right)
    · obtain ⟨σ, hσ, m, hm, n, h1, h2⟩ := F.along τ
      exact .inr ⟨σ, hσ, m, hm, n, h1, h2⟩
    · refine .inl fun s hs => ?_
      obtain ⟨u, hu, e'⟩ := (S.push_seg right).subset (mem_image_of_mem _ hs)
      show cX.push (S.seg right s) ∉ _
      rw [← e']
      refine hstrip ?_ ⟨by linarith [(he.mem u).1], by linarith [(he.mem u).2]⟩
      cases right <;> simp at hu <;> exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rintro σ ⟨e', he'⟩ s hs hm
    obtain ⟨b, hb'⟩ := he'
    have hys : L.curve σ s ∈ P.toPart.source := (hF.push_mem_iff _).1 (hΩ hm)
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ (𝓡∂ 2).boundary Y.sheet.carrier :=
      (L.sides σ).elim (fun hs' s hs => (hs' s hs).1) fun hs' => (hs' _ (Layout.level_mem e') (by
        rw [L.cuts.point σ e']
        generalize L.ray (σ, e') = z at hb'
        obtain ⟨i, j⟩ := z
        subst hb'
        exact (hsite b).2.2.2 j)).elim
    have hpush : cX.push (P.toPart (L.curve σ s)) ∈ P.toPart '' (⋃ b, Y.capRegion w b)ᶜ := by
      rw [hF.push_eq _ hys]
      exact mem_image_of_mem _ hm
    rcases F.cover _ ((P.boundary_iff _ hys).2 (hbd s hs)) with
      ⟨y, hy, e₁, hcase⟩ | ⟨right, e₁⟩ | ⟨right, j, ρ, hρ, e₁⟩ | ⟨τ, s', hs', e₁⟩
    · obtain rfl := P.toPart.injOn hy hys e₁
      rcases hcase with ⟨i, -, e₂⟩ | ⟨i, hi, j, ρ, hρ, e₂⟩ | ⟨σ', hσ', s', hs', e₂⟩
      · exact ((L.curve_mem σ hs).2 ⟨i, e₂.symm⟩).elim
      · have hρR : ρ ∈ Icc 0 (L.disc i).radius :=
          ⟨hρ.1.le, hρ.2.le.trans ((L.piece i).a_mem j).2.le⟩
        obtain ⟨e'', j', hslot, ρ', hρ', he'', -⟩ :=
          L.cuts.tail i σ s hs (e₂ ▸ ((L.star i).rayCurve_mem hρR).2)
        obtain ⟨rfl, rfl⟩ := (L.star i).rayCurve_injective ⟨hρ.1, hρR.2⟩
          ⟨(((L.piece i).a_mem j').1.trans_le hρ'.1).le, hρ'.2⟩ (e₂.symm.trans he'')
        exact absurd hρ'.1 (not_le.2 hρ.2)
      · obtain ⟨rfl, -⟩ := L.cuts.injective σ' σ s' hs' s hs e₂
        exact absurd ⟨b, hb'⟩ (hσ' e')
    · obtain ⟨x, hx, e₂⟩ := (Y.image_rest_eq hf).symm.subset (hPs.subset hys)
      rw [← e₂, hP x hx, S.point_end] at e₁
      refine absurd (e₁ ▸ mem_image_of_mem f ?_) hx
      exact ⟨by cases right <;> simp [unitDisc, side], rfl⟩
    · refine absurd hpush ?_
      rw [e₁]
      rcases (S.piece (some right)).covered j ρ ⟨hρ.1.le, hρ.2.le⟩ with
        ⟨d, q, hq, h5⟩ | ⟨r', -, -⟩
      · rw [← h5]
        exact hplaqueX _ d q hq
      · exact ((S.isEmpty_inner _).false r').elim
    · exact ⟨.inl τ, s', hs', e₁⟩

omit [RigidCategory C] in
/-- Near the interval the set of a spliced layout is the boundary with the arc of the edge. -/
theorem IntervalCut.uncut_mem_iff (hf : IsIntervalCollar X f r₀ M N) {P : SheetPatch Y.sheet X}
    (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {G₀ : Set Y.sheet.carrier} {c₀ φ₁ : ℝ}
    (hc₀ : c₀ ∈ Ico 0 r₀) (hφ₁ : φ₁ / 8 ≤ c₀)
    (hcap : ∀ b, G₀ ∩ Y.capRegion c₀ b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier) (E : Set X.carrier)
    {z : ℝ × ℝ} (hz : z ∈ unitDisc) (hz2 : |z.2| ≤ φ₁ / 8) :
    f z ∈ P.toPart '' (G₀ ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪ E ↔
      f z ∈ (𝓡∂ 2).boundary X.carrier ∨ f z ∈ E := by
  refine ⟨?_, fun h => h.elim (fun h => .inl (.inr h)) .inr⟩
  rintro ((⟨y, ⟨hy, hys⟩, e⟩ | h) | h)
  · obtain ⟨x, hx, rfl⟩ := (Y.image_rest_eq hf).symm.subset (hPs.subset hys)
    rw [hP x hx] at e
    obtain ⟨b, hb'⟩ := mem_iUnion.1
      ((Y.rest_mem_capRegion_iff hc₀ hx).2 ⟨z, ⟨hz, hz2.trans hφ₁⟩, e.symm⟩)
    have hbd := (P.boundary_iff _ hys).2 (hcap b ⟨hy, hb'⟩)
    rw [hP x hx, e] at hbd
    exact .inl hbd
  exacts [.inl h, .inr h]

omit [RigidCategory C] in
/-- The band around the interval holds the unit square of its chart. -/
theorem apply_mem_band {Γ : ColumnChart X} {b w : ℝ} (hb : 0 ≤ b) (hbw : b / 2 ≤ w)
    (hw : w ≤ 1 / 2) (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(b * (p.2 - 1 / 2))))
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) : Γ p ∈ f '' closedBand w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [hΓ]
  have hA : |b * (p.2 - 1 / 2)| ≤ w := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine mem_image_of_mem f ⟨?_, by rw [abs_neg]; exact hA⟩
  show (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (-(b * (p.2 - 1 / 2))) ^ 2 ≤ 1
  rw [neg_sq, ← sq_abs (b * (p.2 - 1 / 2))]
  nlinarith [abs_nonneg (b * (p.2 - 1 / 2))]

omit [RigidCategory C] in
/-- The lines of the modules in the band are in the domain of its chart. -/
theorem bandLines_subset_dom {Γ : ColumnChart X} {b w : ℝ} (hb : 0 < b) (hw : w ≤ 1 / 2)
    (hwε : w < r₀) (hdom : ∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (b * (p.2 - 1 / 2)) ^ 2 < 1 →
      |b * (p.2 - 1 / 2)| < r₀ → p ∈ Γ.dom) :
    ∀ e ∈ bandLines M.X N.X (w / b), e.1 ∈ Γ.dom := by
  rintro e ⟨⟨-, hx⟩, hz, -⟩
  have hx : |8 / 5 * (e.1.1 - 1 / 2)| = 2 / 5 := by
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] <;> norm_num
  rw [le_div_iff₀ hb] at hz
  have hz2 : |b * (e.1.2 - 1 / 2)| ≤ w := by
    rw [abs_mul, abs_of_pos hb]
    linarith
  refine hdom _ ?_ (hz2.trans_lt hwε)
  rw [← sq_abs, hx, ← sq_abs (b * (e.1.2 - 1 / 2))]
  nlinarith [abs_nonneg (b * (e.1.2 - 1 / 2))]

/-- **The side of the uncut sheet.**  The layout of a cut sheet gives a thin band around the
interval and a network of the sheet which shows the picture of the edge in the band and which off
it has the figure of the layout. -/
theorem IntervalCut.CapCollar.exists_uncutSide {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)
    (L : Layout K.collar) (hf : IsIntervalCollar X f r₀ M N) (hr : IsLineRadius r)
    (hδ : δ ∈ Ioo 0 r₀) {P : SheetPatch Y.sheet X}
    (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) (hPb : ∀ b, P.bulk (Y.bulkEquiv b) = b)
    {D : Double X} {D' : Double Y.sheet} (hM : P.Matches D' D) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 0 r₀)
    {Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier} {O : Y.sheet.Bulk → Set (ℝ × ℝ)}
    {g : ∀ i, (L.piece i).part.Inner → ℝ → Y.sheet.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (hΦ : ∀ p, IsFieldChart p (Φ p) (O p))
    (hd : ∀ i, (L.piece i).part.IsDrawn D' Φ O (g i) (ν i)) {site : Bool → L.Site}
    (hpole : ∀ b, (L.point (site b) = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧
        L.region (site b) = Y.capRegion c₀ b ∧ (L.disc (site b)).carrier ⊆ Y.capRegion 0 b ∧
        ∀ j, (L.disc (site b)).rayCurve (L.angle (site b)) j ((L.piece (site b)).a j) ∈
          (𝓡∂ 2).boundary Y.sheet.carrier) ∧ L.marks (site b) = ∅ ∧
      (∀ d, ∀ q ∈ unitSquare, (L.piece (site b)).part.plaque d q ∈ Y.capRegion 0 b) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (L.piece (site b)).part.core e s ∈ Y.capRegion 0 b) ∧
      ∀ p above e, ¬ (L.piece (site b)).part.IsVertical p above e)
    (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
    (hcap : ∀ b, L.carrier ∩ Y.capRegion c₀ b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier ∧
      ∀ p, Disjoint (Φ p '' O p) (Y.capRegion c₀ b)) :
    ∃ (w c : ℝ) (Γ : ColumnChart X) (cX : BoundaryCollar X.carrier) (NX : Network X),
      (0 < w ∧ 100 * w ≤ δ ∧ 25 / 4 * w ≤ c₀) ∧
      (0 < c ∧ c < r₀ ∧ w < r₀ ∧ 27 * c / 8 ≤ w ∧ w ≤ 1 / 2) ∧
      (∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * (3 * c / 4) * (p.2 - 1 / 2)))) ∧
      (∀ e ∈ bandLines M.X N.X (4 * w / (9 * c)), e.1 ∈ Γ.dom) ∧
      (∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (3 * (3 * c / 4) * (p.2 - 1 / 2)) ^ 2 < 1 →
        |3 * (3 * c / 4) * (p.2 - 1 / 2)| < r₀ → p ∈ Γ.dom) ∧
      (∀ p ∈ unitSquare, Γ p ∈ f '' closedBand w) ∧
      NX.IsFRS D ∧
      (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) j ρ δ,
        IsAdaptedTo D W j cX ρ δ → IsFitted D W j NX) ∧
      IsShownOver (f '' closedBand w) (NX.strandFigure D.height, NX.couponFigure) Γ
        ((⋃ i, curveLines (straightCurve i) (Icc 0 1)
          ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).ribbon i)) ∪
          bandLines M.X N.X (4 * w / (9 * c)))
        (range fun d => ((fun z : unitSquare => straightSquare d z),
          Arrow.mk ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).coupon d))) ∧
      (∀ i, ∃ q₀, cX.point 0 q₀ = X.bdryPt i ∧ ∀ᶠ z in 𝓝 q₀, ∃ z', ∀ u ∈ Icc (0 : ℝ) (1 / 2),
        cX.point u z ∉ f '' closedBand c ∧ K.collar.point u z' = Y.rest (cX.point u z)) ∧
      figureOver (⋃ b, Y.capRegion w b)ᶜ ((L.drawnNetwork hΦd hd).strandFigure D'.height,
          (L.drawnNetwork hΦd hd).couponFigure) =
        pushRead (fun p : X.carrier × ℝ => (Y.rest p.1, p.2))
          (figureOver (f '' closedBand w)ᶜ (NX.strandFigure D.height, NX.couponFigure)) := by
  classical
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨cX, a, hF, φ₀, hφ₀, hchord⟩ := K.exists_chordCollar hr hδ hf P hPs hP
  set φ₁ := min φ₀ (min c₀ δ)
  have hφ₁ : 0 < φ₁ := lt_min hφ₀.1 (lt_min hc₀.1 hδ.1)
  have hφc : φ₁ ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hφδ : φ₁ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hφε : φ₁ ∈ Ioo 0 r₀ := ⟨hφ₁, hφc.trans_lt hc₀.2⟩
  obtain ⟨hc, hins⟩ := hchord φ₁ ⟨hφ₁, min_le_left _ _⟩
  have hb : φ₁ / 150 ∈ Ioc 0 (φ₁ / 100) := ⟨by positivity, by linarith⟩
  obtain ⟨Γ, hΓ, hdom⟩ := hf.exists_stripChart (a := 8 / 5) (b := φ₁ / 150)
    (by norm_num) (by positivity) (by nlinarith [hφε.2]) (by linarith [hφε.2])
  have hbulk : Function.Surjective P.bulk := fun b => ⟨_, hPb b⟩
  have hO : ∀ p, MapsTo (Φ p) (O p) P.toPart.source := fun p z hz => hPs.symm ▸ fun h =>
    let ⟨b, q, hq, e⟩ := mem_iUnion.1 h
    disjoint_left.1 ((hcap b).2 p) (mem_image_of_mem _ hz)
      ⟨q, ⟨hq.1, by linarith [hq.2, hc₀.1]⟩, e⟩
  have he := isEdgeHeight_edgeTurnHeight
  have hG := fun z hz hz2 => Y.uncut_mem_iff hf hPs hP (G₀ := L.carrier) ⟨hc₀.1.le, hc₀.2⟩
    (show φ₁ / 8 ≤ c₀ by linarith) (fun b => (hcap b).1)
    (edgeArc f cX (φ₁ / 150) edgeTurnHeight) (z := z) hz hz2
  have hfaces := Y.uncut_faces hf P hPs hP hr hc L.boundary_subset hφ₁ hφc hc₀.2
    (fun b => (hcap b).1) L.faces he hb
  obtain ⟨S⟩ := hc.exists_stripPieces hr hφε hf he hb hG hins
  obtain ⟨F⟩ := exists_footSegments hf hr hc L P hF hPs hP hφ₁ hφc hc₀.2 hb he
    (fun b => (hpole b).1) hapart (fun b => (hcap b).1) hG S
  have hmarks := fun b => (hpole b).2.1
  have harc := hc.edgeArc_subset hf hr hφε he.mem ⟨hb.1, by linarith [hb.2]⟩
  obtain ⟨Tnew⟩ := (F.splice hf hF hPs hP hbulk hr hc hφ₁ hφc hc₀.2 hb he rfl hfaces
    (fun b => (hpole b).1) hmarks hapart harc).nonempty_newDrawing hbulk S.isEmpty_inner D
  set T := F.splice hf hF hPs hP hbulk hr hc hφ₁ hφc hc₀.2 hb he rfl hfaces
    (fun b => (hpole b).1) hmarks hapart harc with hT
  obtain ⟨hfrsX, hfitX⟩ := T.isFRS_splicedNetwork hM hΦd hΦ hO (fun i _ => hd i) Tnew
  have htransfer := F.figureOver_splice hf hF hPs hP hbulk hr hc hφ₁ hφc hc₀.2 hb he rfl hfaces
    (fun b => (hpole b).1) hmarks hapart harc (w := φ₁ / 100) ⟨by linarith, by linarith [hφε.2]⟩
    hT hM hΦd hΦ hO hd Tnew (fun b => (hpole b).2.2.1) (fun b => (hpole b).2.2.2.1)
    fun b => (hpole b).2.2.2.2
  have hcb : 3 * (3 * (8 * (φ₁ / 100) / 27) / 4) = φ₁ / 150 := by ring
  have hband : 4 * (φ₁ / 100) / (9 * (8 * (φ₁ / 100) / 27)) = φ₁ / 100 / (φ₁ / 150) := by
    field_simp
    ring
  refine ⟨φ₁ / 100, 8 * (φ₁ / 100) / 27, Γ, cX,
    T.splicedNetwork hM hΦd hΦ hO (fun i _ => hd i) Tnew,
    ⟨by positivity, by linarith, by linarith⟩,
    ⟨by positivity, by linarith [hφε.2], by linarith [hφε.2], by linarith, by linarith [hφε.2]⟩,
    ?_, ?_, ?_, ?_, hfrsX, fun W' j ρ δ' h => hfitX W' j ρ δ' h, ?_, fun i => ?_, ?_⟩
  · rw [hcb]
    exact hΓ
  · rw [hband]
    exact bandLines_subset_dom (by positivity) (by linarith [hφε.2]) (by linarith [hφε.2]) hdom
  · rw [hcb]
    exact hdom
  · exact fun p hp => apply_mem_band (by positivity) (by linarith) (by linarith [hφε.2]) hΓ hp
  · rw [hband]
    exact F.isShownOver hf hF hPs hP hbulk hr hc hφ₁ hφc hc₀.2 hb rfl hfaces
      (fun b => (hpole b).1) hmarks hapart harc hM hΦd hΦ hO (fun i _ => hd i) Tnew
      (fun p b => (hcap b).2 p) (by linarith) (fun β z hz hz2 => hins β z hz hz2) hΓ
      (by linarith) (by linarith) hdom
  · obtain ⟨q₀, hq₀, hev⟩ := hc.exists_line_rest hf hr hφε hF hPs hP
      (fun z hz hz2 => Y.bdryPt_notMem_strip hf L hc₀.2
        (fun b => ⟨(hpole b).1.1, (hpole b).1.2.1⟩) hapart i hz (hz2.trans hφc))
      (c₁ := 8 * (φ₁ / 100) / 27) ⟨by positivity, by linarith⟩
    exact ⟨q₀, hq₀, hev⟩
  · refine (Y.pushRead_rest_patch hf hPs hP (fun z hz => ?_) fun x hx q => ?_).symm.trans
      (congrArg _ htransfer.symm)
    all_goals refine hPs.symm ▸ fun h => ?_
    · obtain ⟨b, q, hq, e⟩ := mem_iUnion.1 h
      exact hz.2 (mem_iUnion.2 ⟨b, q, ⟨hq.1, by linarith [hq.2]⟩, e⟩)
    · obtain ⟨b, q', hq', e⟩ := mem_iUnion.1 h
      exact hx.2 q (mem_iUnion.2 ⟨b, q', ⟨hq'.1, by linarith [hq'.2]⟩, e⟩)

end Pieces

/-- **The networks.** -/
theorem exists_intervalNetworks (hθ : TensorCat.IsRibbon θ) (hf : IsIntervalCollar X f r₀ M N)
    (D : Double X) :
    ∃ (w c : ℝ) (Γ : ColumnChart X) (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (P : PlanarCurves edgeGraph)
      (cX : BoundaryCollar X.carrier) (NX : Network X) (g : X.carrier × ℝ → X.carrier × ℝ),
      (0 < c ∧ c < r₀ ∧ w < r₀ ∧ 27 * c / 8 ≤ w ∧ w ≤ 1 / 2) ∧
      (∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * (3 * c / 4) * (p.2 - 1 / 2)))) ∧
      (∀ e ∈ bandLines M.X N.X (4 * w / (9 * c)), e.1 ∈ Γ.dom) ∧
      (∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (3 * (3 * c / 4) * (p.2 - 1 / 2)) ^ 2 < 1 →
        |3 * (3 * c / 4) * (p.2 - 1 / 2)| < r₀ → p ∈ Γ.dom) ∧
      IsHandleRadius r ∧ (∀ b, IsLegCot b (q b)) ∧ (∀ p, X.bulkPt p ∉ f '' closedBand w) ∧
      (P.IsGood (edgeColouring (coaction A M.X) (coaction A N.X) (pairing A))
          (stripEnds M.X N.X) (stripEnds M.X N.X) ∧
        (∀ d, ∀ z ∈ unitSquare, fderiv ℝ (P.across d) z (0, 1) = 0) ∧
        ∀ T : Diagram (stripEnds M.X N.X) (stripEnds M.X N.X),
          T.shape = P.shape (edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)) →
          T.presentedVal hθ (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X) =
            (edgeDrawing (coaction A M.X) (coaction A N.X) (pairing A)).presentedVal hθ
              (isCentred_stripEnds M.X N.X) (isCentred_stripEnds M.X N.X)) ∧
      NX.IsFRS D ∧
      (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) j ρ δ,
        D.IsConnectingManifold W j → IsAdaptedTo D W j cX ρ δ → IsFitted D W j NX) ∧
      (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) j,
        D.IsConnectingManifold W j → ∃ j', D.IsConnectingManifold W j' ∧
          ∀ T : BordismFigure C W.carrier, readFigure j' T = pushRead g (readFigure j T)) ∧
      figureOver (f '' closedBand w)ᶜ (pushRead g (NX.strandFigure D.height, NX.couponFigure)) =
        figureOver (f '' closedBand w)ᶜ (NX.strandFigure D.height, NX.couponFigure) ∧
      IsShownOver (f '' closedBand w) (pushRead g (NX.strandFigure D.height, NX.couponFigure)) Γ
        ((⋃ i, curveLines (P.curve i) (Icc 0 1)
          ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).ribbon i)) ∪
          bandLines M.X N.X (4 * w / (9 * c)))
        (range fun d => ((fun z : unitSquare => P.square d z),
          Arrow.mk ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).coupon d))) ∧
      ∀ (U U' : C) (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U'),
        ∃ Y : IntervalCut X f r₀ M N U U' ψ ψ', ∀ D' : Double Y.sheet,
          (∀ x ∉ f '' chord, D'.height (Y.rest x) = D.height x) →
          (∀ Q : SheetPatch Y.sheet X, Q.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ →
            (∀ x ∉ f '' chord, Q.toPart (Y.rest x) = x) →
            (∀ b, Q.bulk (Y.bulkEquiv b) = b) → Q.Matches D' D) →
          ∃ (cY : BoundaryCollar Y.sheet.carrier) (ν : ℝ) (NY : Network Y.sheet),
            0 < ν ∧
            (∀ b, ∃ z, ∀ u ∈ Icc (0 : ℝ) (1 / 4),
              cY.point u z = Y.cap b (0, side b * (1 - ν * u))) ∧
            (∀ i, ∃ q₀, cX.point 0 q₀ = X.bdryPt i ∧ ∀ᶠ z in 𝓝 q₀, ∃ z',
              ∀ u ∈ Icc (0 : ℝ) (1 / 2), cX.point u z ∉ f '' closedBand c ∧
                cY.point u z' = Y.rest (cX.point u z) ∧
                  D'.height (Y.rest (cX.point u z)) = D.height (cX.point u z)) ∧
            NY.IsFRS D' ∧
            (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface) j ρ δ,
              D'.IsConnectingManifold W j → IsAdaptedTo D' W j cY ρ δ → IsFitted D' W j NY) ∧
            (∀ b, IsShownOver (Y.capRegion w b) (NY.strandFigure D'.height, NY.couponFigure)
              (Y.cap b ∘ capPlanePoint b)
              {e ∈ sideLines r q 0 (pictureColours M.X N.X U U') b | e.1 ∈ capWindow w b}
              {((fun z : unitSquare => capSquare r b z),
                bif b then Arrow.mk ψ.1 else Arrow.mk ψ'.1)}) ∧
            figureOver (⋃ b, Y.capRegion w b)ᶜ (NY.strandFigure D'.height, NY.couponFigure) =
              pushRead (fun p : X.carrier × ℝ => (Y.rest p.1, p.2))
                (figureOver (f '' closedBand w)ᶜ (NX.strandFigure D.height, NX.couponFigure)) := by
  classical
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨r, hr⟩ := exists_handleRadius
  -- one cut sheet, with a double matched to that of the sheet
  obtain ⟨Y₀⟩ := nonempty_intervalCut hf (U := 𝟙_ C) (U' := 𝟙_ C)
    (0 : boundaryFields k M N (𝟙_ C)) (0 : boundaryFields k N M (𝟙_ C))
  obtain ⟨P₀, hPs, -, hP, hPb⟩ := Y₀.exists_restPatch hf
  obtain ⟨D₀, -, -, -, -, -, hM₀⟩ := Y₀.exists_matched_handleData hf θ
    (rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact) D P₀ hPs hP hPb
  obtain ⟨c₀, δ, κ, hc₀, hc₀ε, hδ, K, L, Φ, O, hΦd, hΦ, hcols, htw, hapart, hcap, hpole⟩ :=
    Y₀.exists_cutLayout hf hr.toIsLineRadius D₀
  have hdraw : ∀ i, ∃ g ν, (L.piece i).part.IsDrawn D₀ Φ O g ν := fun i =>
    (L.piece i).part.exists_isDrawn
      (fun p d hd => hcols i p ((L.piece i).bulk_at p d (Or.inl hd))) (htw i)
  choose g₀ ν₀ hd using hdraw
  choose W Pc hWc hW hcut hkind hplaque hcore himage site hplaced using hpole
  -- what is known at the two poles
  have hsub0 : ∀ {a : ℝ}, 0 ≤ a → ∀ b, Y₀.capRegion 0 b ⊆ Y₀.capRegion a b := fun ha b =>
    image_mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩
  have hpole := fun b => K.pole_site hδ.1 L (hW b) (hcut b) (hkind b) (hplaque b) (hcore b)
    (hplaced b)
  obtain ⟨w, c, Γ, cX, NX, ⟨hw, hwδ, hwc⟩, hpar, hΓ, hdomB, hdom, hsq, hfrsX, hfitX, hshownX,
    hline, htransfer⟩ := K.exists_uncutSide L hf hr.toIsLineRadius hδ hPs hP hPb hM₀ ⟨hc₀, hc₀ε⟩
      hΦd hΦ hd hpole hapart fun b => ⟨(hcap b).1, fun p => ((hcap b).2 p).2⟩
  obtain ⟨g, P, hmove, hval, hturn⟩ := exists_edgePictureTurned hθ D Γ
  choose q hq hlegEnd hqK using fun b => (K.band b).exists_legCot
  refine ⟨w, c, Γ, r, q, P, cX, NX, g, hpar, hΓ, hdomB, hdom, hr, hq, fun p hp => ?_,
    hval _ _ _, hfrsX, fun W' j ρ δ' _ h => hfitX W' j ρ δ' h, hmove, (hturn _ hsq _).1,
    (hturn _ hsq _).2 _ _ _ _ hdomB hshownX, fun U U' ψ ψ' => ⟨Y₀.recolour ψ ψ',
      fun D' hh hM => ?_⟩⟩
  · obtain ⟨z, hz, e⟩ := hp
    obtain ⟨b, hb'⟩ := mem_iUnion.1 ((Y₀.rest_mem_capRegion_iff ⟨hc₀.le, hc₀ε⟩
      (hf.bulk_notMem p)).2 ⟨z, ⟨hz.1, hz.2.trans (by linarith)⟩, e⟩)
    exact ((hcap b).2 (Y₀.bulkEquiv p)).1 ((Y₀.bulk_old p).1 ▸ hb')
  obtain ⟨NY, hfrsY, hfitY, hshownY, hoff⟩ := K.exists_cutSide L hf hPs hP hPb hM₀
    hr.toIsLineRadius hδ hΦd hΦ hd (fun b => ⟨(hcap b).1, fun p => ((hcap b).2 p).2⟩)
    (fun b => ⟨W b, Pc b, hkind b, hplaque b, hcore b, site b, hplaced b⟩) hw hwδ hwc hq
    (fun b t ht => (hqK b t ht).1) ψ ψ' D' hh hM
  refine ⟨K.collar, 1 - r (π / 2), NY, by linarith [(hr.mem (π / 2)).2],
    fun b => K.exists_pole_line hδ.1 b, fun i => ?_, hfrsY,
    fun W' j ρ δ' _ h => hfitY W' j ρ δ' h, hshownY, hoff.trans htransfer⟩
  obtain ⟨q₀, hq₀, hev⟩ := hline i
  refine ⟨q₀, hq₀, hev.mono fun z ⟨z', hz'⟩ => ⟨z', fun u hu => ?_⟩⟩
  obtain ⟨hoff', hpoint⟩ := hz' u hu
  refine ⟨hoff', hpoint, hh _ fun hx => hoff' ?_⟩
  obtain ⟨p, ⟨hp1, hp2⟩, e⟩ := hx
  exact ⟨p, ⟨hp1, by rw [hp2, abs_zero]; exact hpar.1.le⟩, e⟩

end DefectTQFT.FRS

end
