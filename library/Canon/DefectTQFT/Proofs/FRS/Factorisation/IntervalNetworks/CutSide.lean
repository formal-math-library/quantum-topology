/-
The networks of the cut sheets, at all labels of the new insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.CapShown
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing

/-!
# The side of the cut sheets

One drawn layout of a cut sheet, in a double which matches one of the uncut sheet, serves the cut
sheets with any labels at the new insertions: in every matching double of such a sheet it gives a
network of the prescription, fitted in its collar, which in the thin windows at the half-discs
shows the pictures of the caps and off them the figure of the drawn layout.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_cutSide`: the networks.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' V V' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'}

namespace IntervalCut.CapCollar

variable {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)
  (L : Layout K.collar) {c₀ w : ℝ}

/-- **The networks of the cut sheets.** -/
theorem exists_cutSide (hf : IsIntervalCollar X f ε M N) {D : Double X}
    {P : SheetPatch Y.sheet X} (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) (hPb : ∀ b, P.bulk (Y.bulkEquiv b) = b)
    {D₀ : Double Y.sheet} (hM₀ : P.Matches D₀ D) (hr : IsLineRadius r) (hδ : δ ∈ Ioo 0 ε)
    {Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier} {O : Y.sheet.Bulk → Set (ℝ × ℝ)}
    {g : ∀ i, (L.piece i).part.Inner → ℝ → Y.sheet.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (hΦ : ∀ p, IsFieldChart p (Φ p) (O p))
    (h : ∀ i, (L.piece i).part.IsDrawn D₀ Φ O (g i) (ν i))
    (hcap : ∀ b, L.carrier ∩ Y.capRegion c₀ b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier ∧
      ∀ p, Disjoint (Φ p '' O p) (Y.capRegion c₀ b))
    (hpole : ∀ b, ∃ (W : Net.Disc Y.sheet.carrier)
      (P : Piece K.collar L.carrier (Y.capRegion c₀ b) ∅
        (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b))) W Net.lineAngles),
      (∀ d, P.part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b))) ∧
      (∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2))) ∧
      ∃ i, L.placed i = ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)),
        Y.capRegion c₀ b, ∅, 2, W, Net.lineAngles, P⟩)
    (hw : 0 < w) (hwδ : 100 * w ≤ δ) (hwc : 25 / 4 * w ≤ c₀)
    {q : Bool → ℝ → ℝ} (hqc : ∀ b, IsLegCot b (q b))
    (hq : ∀ b, ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q b t) = (K.band b).angle t (π / 2))
    (χ : boundaryFields k M N V) (χ' : boundaryFields k N M V')
    (D' : Double (Y.recolour χ χ').sheet)
    (hh : ∀ x ∉ f '' chord, D'.height ((Y.recolour χ χ').rest x) = D.height x)
    (hM : ∀ Q : SheetPatch (Y.recolour χ χ').sheet X,
      Q.toPart.source = (⋃ b, (Y.recolour χ χ').capRegion 0 b)ᶜ →
      (∀ x ∉ f '' chord, Q.toPart ((Y.recolour χ χ').rest x) = x) →
      (∀ b, Q.bulk ((Y.recolour χ χ').bulkEquiv b) = b) → Q.Matches D' D) :
    ∃ NY : Network (Y.recolour χ χ').sheet, NY.IsFRS D' ∧
      (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface) j ρ δ,
        IsAdaptedTo D' W j K.collar ρ δ → IsFitted D' W j NY) ∧
      (∀ b, IsShownOver ((Y.recolour χ χ').capRegion w b)
        (NY.strandFigure D'.height, NY.couponFigure) ((Y.recolour χ χ').cap b ∘ capPlanePoint b)
        {e ∈ sideLines r q 0 (pictureColours M.X N.X V V') b | e.1 ∈ capWindow w b}
        {((fun z : unitSquare => capSquare r b z), bif b then Arrow.mk χ.1 else Arrow.mk χ'.1)}) ∧
      figureOver (X := (Y.recolour χ χ').sheet) (⋃ b, Y.capRegion w b)ᶜ
          (NY.strandFigure D'.height, NY.couponFigure) =
        figureOver (⋃ b, Y.capRegion w b)ᶜ ((L.drawnNetwork hΦd h).strandFigure D₀.height,
          (L.drawnNetwork hΦd h).couponFigure) := by
  obtain ⟨hN, hd, hsmooth, hcolumn, hneg⟩ := L.isFRS_drawnNetwork hΦd h hΦ
  have hsub : ∀ b, ∀ a ≥ (0 : ℝ), Y.capRegion 0 b ⊆ Y.capRegion a b := fun b a ha =>
    image_mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩
  have hvert : ∀ p above r, (L.drawnNetwork hΦd h).IsVertical p above r → ∀ s ∈ Icc (0 : ℝ) 1,
      ((L.drawnNetwork hΦd h).strand r s).1 ∉ ⋃ b, Y.capRegion 0 b := fun p above r hv s hs hm => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 ((hcap b).2 p) (L.drawnNetwork_vertical_mem hΦd h hv hs)
      (hsub b c₀ (by linarith) hb)
  obtain ⟨NY, colour, rfl, hcol, hY⟩ := Y.exists_recolouredNetwork χ χ' hf hPs hP hPb hM₀ hN hd
    hsmooth hcolumn hneg hvert
  obtain ⟨hFRS, hfit, hoff⟩ := hY D' hh hM
  refine ⟨_, hFRS, hfit, fun b => K.isShownOver_recolour L hf hr hδ hΦd h hcap hpole hw hwδ hwc
    hqc hq χ χ' hcol D' b, hoff _ (iUnion_mono fun b => hsub b w hw.le) ?_ ?_⟩
  all_goals intro b
  · obtain ⟨W, P', -, hplaque, hcore, i, hi⟩ := hpole b
    intro r hr s hs
    exact mem_iUnion.2 ⟨b, hsub b w hw.le
      ((K.drawnNetwork_pole hδ.1 L hplaque hcore hi hΦd h).1 r hr s hs).2⟩
  · obtain ⟨W, P', -, hplaque, hcore, i, hi⟩ := hpole b
    intro e he z hz
    obtain ⟨h1, h2⟩ := poleSquare_inside b hz
    rw [(K.drawnNetwork_pole hδ.1 L hplaque hcore hi hΦd h).2 e he]
    exact mem_iUnion.2 ⟨b, _, ⟨h1.le, by linarith⟩, rfl⟩

end IntervalCut.CapCollar

end DefectTQFT.FRS

end
