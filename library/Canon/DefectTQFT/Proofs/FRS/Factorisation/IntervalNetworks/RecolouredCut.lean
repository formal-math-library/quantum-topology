/-
Networks of a cut sheet as networks of the cut sheet with other labels at the two new insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Recoloured
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapDrawing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleCurves
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.RestPatch

/-!
# Networks at any labels of the new insertions

A network of a sheet cut along an interval, in a double which matches one of the uncut sheet,
gives a network of the cut sheet with any other labels at its two new insertions: it is made by
the prescription in every double of that sheet which matches, is fitted to every connecting
manifold adapted along the same collar, and shows the same figure off the two half-discs.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_pole_line`: the line of the collar over a pole.
* `DefectTQFT.FRS.IntervalCut.colour_pole`, `IntervalCut.recolourRibbon_pole`: the new labels.
* `DefectTQFT.FRS.Layout.drawnNetwork_vertical_mem`, `IntervalCut.CapCollar.drawnNetwork_pole`:
  where the drawn network of a cut layout has its columns and what it has at a pole.
* `DefectTQFT.FRS.IntervalCut.exists_recolouredNetwork`: the networks at any labels.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' V V' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'}

/-- The columns of a drawn network are over the images of the charts. -/
theorem Layout.drawnNetwork_vertical_mem {c : BoundaryCollar X.carrier} (L : Layout c)
    {D : Double X} {Φ : X.Bulk → ℝ × ℝ → X.carrier} {O : X.Bulk → Set (ℝ × ℝ)}
    {g : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (g i) (ν i)) {p : X.Bulk} {above : Bool}
    {r : Fin L.network.graph.ribbons} (hv : L.network.IsVertical p above r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ((L.drawnNetwork hΦd h).strand r s).1 ∈ Φ p '' O p :=
  (L.column_drawn h hv).1.mem s hs

namespace IntervalCut

omit [RightRigidCategory C] in
/-- Near the boundary the line of the collar over a pole is the radius through the pole. -/
theorem CapCollar.exists_pole_line {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ}
    (K : Y.CapCollar r δ κ) (hδ : 0 < δ) (b : Bool) :
    ∃ z, ∀ u ∈ Icc (0 : ℝ) (1 / 4),
      K.collar.point u z = Y.cap b (0, side b * (1 - (1 - r (π / 2)) * u)) := by
  refine ⟨K.bottom b (π / 2), fun u hu => ?_⟩
  rw [K.point_eq b u ⟨hu.1, by linarith [hu.2]⟩ (π / 2)
    (half_turn_subset hδ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (Or.inr (Or.inr rfl)), (K.band b).angle_shallow u hu.2,
    (K.band b).radius_band u ⟨hu.1, by linarith [hu.2]⟩]
  refine congrArg _ (Prod.ext ?_ ?_) <;> simp [capPolar, mul_comm]

/-- **The drawn network of a cut layout at a pole**: the leg is the line of the collar, inside the
half-disc, and the coupon is the rectangle of the field. -/
theorem CapCollar.drawnNetwork_pole {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ}
    (K : Y.CapCollar r δ κ) (hδ : 0 < δ) (L : Layout K.collar) {b : Bool} {R : Set Y.sheet.carrier}
    {n : ℕ} {W : Net.Disc Y.sheet.carrier} {θ : Fin n → ℝ → ℝ}
    {P : Piece K.collar L.carrier R ∅ (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b))) W θ}
    (hplaque : ∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b)
    (hcore : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2)))
    {i : L.Site} (hi : L.placed i =
      ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)), R, ∅, n, W, θ, P⟩)
    {D : Double Y.sheet} {Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier}
    {O : Y.sheet.Bulk → Set (ℝ × ℝ)}
    {g : ∀ i, (L.piece i).part.Inner → ℝ → Y.sheet.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (g i) (ν i)) :
    (∀ ρ, L.network.IsBoundaryLeg (Y.bdryEquiv (Sum.inr b)) ρ → ∀ s ∈ Icc (0 : ℝ) 1,
      (L.drawnNetwork hΦd h).strand ρ s =
          (K.collar.point (s * legTime b) (K.bottom b (π / 2)), (0 : ℝ)) ∧
        ((L.drawnNetwork hΦd h).strand ρ s).1 ∈ Y.capRegion 0 b) ∧
      ∀ d, L.network.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b)) →
        (L.drawnNetwork hΦd h).plaque d = Y.capDraw b ∘ poleSquare b := by
  have key : ∀ {Q : PlacedPiece K.collar},
      Q = ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)), R, ∅, n, W, θ, P⟩ →
      Q.2.1 = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧
      (∀ d, Q.2.2.2.2.2.2.2.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
      ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        Q.2.2.2.2.2.2.2.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2)) := by
    rintro _ rfl
    exact ⟨rfl, hplaque, hcore⟩
  obtain ⟨hpt, hpl, hco⟩ := key hi
  have hsite : ∀ j d, (L.piece j).part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b)) →
      j = i := fun j d hd =>
    L.injective_point (((L.piece j).boundaryField_at _ d hd).symm.trans hpt.symm)
  refine ⟨fun ρ hρ s hs => ?_, fun d hd => ?_⟩
  · obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective ρ
    obtain ⟨j, e, rfl, he⟩ := (L.isBoundaryLeg_iff _ x).1 hρ
    obtain ⟨d, hd, -⟩ := id he
    obtain rfl := hsite j d hd
    have hmem := L.drawnNetwork_strand_inl hΦd h j e
    rw [(h j).planar e he.not_isVertical] at hmem
    have e₁ : (L.drawnNetwork hΦd h).strand (L.ribbon (.inl ⟨j, e⟩)) s =
        (K.collar.point (s * legTime b) (K.bottom b (π / 2)), (0 : ℝ)) :=
      (congrFun hmem s).trans (congrArg (fun y => (y, (0 : ℝ))) (hco e s hs))
    refine ⟨e₁, ?_⟩
    show ((L.drawnNetwork hΦd h).strand (L.ribbon (.inl ⟨j, e⟩)) s).1 ∈ _
    rw [e₁]
    exact K.point_mem_capRegion hδ b
      ⟨(CapBand.mul_legTime_mem (b := b) hs).2.1,
        (CapBand.mul_legTime_mem (b := b) hs).2.2.trans (by norm_num)⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · obtain ⟨j, d, rfl⟩ := L.exists_coupon d
    rw [L.kind_coupon] at hd
    obtain rfl := hsite j d hd
    exact (L.plaque_coupon j d).trans (hpl d)

variable (Y : IntervalCut X f ε M N U U' ψ ψ') (χ : boundaryFields k M N V)
  (χ' : boundaryFields k N M V')

omit [RightRigidCategory C] in
/-- The objects at the poles. -/
theorem newColour_pole (b : Bool) :
    Y.newColour V V' (Y.bdryEquiv.symm (Y.bdryEquiv (Sum.inr b))) = bif b then V else V' := by
  rw [Y.bdryEquiv.symm_apply_apply]
  cases b <;> rfl

variable {Y}

/-- The legs at the poles get the new objects. -/
theorem recolourRibbon_pole {N₀ : Network Y.sheet} {b : Bool} {r : Fin N₀.graph.ribbons}
    (h : N₀.IsBoundaryLeg (Y.bdryEquiv (Sum.inr b)) r) :
    N₀.recolourRibbon (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) r =
      bif b then V else V' := by
  rw [Network.recolourRibbon_leg _ h]
  exact Y.newColour_pole b

/-- The coupons at the poles get the new fields. -/
theorem colour_pole {N₀ : Network Y.sheet} {b : Bool} {c : Fin N₀.graph.coupons}
    {a : Arrow C} (ha : a = ((N₀.kind c).recolour
      (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) (Y.sheetField χ χ')).morphism)
    (h : N₀.kind c = .boundaryField (Y.bdryEquiv (Sum.inr b))) :
    a = bif b then Arrow.mk χ.1 else Arrow.mk χ'.1 := by
  rw [ha, h]
  refine (Y.mk_sheetField χ χ' (.inr b)).trans ?_
  cases b <;> exact mk_castBoundaryField _ _ _ _

omit [RightRigidCategory C] in
/-- The kinds of the other coupons keep their morphisms. -/
theorem morphism_recolour_of_ne {κ : CouponKind Y.sheet}
    (h : ∀ b, κ ≠ .boundaryField (Y.bdryEquiv (Sum.inr b))) :
    (κ.recolour (fun q => Y.newColour V V' (Y.bdryEquiv.symm q))
      (Y.sheetField χ χ')).morphism = κ.morphism := by
  cases κ with
  | boundaryField q =>
    obtain ⟨q | b, rfl⟩ := Y.bdryEquiv.surjective q
    · exact Y.mk_sheetField χ χ' (.inl q)
    · exact absurd rfl (h b)
  | _ => rfl

/-- The ribbons which are no legs at the poles keep their objects. -/
theorem recolourRibbon_of_ne {N₀ : Network Y.sheet} (hN : N₀.IsAssembled)
    {r : Fin N₀.graph.ribbons} (h : ∀ b, ¬ N₀.IsBoundaryLeg (Y.bdryEquiv (Sum.inr b)) r) :
    N₀.recolourRibbon (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) r =
      N₀.colouring.ribbon r := by
  by_cases hq : ∃ q, N₀.IsBoundaryLeg q r
  · obtain ⟨q, hr⟩ := hq
    obtain ⟨q | b, rfl⟩ := Y.bdryEquiv.surjective q
    · rw [Network.recolourRibbon_leg _ hr]
      obtain ⟨c, hc, hget⟩ := id hr
      obtain ⟨bot, top, hl, hbot, -, -⟩ := hN.1 c
      rw [hc] at hbot
      rw [hl.1, List.getElem?_map] at hget
      obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 hget
      cases e
      have e₁ := congrArg (·[1]?) hbot
      simp only [List.getElem?_map, hr', Option.map_some, CouponKind.bottom,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e₁
      rw [e₁]
      exact congrArg (Y.newColour V V') (Y.bdryEquiv.symm_apply_apply _)
    · exact absurd hr (h b)
  · exact Network.recolourRibbon_of_not _ fun q hr => hq ⟨q, hr⟩

/-- **The figure off a part which holds the legs and coupons at the poles stays.** -/
theorem figureOver_recolour {N₀ : Network Y.sheet} (hN : N₀.IsAssembled) {S : Set Y.sheet.carrier}
    (hleg : ∀ b r, N₀.IsBoundaryLeg (Y.bdryEquiv (Sum.inr b)) r →
      ∀ s ∈ Icc (0 : ℝ) 1, (N₀.strand r s).1 ∈ S)
    (hfield : ∀ b c, N₀.kind c = .boundaryField (Y.bdryEquiv (Sum.inr b)) →
      MapsTo (N₀.plaque c) unitSquare S)
    {h h' : Y.sheet.carrier → ℝ} (hh : ∀ x ∉ S, h' x = h x)
    {colour : ∀ c, N₀.graph.baseColour
        (N₀.recolourRibbon (fun q => Y.newColour V V' (Y.bdryEquiv.symm q))) c false ⟶
      N₀.graph.baseColour
        (N₀.recolourRibbon (fun q => Y.newColour V V' (Y.bdryEquiv.symm q))) c true}
    (hcol : ∀ c, Arrow.mk (colour c) = ((N₀.kind c).recolour
      (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) (Y.sheetField χ χ')).morphism) :
    figureOver (X := (Y.recolour χ χ').sheet) Sᶜ
        ((N₀.recolour _ (Y.sheetField χ χ') colour).strandFigure h',
          (N₀.recolour _ (Y.sheetField χ χ') colour).couponFigure) =
      figureOver Sᶜ (N₀.strandFigure h, N₀.couponFigure) := by
  have hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N₀.strand r s).1 ∉ S →
      N₀.recolourRibbon (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) r =
        N₀.colouring.ribbon r := fun r s hs hS =>
    recolourRibbon_of_ne hN fun b hb => hS (hleg b r hb s hs)
  have hc : ∀ c, ∀ q ∈ unitSquare, N₀.plaque c q ∉ S →
      Arrow.mk (colour c) = Arrow.mk (N₀.colouring.coupon c) := fun c q hq hS => by
    obtain ⟨bot, top, -, -, -, hmor⟩ := hN.1 c
    rw [hcol c, morphism_recolour_of_ne χ χ' fun b hk => hS (hfield b c hk hq), hmor]
  have hq₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun x => ?_)
  · constructor
    · rintro ⟨⟨r, s, hs, hlt, a, ha, b, hb, c, rfl⟩, hz⟩
      refine ⟨⟨r, s, hs, (hh _ hz) ▸ hlt, a, ha, b, hb, c, ?_⟩, hz⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (hr r s hs hz))))
    · rintro ⟨⟨r, s, hs, hlt, a, ha, b, hb, c, rfl⟩, hz⟩
      refine ⟨⟨r, s, hs, (hh _ hz).symm ▸ hlt, a, ha, b, hb, c, ?_⟩, hz⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (hr r s hs hz).symm)))
  · constructor
    · rintro ⟨⟨c, hx, hsame⟩, hS⟩
      refine ⟨⟨c, ?_, hsame⟩, hS⟩
      obtain ⟨ρ, hρ, -, -⟩ := hsame
      have e := hS ⟨_, hq₀⟩
      rw [hρ ⟨_, hq₀⟩] at e
      exact hx.trans (hc c _ (ρ ⟨_, hq₀⟩).2 e)
    · rintro ⟨⟨c, hx, hsame⟩, hS⟩
      refine ⟨⟨c, ?_, hsame⟩, hS⟩
      obtain ⟨ρ, hρ, -, -⟩ := hsame
      have e := hS ⟨_, hq₀⟩
      rw [hρ ⟨_, hq₀⟩] at e
      exact hx.trans (hc c _ (ρ ⟨_, hq₀⟩).2 e).symm

variable (Y)

/-- **Networks at any labels**: from a network of the prescription in a matched double, in a
collar, with smooth framings, the columns starting vertically in the directions of the marks and
the turned legs vertically, and with its columns over the rest. -/
theorem exists_recolouredNetwork (hf : IsIntervalCollar X f ε M N) {D : Double X}
    {P : SheetPatch Y.sheet X} (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) (hPb : ∀ b, P.bulk (Y.bulkEquiv b) = b)
    {D₀ : Double Y.sheet} (hM₀ : P.Matches D₀ D) {c : BoundaryCollar Y.sheet.carrier}
    {N₀ : Network Y.sheet} (hN : N₀.IsFRS D₀) (hd : N₀.IsShiftedBoundary c.depth c.proj)
    (hsmooth : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N₀ r s)
    (hcolumn : ∀ p above r, N₀.IsVertical p above r → ∀ m ∈ D₀.surface.marks,
      D₀.incl m.pt = N₀.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (N₀.strand r s).1 = Y.sheet.bulkPt p ∧ ∃ β > (0 : ℝ), (N₀.framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D₀.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)))
    (hnegative : ∀ b r, N₀.IsBoundaryLeg b r →
      ¬ IsBoundaryPositive Y.sheet.orientation (Y.sheet.bdryPt b) (Y.sheet.bdryVec b) →
        ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N₀.framing r s).1 = 0)
    (hvert : ∀ p above r, N₀.IsVertical p above r →
      ∀ s ∈ Icc (0 : ℝ) 1, (N₀.strand r s).1 ∉ ⋃ b, Y.capRegion 0 b) :
    ∃ NY : Network (Y.recolour χ χ').sheet, ∃ colour,
      NY = N₀.recolour _ (Y.sheetField χ χ') colour ∧
      (∀ e, Arrow.mk (colour e) = ((N₀.kind e).recolour
        (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) (Y.sheetField χ χ')).morphism) ∧
      ∀ D' : Double (Y.recolour χ χ').sheet,
        (∀ x ∉ f '' chord, D'.height ((Y.recolour χ χ').rest x) = D.height x) →
        (∀ Q : SheetPatch (Y.recolour χ χ').sheet X,
          Q.toPart.source = (⋃ b, (Y.recolour χ χ').capRegion 0 b)ᶜ →
          (∀ x ∉ f '' chord, Q.toPart ((Y.recolour χ χ').rest x) = x) →
          (∀ b, Q.bulk ((Y.recolour χ χ').bulkEquiv b) = b) → Q.Matches D' D) →
        NY.IsFRS D' ∧
        (∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface) j ρ δ,
          IsAdaptedTo D' W j c ρ δ → IsFitted D' W j NY) ∧
        ∀ S : Set Y.sheet.carrier, (⋃ b, Y.capRegion 0 b) ⊆ S →
          (∀ b r, N₀.IsBoundaryLeg (Y.bdryEquiv (Sum.inr b)) r →
            ∀ s ∈ Icc (0 : ℝ) 1, (N₀.strand r s).1 ∈ S) →
          (∀ b e, N₀.kind e = .boundaryField (Y.bdryEquiv (Sum.inr b)) →
            MapsTo (N₀.plaque e) unitSquare S) →
          figureOver (X := (Y.recolour χ χ').sheet) Sᶜ
              (NY.strandFigure D'.height, NY.couponFigure) =
            figureOver Sᶜ (N₀.strandFigure D₀.height, N₀.couponFigure) := by
  choose colour hcol using fun e => Network.exists_colour_recolour
    (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) (Y.sheetField χ χ') hN.1 e
  refine ⟨_, colour, rfl, hcol, fun D' hh' hM' => ?_⟩
  obtain ⟨Q, hQs, -, hQ, hQb⟩ := (Y.recolour χ χ').exists_restPatch hf
  have hM := hM' Q hQs hQ hQb
  -- over the rest the two doubles have one height
  have hrest : ∀ y ∉ ⋃ b, Y.capRegion 0 b, ∃ x ∉ f '' chord, Y.rest x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ : y ∈ Y.rest '' (f '' chord)ᶜ := (Y.image_rest_eq hf).symm ▸ hy
    exact ⟨x, hx, rfl⟩
  have hheight : ∀ y ∉ ⋃ b, Y.capRegion 0 b, D'.height y = D₀.height y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hrest y hy
    refine (hh' x hx).trans ?_
    rw [← hM₀.height _ (show Y.rest x ∈ P.toPart.source from hPs.symm ▸ hy), hP x hx]
  have hmark : ∀ p above r, N₀.IsVertical p above r → ∀ m' ∈ D'.surface.marks,
      D'.incl m'.pt = N₀.strand r 0 → ∃ m ∈ D₀.surface.marks, D₀.incl m.pt = N₀.strand r 0 ∧
        ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D₀.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)) =
          c • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m'.pt m'.vec :
            EuclideanSpace ℝ (Fin 2)) := by
    intro p above r hv m' hm' hpt
    obtain ⟨-, -, -, Φ, O, -, hΦ⟩ := hN.2.1
    obtain ⟨-, -, -, -, -, -, hp0, -, -, hcolumns⟩ := hΦ p
    obtain ⟨g, -, hg0, -, hproj, hsnd, -, -⟩ := hcolumns above r hv
    have hstart : (N₀.strand r 0).1 = Y.sheet.bulkPt p := by
      rw [hproj 0 (left_mem_Icc.2 zero_le_one), hg0, mul_zero, hp0]
    obtain ⟨q, rfl⟩ := Y.bulkEquiv.surjective p
    set σ : ℝ := if above then 1 else -1
    have hy : Y.sheet.bulkPt (Y.bulkEquiv q) ∈ P.toPart.source := P.bulk_source _
    have hxq : P.toPart (Y.sheet.bulkPt (Y.bulkEquiv q)) = X.bulkPt q := by
      rw [← P.bulk_pt, hPb]
    obtain ⟨mX, hmX, hXpt, -⟩ := D.marks_bulk q above
    have hXfst : (D.incl mX.pt).1 = X.bulkPt q := congrArg Prod.fst hXpt
    obtain ⟨m, hm, hmpt, a, ha, hvec⟩ :=
      hM₀.marks (Y.bulkEquiv q) mX hmX (by rw [hPb]; exact hXfst)
    obtain ⟨m'', hm'', hmpt', a', ha', hvec'⟩ :=
      hM.marks (Y.bulkEquiv q) mX hmX (hXfst.trans (congrArg X.bulkPt (hQb q)).symm)
    have hst : N₀.strand r 0 = (Y.sheet.bulkPt (Y.bulkEquiv q), (D.incl mX.pt).2) := by
      refine Prod.ext hstart (hsnd.trans ?_)
      rw [congrArg Prod.snd hXpt, ← hM₀.height _ hy, hxq]
    obtain rfl : m' = m'' := D'.surface.injOn_pt hm' hm''
      (D'.injective_incl ((hpt.trans hst).trans hmpt'.symm))
    refine ⟨m, hm, hmpt.trans hst.symm, a' / a, div_pos ha' ha, (P.bijective_deriv hy).1 ?_⟩
    have hd : mfderiv (𝓡∂ 2) (𝓡∂ 2) Q.toPart (Y.sheet.bulkPt (Y.bulkEquiv q)) =
        P.deriv (Y.sheet.bulkPt (Y.bulkEquiv q)) := by
      refine Filter.EventuallyEq.mfderiv_eq (Filter.eventually_of_mem
        (P.toPart.open_source.mem_nhds hy) fun y hy' => ?_)
      have hy'' : y ∈ (⋃ b, Y.capRegion 0 b)ᶜ := hPs ▸ hy'
      obtain ⟨x, hx, rfl⟩ := hrest y hy''
      exact (hQ x hx).trans (hP x hx).symm
    have key := hvec.symm.trans (hvec'.trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        a' • L (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m'.pt m'.vec)) hd))
    refine Eq.trans ?_ (map_smul _ _ _).symm
    rw [div_eq_inv_mul, mul_smul, ← key]
    exact (inv_smul_smul₀ ha.ne' _).symm
  have hFRS := N₀.isFRS_recolour _ (Y.sheetField χ χ') colour (D' := D') hN
    (fun p above r hv s hs => hheight _ (hvert p above r hv s hs)) hcol
  refine ⟨hFRS, fun W j ρ δ hW => isFitted_of_isAdaptedTo hW hFRS
      (N₀.isShiftedBoundary_recolour _ _ colour hd)
      (fun r s hs => (N₀.hasSmoothFramingAt_recolour_iff _ _ colour r s).2 (hsmooth r s hs))
      (N₀.column_recolour _ _ colour hcolumn hmark) fun b r hr => hnegative b r
        ((N₀.isBoundaryLeg_recolour_iff _ _ colour b r).1 hr),
    fun S hS hleg hfield => ?_⟩
  exact figureOver_recolour χ χ' hN.1 hleg hfield
    (fun y hy => hheight y fun h => hy (hS h)) hcol

end IntervalCut

end DefectTQFT.FRS

end
