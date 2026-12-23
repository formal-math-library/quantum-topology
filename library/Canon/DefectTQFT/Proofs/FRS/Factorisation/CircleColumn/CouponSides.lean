/-
The sides of the coupons and of what is absorbed, against the tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Outside
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.OutsideTube

/-!
# The sides of the coupons against the tube

The tube of radius one about the new core lies over the band `|a| ≤ 9/25`, which meets no old
coupon and not the edge.  So every coupon of the folded figure of the cut sheet is wholly
inside or wholly outside this tube, and the short collar over the centres of the caps is inside.

## Main results

* `DefectTQFT.FRS.BandLayout.mem_bandSet_of_carry_mem_tubeBall`: what the tube lies over.
* `DefectTQFT.FRS.BandLayout.foldGlue_notMem_tubeBall_of_notMem_bandSet`: what is off the band.
* `DefectTQFT.FRS.BandLayout.foldGlue_notMem_tubeBall_of_outer`: the coupons outside.
* `DefectTQFT.FRS.figure_coupons_inside_or_outside`: the sides.
-/

open CategoryTheory DGGPR RibbonGraphB Set Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace BandLayout

variable (B : BandLayout hf D)

omit [RightRigidCategory C] in
/-- A point carried into the tube of radius one lies over the band `|a| ≤ 9/25`. -/
theorem mem_bandSet_of_carry_mem_tubeBall
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {Sg : RT.TubeSurgery W τ}
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p) (hw : B.width ≤ ε) {u : W.carrier}
    (hoff : u ∉ Canon.coreCircle τ) (hu : Sg.carry u ∈ tubeBall Sg 1) :
    (e u).1 ∈ bandSet f B.width (9 / 25) := by
  have hinj : Function.Injective τ := fun p q hpq => circlePoint_injective
    (hf.narrow B.width_pos hw) (((hτ p).symm.trans (congrArg e hpq)).trans (hτ q))
  obtain ⟨⟨c, v⟩, hv, hp⟩ := exists_eq_tube_of_carry_mem_tubeBall hinj hoff hu
  obtain rfl : τ (c, v) = u := hp
  rw [← CircleColumn.regionPoint_tubePoint hτ]
  set s := v.re / (2 * √(1 + ‖v‖ ^ 2)) with hs
  have hd : 0 < 2 * √(1 + ‖v‖ ^ 2) := mul_pos two_pos (Real.sqrt_pos.2 (by positivity))
  have hs' : |s| ≤ 9 / 25 := by
    have h1 : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
    have h2 : 25 / 18 * ‖v‖ ≤ √(1 + ‖v‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg v, show ‖v‖ ≤ 1 from hv])
    rw [hs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    linarith
  have h := bandMap_mem_bandSet f B.width (q := ((c : ℂ).arg, s)) (s := 9 / 25) hs'
  rwa [bandMap, show annulusPoint (c : ℂ).arg (B.width / 2 * s) =
    CircleFold.latitude c (B.width / 2 * s) by
      rw [← Circle.exp_arg c, CircleFold.latitude, annulusPoint, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp,
        Circle.exp_arg]] at h

omit [RightRigidCategory C] in
/-- The edge avoids the band which the tube lies over. -/
theorem edge_image_notMem_bandSet {x : X.carrier} (hx : x ∈ B.edge.piece.part.image) :
    x ∉ bandSet f B.width (9 / 25) := fun hband => by
  have hmono : bandSet f B.width (9 / 25) ⊆ bandSet f B.width (13 / 16) :=
    image_mono fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
  rcases B.edge.piece.image_subset hx with ⟨u, hu, rfl⟩ | ⟨hd, -⟩
  · rw [B.push_eq_self_of_mem_band (hmono hband)] at hband
    obtain ⟨p, hp, rfl⟩ := B.edge.carrier_subset (B.edge.disc.openPart_subset_carrier hu)
    obtain ⟨p', hp', e'⟩ := hband
    obtain ⟨hl, hr⟩ := abs_le.1 hp.2
    obtain ⟨e'', -⟩ := B.eq_of_bandMap_eq (hp'.2.trans (by norm_num))
      (abs_le.2 ⟨by linarith, by linarith⟩) e'
    linarith [(abs_le.1 hp'.2).1, show p'.2 = p.2 from e'']
  · exact B.notMem_band_of_depth_lt hd (hmono hband)

/-- **The coupons outside avoid the band which the tube lies over.** -/
theorem outerCoupons_notMem_bandSet {w : (unitSquare → X.carrier × ℝ) × Arrow C}
    (hw : w ∈ B.outerCoupons) (q : unitSquare) :
    (w.1 q).1 ∉ bandSet f B.width (9 / 25) := by
  have hmono : bandSet f B.width (9 / 25) ⊆ bandSet f B.width (13 / 16) :=
    image_mono fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
  rcases hw with ⟨i, d, -, hs⟩ | ⟨d, -, hs⟩ <;>
    obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self q) <;>
    rw [← hq']
  · exact fun hband => B.image_notMem_band i ((B.layout.piece i).part.plaque_mem_image d q'.2)
      (hmono hband)
  · exact B.edge_image_notMem_bandSet (B.edge.piece.part.plaque_mem_image d q'.2)

omit [RightRigidCategory C] in
/-- **The fold takes what is outside, off the band, off the tube.** -/
theorem foldGlue_notMem_tubeBall_of_notMem_bandSet (Y : CircleCut X f ε i j i' j' φ φ')
    (hw : B.width ≤ ε) {D' : Double Y.sheet}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {e : W.carrier → X.carrier × ℝ} {e' : W'.carrier → Y.sheet.carrier × ℝ}
    {τ : Circle × ℂ → W.carrier} {Sg : RT.TubeSurgery W τ} (he : D.IsConnectingManifold W e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    {a : X.carrier × ℝ} (hx : a.1 ∈ B.outside) (hband : a.1 ∉ bandSet f B.width (9 / 25))
    (ht : a.2 ^ 2 ≤ D.height a.1) {z : W'.carrier}
    (hz : e' z = ((B.cutPart Y).toPart a.1, a.2)) :
    CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' z ∉ tubeBall Sg 1 := by
  obtain ⟨u, hu⟩ := CircleColumn.exists_eq_of_mem_region he (a := a) ht
  have hoff : u ∉ Canon.coreCircle τ := by
    rintro ⟨c, rfl⟩
    refine B.notMem_image_annulus_of_mem_outside (hu ▸ hx)
      ⟨_, CircleColumn.equator_subset_equatorialAnnulus (by linarith [B.width_pos])
        (CircleColumn.tubePoint_zero_mem_equator B.width c), ?_⟩
    rw [← CircleColumn.regionPoint_tubePoint hτ]
    rfl
  have hg : CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' z = Sg.carry u :=
    CircleColumn.foldGlue_eq_carry (Y := Y.narrow hf B.width_pos hw) (P := B.cutPart Y) he
      (hf.narrow B.width_pos hw) hh (fun x => by
        show (Y.restPart hf) x = _
        rw [Y.coe_restPart]
        rfl) (B.notMem_image_annulus_of_mem_outside (hu ▸ hx)) (by rw [hu]; exact hz)
  exact fun hin => hband (hu ▸ B.mem_bandSet_of_carry_mem_tubeBall hτ hw hoff (hg ▸ hin))

/-- **The fold takes the coupons outside off the tube.** -/
theorem foldGlue_notMem_tubeBall_of_outer (Y : CircleCut X f ε i j i' j' φ φ') (hw : B.width ≤ ε)
    {D' : Double Y.sheet}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {e : W.carrier → X.carrier × ℝ} {e' : W'.carrier → Y.sheet.carrier × ℝ}
    {τ : Circle × ℂ → W.carrier} {Sg : RT.TubeSurgery W τ} (he : D.IsConnectingManifold W e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    {w₀ : (unitSquare → X.carrier × ℝ) × Arrow C} (hw₀ : w₀ ∈ B.outerCoupons) {q : unitSquare}
    {z : W'.carrier} (hz : e' z = ((B.cutPart Y).toPart (w₀.1 q).1, (w₀.1 q).2)) :
    CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' z ∉ tubeBall Sg 1 := by
  obtain ⟨hx, ht⟩ := B.outerCoupons_mem hw₀ q
  refine B.foldGlue_notMem_tubeBall_of_notMem_bandSet Y hw he hτ hh hx
    (B.outerCoupons_notMem_bandSet hw₀ q) ?_ hz
  rw [ht, zero_pow two_ne_zero]
  exact D.isBoundaryDefining.nonneg _

end BandLayout

variable {B : BandLayout hf D} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (Y : CircleCut X f ε i j i' j' φ φ') {D' : Double Y.sheet}

/-- **Every coupon of the folded figure of a cut sheet is wholly inside or wholly outside the
tube, and what is absorbed over the centres of the caps is inside.** -/
theorem figure_coupons_inside_or_outside (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hw : B.width ≤ ε) (hP : (Y.sheetPart hf).toSheetPatch.Matches D D')
    {hc' : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F' : BandFill B (B.cutPart Y) hc')
    (T' : F'.splice.NewDrawing D')
    {M' : DecoratedCobordism DecoratedSurface.empty D'.surface}
    {e' : M'.toBordismB.carrier → Y.sheet.carrier × ℝ}
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (hMc' : (fun w => (e' ∘ w.1, w.2)) '' M'.graph.figure.2 = (F'.splice.splicedNetwork
      ((Y.sheetPart hf).matches_restrict _ _ _ _ hP) B.chart_apart B.isFieldChart
      (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T').couponFigure)
    (Sg : RT.TubeSurgery M.toBordismB τ)
    {d : ℝ} (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      e' (M'.toBordismB.outCollar (halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (P : ArcPairs D'.surface)
    (hcentre : ∀ y ∈ P.centres, ∃ b, ∃ p ∈ hemisphere b,
      (D'.incl y).1 = Y.cap b p ∧ p = pole b) :
    let g' := CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e'
    (∀ w ∈ (BordismFigure.map g' M'.graph.figure).2,
      (∀ q, w.1 q ∈ tubeBall Sg 1) ∨ ∀ q, w.1 q ∉ tubeBall Sg 1) ∧
    ∀ p : EuclideanHalfSpace 1 × D'.surface.surface.carrier,
      halfLineCoord p.1 ≤ d → p.2 ∈ P.centres →
        g' (M'.toBordismB.outCollar p) ∈ tubeBall Sg 1 := by
  intro g'
  have hfw := hf.narrow B.width_pos hw
  have hPY := (Y.sheetPart hf).matches_restrict B.outside B.isOpen_outside
    B.boundary_subset_outside B.bulkPt_mem_outside hP
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w', hw', rfl⟩
    rcases F'.couponFigure_cases h hPY (B.chart_mapsTo_cutPart Y) T'
      (hMc'.subset (mem_image_of_mem _ hw')) with ⟨w₀, hw₀, hmove⟩ | hall
    · exact Or.inr fun q => B.foldGlue_notMem_tubeBall_of_outer Y hw he hτ hh hw₀
        (congrFun (congrArg Prod.fst hmove) q).symm
    · exact Or.inl fun q => B.foldGlue_mem_tubeBall_of_notMem_target Y hw he hτ (hall q).1
        (hall q).2
  · rintro ⟨x, y⟩ hx hy
    obtain ⟨b, p, -, hpy, rfl⟩ := hcentre y hy
    have hev := hv (halfLineCoord x) ⟨halfLineCoord_nonneg x, hx⟩ y ⟨b, _, ⟨by
      cases b <;> simp [pole, roundSphere], by cases b <;> simp [pole]⟩, hpy⟩
    rw [show halfLineMk (halfLineCoord x) = x from halfLine_ext
      (by rw [halfLineCoord_mk, max_eq_left (halfLineCoord_nonneg x)])] at hev
    show CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' _ ∈ tubeBall Sg 1
    have hp : pole b ∈ sphereCap B.width b := ⟨by cases b <;> simp [pole, roundSphere], by
      cases b <;> simp [pole, side] <;> linarith [B.width_pos]⟩
    have hz : (e' (M'.toBordismB.outCollar (x, y))).1 =
        (Y.narrow hf B.width_pos hw).cap b (pole b) := by
      rw [hev]
      exact hpy
    rw [CircleColumn.foldGlue_of_cap (Y := Y.narrow hf B.width_pos hw) (eY := e') hp hz,
      CircleColumn.columnMap, if_pos rfl, newTube_mem_tubeBall_iff]
    simp

end DefectTQFT.FRS

end
