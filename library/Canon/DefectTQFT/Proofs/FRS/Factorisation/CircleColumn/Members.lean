/-
The fillings of a sheet and of finitely many cuts of it about the new core of one surgery.
-/
import Canon.DGGPR.Proofs.Operations.Gluing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapCoupons
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapStrands
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CouponSides
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Glued
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleFamily
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.OutsideTube
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PictureStretch
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingInside
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTubeAxis
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluedValues
import Canon.DefectTQFT.Proofs.FRS.Factorisation.HandleData.MatchedCircle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Exists

/-!
# One surgery for a sheet and finitely many cuts

The correlator of a sheet and the glued values of finitely many pairs of fields on the caps are
shown on one surgery along the tube over the circle.  Inside the tube of radius one about the new
core their figures are the pictures of the ring and of the two caps, outside they are one figure.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.gluedFigure_eq`: the figure of one glued filling.
* `DefectTQFT.FRS.exists_circleMembers`: the surgery with all of them.
-/

open CategoryTheory MonoidalCategory MonObj BordismB DGGPR RibbonGraphB Set Filter Manifold Real
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A figure whose coupons lie on one side of a set is the union of its two parts. -/
theorem BordismFigure.part_sup_part_compl {C : Type u} [Category.{v} C] {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {T : BordismFigure C X}
    {K : Set X} (h : ∀ w ∈ T.2, (∀ q, w.1 q ∈ K) ∨ ∀ q, w.1 q ∉ K) :
    T.part K ⊔ T.part Kᶜ = T :=
  Prod.ext (Set.ext fun z => ⟨fun hz => hz.elim And.left And.left,
      fun hz => (em (z.1 ∈ K)).imp (fun hm => ⟨hz, hm⟩) fun hm => ⟨hz, hm⟩⟩)
    (Set.ext fun w => ⟨fun hw => hw.elim And.left And.left,
      fun hw => (h w hw).imp (fun hm => ⟨hw, hm⟩) fun hm => ⟨hw, hm⟩⟩)

section Member

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {B : BandLayout hf D} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (Y : CircleCut X f ε i j i' j' φ φ') {D' : Double Y.sheet}

/-- The centres of the caps lie over the poles. -/
theorem CircleCut.IsFoldedData.exists_pole {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
    {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue) {y : D'.surface.surface.carrier}
    (hy : y ∈ P.centres) : ∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p ∧ p = pole b := by
  obtain ⟨hnum, hcap, -⟩ := hH
  obtain ⟨⟨n, b⟩, rfl⟩ := hy
  refine ⟨b, pole b, pole_mem_hemisphere b, ?_, rfl⟩
  obtain hn | hn : n = Fin.cast hnum.symm 0 ∨ n = Fin.cast hnum.symm 1 := by
    have := n.isLt
    rcases (show (n : ℕ) = 0 ∨ (n : ℕ) = 1 by omega) with h | h
    exacts [Or.inl (Fin.ext h), Or.inr (Fin.ext h)]
  all_goals subst hn
  · rw [(hcap b _ (pole_mem_hemisphere b)).1]
  · rw [(hcap b _ (pole_mem_hemisphere b)).2]
    simp [pole]

/-- **The figure of one glued filling**: the picture in the tube and the common figure outside. -/
theorem gluedFigure_eq (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hw : B.width ≤ ε) (hP : (Y.sheetPart hf).toSheetPatch.Matches D D')
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source} (F : BandFill B B.outsidePart hc)
    (T : F.splice.NewDrawing D) (hplanar : ∀ n r, ∀ s ∈ Icc (0 : ℝ) 1, (T.curve n r s).2 = 0)
    {hc' : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F' : BandFill B (B.cutPart Y) hc')
    (T' : F'.splice.NewDrawing D') {l s₀ : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32)
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {eF : F'.Inner ≃ Bool × Fin 4} (hF : F'.IsCap l eF)
    (hcols : ∀ m, (eF m).2 = 0 → ∀ above r₀,
      (F'.piece m).part.IsVertical (Y.bulkEquiv (Sum.inr (eF m).1)) above r₀ →
      T'.curve (some m) r₀ = CircleColumn.columnLift D'.height
          (Y.capFrame l (eF m).1 ∘ CapPiece.fieldMap) above s₀ ∧
        T'.framing (some m) r₀ = CircleColumn.columnLiftFraming D'.height
          (Y.capFrame l (eF m).1 ∘ CapPiece.fieldMap) l above s₀)
    {M' : DecoratedCobordism DecoratedSurface.empty D'.surface}
    {e' : M'.toBordismB.carrier → Y.sheet.carrier × ℝ}
    (he' : D'.IsConnectingManifold M'.toBordismB e')
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (hM : HasFigureOf M e (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D)
      B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T))
    (hMc : (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = (F.splice.splicedNetwork
      (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart
      (fun s _ => h s) T).couponFigure)
    (hM' : HasFigureOf M' e'
      (F'.splice.splicedNetwork ((Y.sheetPart hf).matches_restrict _ _ _ _ hP)
        B.chart_apart B.isFieldChart (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T'))
    (hMc' : (fun w => (e' ∘ w.1, w.2)) '' M'.graph.figure.2 = (F'.splice.splicedNetwork
      ((Y.sheetPart hf).matches_restrict _ _ _ _ hP) B.chart_apart B.isFieldChart
      (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T').couponFigure)
    {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ} (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      e' (M'.toBordismB.outCollar (halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (Sg : RT.TubeSurgery M.toBordismB τ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hcore : ∀ w ∈ M.graph.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ))
    {s δ : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hsd : s ≤ d) (hs₀s : s₀ ∈ Ioo (1 - √(1 - s)) 1)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let g' := CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e'
    BordismFigure.map g' ({z ∈ M'.graph.figure.1 | z.1 ∉ M'.toBordismB.outCollar ''
          {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, M'.graph.figure.2) ⊔
        (∅, {w | ∃ n, w.2 = Arrow.mk (P.coupon n) ∧
          IsSameCoupon (P.absorbedSquare M' g' s δ n) w.1}) =
      BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
          (fieldPicture A φ.1 φ'.1 ((TensorCat.ribbonScalarDim k θ i)⁻¹ • e₁.inv) l s₀ s δ ⊔
            ((∅, {(lowerSquare s δ, Arrow.mk
              ((TensorCat.ribbonScalarDim k θ j)⁻¹ • e₂.inv))}) : Figure C)))
          (tubeBall Sg 1) ⊔
        (BordismFigure.map Sg.carry ({z ∈ M.graph.figure.1 |
          z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, M.graph.figure.2)).part
            (tubeBall Sg 1)ᶜ := by
  intro g'
  set Cut : BordismFigure C M'.toBordismB.carrier := ({z ∈ M'.graph.figure.1 | z.1 ∉
    M'.toBordismB.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, M'.graph.figure.2)
  set Sq : BordismFigure C Sg.manifold.carrier := (∅, {w | ∃ n, w.2 = Arrow.mk (P.coupon n) ∧
    IsSameCoupon (P.absorbedSquare M' g' s δ n) w.1})
  obtain ⟨hside, hcentre⟩ := figure_coupons_inside_or_outside h Y he hτ hw hP F' T' hh hMc' Sg
    hv P fun y hy => hH.exists_pole Y hy
  have hsq : ∀ w ∈ Sq.2, ∀ q, w.1 q ∈ tubeBall Sg 1 := by
    rintro w ⟨n, -, hs'⟩ q
    obtain ⟨q', hq'⟩ := hs'.range_eq.subset (mem_range_self q)
    rw [← show P.absorbedSquare M' g' s δ n q' = w.1 q from hq',
      CircleColumn.foldGlue_absorbedSquare (hf.narrow B.width_pos hw) he hτ
      (hH.narrow hf B.width_pos hw) hv n hs.1.le hsd (by linarith [hs.2])
      (Ioo_subset_Icc_self hδ),
      newTube_mem_tubeBall_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨⟨h1, h2⟩, -⟩ := q'.2
    constructor <;> nlinarith [hδ.1, hδ.2]
  have hG : ∀ w ∈ (BordismFigure.map g' Cut ⊔ Sq).2,
      (∀ q, w.1 q ∈ tubeBall Sg 1) ∨ ∀ q, w.1 q ∉ tubeBall Sg 1 := fun w hw' =>
    hw'.elim (hside w) fun h => Or.inl (hsq w h)
  refine (BordismFigure.part_sup_part_compl hG).symm.trans (congrArg₂ (· ⊔ ·) ?_ ?_)
  · refine Prod.ext ?_ ?_
    · show {z ∈ (BordismFigure.map g' Cut).1 ∪ ∅ | z.1 ∈ tubeBall Sg 1} = _
      rw [union_empty]
      exact capStrands_inside h Y he hτ hw hP F' T' hl hl' hF hcols he' hh hM' hH hv Sg hs hsd hs₀s
    · exact capCoupons_inside h Y he hτ hw hP F' T' hl hl' hF hh hMc' hH hv Sg hs hsd hδ
  · rw [← gluedFigure_outside h Y he hτ hw hP F T F' T' he' hh hM hM' hMc hMc' Sg hρ hcore hplanar
      fun n r s hs z hz => hF.foldGlue_mem_tubeBall T' hs₀ hl hl'
        (fun m h0 above r₀ hr => (hcols m h0 above r₀ hr).1) he hτ Sg hw n r hs hz]
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rcases hz with ⟨⟨z', hz', rfl⟩ | hz', ho⟩
        · exact ⟨⟨z', hz'.1, rfl⟩, ho⟩
        · exact hz'.elim
      · obtain ⟨⟨z', hz', rfl⟩, ho⟩ := hz
        exact ⟨Or.inl ⟨z', ⟨hz', fun ⟨p, ⟨hp, hpc⟩, hpz⟩ =>
          ho (show g' z'.1 ∈ tubeBall Sg 1 from hpz ▸ hcentre p (hp.le.trans hsd) hpc)⟩, rfl⟩, ho⟩
    · refine ⟨fun hw' => ⟨hw'.1.resolve_right fun h => ?_, hw'.2⟩,
        fun hw' => ⟨Or.inl hw'.1, hw'.2⟩⟩
      exact hw'.2 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ (hsq w h _)

end Member

section Main

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}

/-- M: one surgery shows the correlator of the sheet and the glued values of finitely many pairs
of fields: inside the tube of radius one the pictures, outside one figure. -/
theorem exists_circleMembers (hf : IsCircleCollar X f r) (Xd : Double X) {J : Type} [Finite J]
    {i j i' j' : J → C} (φ : ∀ m, bulkFields k A (i m) (j m))
    (φ' : ∀ m, bulkFields k A (i' m) (j' m)) (e₁ : ∀ m, i m ≅ (i' m)ᘁ) (e₂ : ∀ m, j m ≅ (j' m)ᘁ)
    {l s₀ : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 64000) (hs₀ : s₀ < 1) (hs₀' : (1 - s₀) ^ 2 ≤ 1 / 256) :
    ∃ (M : DecoratedCobordism DecoratedSurface.empty Xd.surface)
      (τ : Circle × ℂ → M.toBordismB.carrier) (Sg : RT.TubeSurgery M.toBordismB τ)
      (Out : BordismFigure C Sg.manifold.carrier),
      (M.weight = 0 ∧ IsCorrelator Z Xd (fillingVector Z.map Z.unit M)) ∧
      (Topology.IsOpenEmbedding τ ∧ IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ ∧
        (∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (τ q)) ∧
        (Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
            Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
            Xd.surface.toExtendedSurface.toOther.lagrangian =
            LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
          Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
            Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
            Xd.surface.toExtendedSurface.toOther.lagrangian =
            LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))) ∧
      ({z ∈ M.graph.figure.1 | z.1 ∈ τ '' (univ ×ˢ Metric.closedBall 0 l)} = piLine τ l A ∧
        (∀ w ∈ M.graph.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 l)) ∧
        Disjoint (τ '' (univ ×ˢ Metric.closedBall 0 l))
          (M.toBordismB.inEnd '' univ ∪ M.toBordismB.outEnd '' univ)) ∧
      ((∀ z ∈ Out.1, z.1 ∈ range Sg.newTube →
          ∃ b a, 1 < |a| ∧ z.1 = tubePlace Sg (capAngle b, a, 0)) ∧
        ∀ w ∈ Out.2, ∀ q, w.1 q ∈ range Sg.newTube →
          ∃ a b, |b| + 1 / 2 ≤ |a| ∧ w.1 q = tubePlace Sg (π, a, b)) ∧
      ((fun F : BordismFigure C Sg.manifold.carrier =>
        F.part (tubeBall Sg 1) =
          BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
            (({z ∈ (windowLoop false l 3 (⋃ i, apexInside i) A).1 ∪
                (windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) 3 ∪
                  Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
                (windowLine true 1 0 (Ici 0) A).1 | l < |z.1.2.1| ∨ z.1.2.2 ≠ 0},
              range (siteCoupon A false l 3)) : Figure C)) (tubeBall Sg 1) ∧
        F.part (tubeBall Sg 1)ᶜ = Out ∧
        ∀ w ∈ F.2, (∀ q, w.1 q ∈ tubeBall Sg 1) ∨ ∀ q, w.1 q ∉ tubeBall Sg 1)
        (BordismFigure.map Sg.carry
             ({z ∈ M.graph.figure.1 | z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 l)},
              M.graph.figure.2))) ∧
      ∀ m, ∃ s ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ ∈ Ioo (0 : ℝ) 1,
        ∃ Γ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
            (S' := Xd.surface) Sg.manifold,
          IsCircleValue Z Xd f r (e₁ m) (e₂ m) (φ m) (φ' m)
            (fillingVector Z.map Z.unit
              (⟨Sg.manifold, Γ, 0⟩ : DecoratedCobordism DecoratedSurface.empty Xd.surface)) ∧
          Γ.figure = BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
              (fieldPicture A (φ m).1 (φ' m).1
                  ((TensorCat.ribbonScalarDim k θ (i m))⁻¹ • (e₁ m).inv) l s₀ s δ ⊔
                ((∅, {(lowerSquare s δ, Arrow.mk
                  ((TensorCat.ribbonScalarDim k θ (j m))⁻¹ • (e₂ m).inv))}) : Figure C)))
              (tubeBall Sg 1) ⊔ Out := by
  classical
  obtain ⟨B⟩ := hf.nonempty_bandLayout Xd
  have hw : B.width ≤ r := by linarith [B.width_mul, B.width_pos]
  have hfw := hf.narrow B.width_pos hw
  let Y := fun m => (nonempty_circleCut hf (φ m) (φ' m)).some
  choose D' P glue hH hfold hh hP using fun m =>
    (Y m).exists_matched_handleData hf θ (e₁ m) (e₂ m) Xd
  have hs₀0 : (0 : ℝ) < s₀ ∧ 1 - s₀ ≤ 1 / 16 := by constructor <;> nlinarith
  obtain ⟨g, ν, h, hc, F, T, eF, hc', F', T', eF', hF, hplanar, hF', hN, hN', M, e, M', e', ρ, δ,
      ⟨hw0, he, hM, hMc⟩, hA, -, hm⟩ :=
    BandLayout.exists_circleFamily Y B hH hP hl (hl'.trans (by norm_num)) ⟨hs₀0.1, hs₀⟩
      (K := ∅) isClosed_empty (empty_subset _)
  obtain ⟨τ, hτ, hint, hfr⟩ := exists_circleTube hfw he
  obtain ⟨Sg⟩ := RT.exists_tubeSurgery M.toBordismB hfr hint
  set Φ := M.toBordismB.toOtherDiffeomorph
  have hΦ : τ = Φ.symm ∘ fun q => M.toBordismB.toOtherPoint (τ q) :=
    funext fun q => (Φ.symm_apply_apply (τ q)).symm
  have hτo : Topology.IsOpenEmbedding τ :=
    hΦ ▸ Φ.symm.toHomeomorph.isOpenEmbedding.comp (hfr.tube 0).isOpenEmbedding
  have hτl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ := fun q =>
    hΦ ▸ ((hfr.tube 0).isLocalDiffeomorph q).comp _ _ (Φ.symm.isLocalDiffeomorph _)
  obtain ⟨hline, hoff, hends, hX, hside⟩ := ringFigure_inside B h he hτ T hF hM hMc Sg hl
    (hl'.trans (by norm_num)) ⟨hl, le_rfl⟩
  have hl1 : l ∈ Icc (0 : ℝ) 1 := ⟨hl.le, hl'.trans (by norm_num)⟩
  refine ⟨M, τ, Sg, _, ⟨hw0, M, ⟨hw0, e, _, he, hN, hM, hMc⟩, rfl⟩,
    ⟨hτo, hτl, hint, relationPreimage_circleTube_eq_axis hfw he hτ Sg⟩, ⟨hline, hoff, hends⟩,
    carriedOutside_mem_axis B h he hτ F T hM hMc hplanar Sg hl.le hoff,
    ⟨hX, rfl, ?_⟩, fun m => ?_⟩
  · rintro _ ⟨w, hw', rfl⟩
    exact hside w hw'
  obtain ⟨⟨hw0', he', hM', hMc'⟩, -, hv, hrest⟩ := hm m
  obtain ⟨G₀, hG₀⟩ := exists_isFoldedCobordism (hfold m)
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing (M' m) G₀
  set d := min δ (1 / 4)
  have hd : 0 < d := lt_min hA.depth_pos (by norm_num)
  have hdδ : Icc 0 d ⊆ Icc 0 δ := Icc_subset_Icc_right (min_le_left _ _)
  have hbulk : ∀ b, X.bulkPt b ∉ f '' equatorialAnnulus (B.width / 4) := by
    rintro b ⟨q, hq, hqb⟩
    have hw' := B.width_pos
    obtain ⟨a, ha⟩ := exists_annulusPoint_eq hq.1
      (hq.2.trans (by linarith [hf.width.2]))
    have hm := bandMap_mem_bandSet f B.width (q := (a, q.2.2 / (B.width / 2))) (s := 3) (by
      show |q.2.2 / (B.width / 2)| ≤ 3
      rw [abs_div, abs_of_pos (half_pos hw'), div_le_iff₀ (half_pos hw')]
      linarith [hq.2])
    rw [bandMap, mul_div_cancel₀ _ (half_pos hw').ne', ha, hqb] at hm
    exact B.bulk_free b hm
  obtain ⟨s, δ₁, Γ, ⟨hs, hsd, -, hδ₁⟩, hV, hΓ⟩ := CircleColumn.exists_gluedFilling
    (Y := (Y m).narrow hf B.width_pos hw) (S := Sg) hfw he hτ (hh m) he'
    ((hH m).narrow hf B.width_pos hw) hd (fun σ hσ => hrest σ (hdδ hσ))
    (fun σ hσ y hy => hv σ (hdδ hσ) y (Or.inl hy)) hbulk hG₀ hG
  have hs4 : s < 1 / 4 := hsd.trans_le (min_le_right _ _)
  have hs₀s : s₀ ∈ Ioo (1 - √(1 - s)) 1 := by
    refine ⟨?_, hs₀⟩
    have : (1 / 16 : ℝ) < √(1 - s) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith [hs₀0.2]
  rw [hw0'] at hV
  refine ⟨s, ⟨hs, hs4⟩, δ₁, hδ₁, Γ, ⟨Y m, D' m, P m, glue m, G₀,
    fillingVector Z.map Z.unit (M' m), hH m, hG₀, ⟨M' m, ⟨hw0', e' m, _, he', hN' m, hM', hMc'⟩,
      rfl⟩, (CircleColumn.fillingVector_of_glued Z hG hV).symm⟩, ?_⟩
  rw [hΓ]
  exact gluedFigure_eq h (Y m) he hτ hw (hP m) F T hplanar (F' m) (T' m) hl
    (hl'.trans (by norm_num)) ⟨hs₀0.1, hs₀⟩ (hF' m).1 (hF' m).2.2 he' (hh m) hM hMc hM' hMc'
    (hH m) (fun σ hσ y hy => hv σ (hdδ hσ) y (Or.inl hy)) Sg hl1 hoff ⟨hs, hs4⟩ hsd.le hs₀s hδ₁

end Main

end DefectTQFT.FRS

end
