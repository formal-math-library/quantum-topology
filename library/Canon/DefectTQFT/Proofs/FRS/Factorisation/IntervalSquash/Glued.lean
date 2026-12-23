/-
The glued filling of a sheet cut along an interval, on the connecting manifold of the sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Figure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Assembly
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Carried
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Figure
import Canon.Lemmas.DefectTQFT.FRS.Filling.Lagrangian

/-!
# Glued fillings along an interval

A gluing cobordism of the caps of a cut interval takes the vector of a filling of the cut sheet to
that of a filling on the connecting manifold of the sheet, of weight zero, whose figure in `X × ℝ`
is the squashed one with the ribbons cut short under the poles and the coupon of the handle
straight across the middle disc.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_glued_filling`: the filling.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X}
  {D' : Double Y.sheet} {c : ℝ} {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ}
  {m : X.carrier → ℝ} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {j : W.carrier → X.carrier × ℝ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {j' : W'.carrier → Y.sheet.carrier × ℝ}

namespace IntervalCut.IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

/-- **The glued filling.**  It has weight zero, its vector is the glued one, and its figure is the
squashed one with the coupon of the handle across the middle disc. -/
theorem exists_glued_filling (hH : Y.IsFoldedData θ e D D' P glue) (Z : RTTheory k θ d)
    (hW : D.IsConnectingManifold W j) (hW' : D'.IsConnectingManifold W' j') {ν δ : ℝ}
    (hν : 0 < ν) (hδ : 0 < δ) (hvert : Y.IsCapVertical κ' W' j' ν δ)
    (hmatch : ∀ p ∈ D.surface.marks, ∀ᶠ y in 𝓝 p.pt, ∀ s ∉ P.openCaps, glue s = y →
      ∀ σ ∈ Icc 0 δ, Y.squashRegion S κ κ' m (j' (W'.outCollar (halfLineMk σ, s))) =
        j (W.outCollar (halfLineMk σ, y)))
    (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := D'.surface) W')
    {N₀ : DecoratedCobordism D'.surface D.surface} (hN : IsFoldedCobordism P glue N₀) :
    ∃ G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W,
      ∃ a ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioc (0 : ℝ) δ, ν * s ≤ 1 ∧ ∃ lam > (0 : ℝ),
        (∀ᶠ t in 𝓝 1, S t = lam * (t - 1)) ∧
        fillingVector Z.map Z.unit (⟨W, G, 0⟩ : DecoratedCobordism _ D.surface) =
          (Z.map N₀).hom (fillingVector Z.map Z.unit
            (⟨W', G', 0⟩ : DecoratedCobordism _ D'.surface)) ∧
        readFigure j G.figure = pushRead (Y.squashRegion S κ κ' m)
            ({z ∈ (readFigure j' G'.figure).1 |
                z.1 ∉ ⋃ b, (fun σ => (Y.cap b (0, side b * (1 - ν * σ)), (0 : ℝ))) '' Ico 0 s},
              (readFigure j' G'.figure).2) ⊔
          (∅, {w | w.2 = Arrow.mk ((TensorCat.ribbonScalarDim k θ U)⁻¹ • e.inv) ∧
            IsSameCoupon (fun q : unitSquare => lensPoint (f ∘ flatCoord) κ
              (a * ((q : ℝ × ℝ).1 - 1 / 2), 0,
                -(lam * ν * (s * (2 * (q : ℝ × ℝ).2 - 1))))) w.1}) := by
  obtain ⟨lam, hlam, haff, δ₁, hδ₁, hdepth⟩ := hd.exists_depth
  obtain ⟨hN0, q, a, hq⟩ := hN.exists_param
  obtain ⟨q, hq'⟩ := hq.exists_normal
  let M₀ : DecoratedCobordism DecoratedSurface.empty D'.surface := ⟨W', G', 0⟩
  obtain ⟨G₀, hG₀⟩ := DecoratedCobordism.exists_isGluing M₀ N₀
  obtain ⟨j₁, j₂, -, Q, D₁, s, hs, hsD, hDlt, hA⟩ := IsGluingParam.exists_absorption hq' hG₀
    (D₀ := min δ (min (δ₁ / ν) (1 / ν)))
    (lt_min hδ (lt_min (div_pos hδ₁ hν) (one_div_pos.2 hν)))
  have hs' := (hsD.trans hDlt).le
  simp only [le_min_iff] at hs'
  obtain ⟨hsδ, hsδ₁, hs1⟩ := hs'
  rw [le_div_iff₀' hν] at hsδ₁ hs1
  obtain ⟨E, G, hEj, hdisc, hGd, hfig⟩ := hd.exists_squashed_absorption hH hW hW' hν hvert hmatch
    hdepth G' G₀ hA.continuous hA.surjective hA.eq_iff hA.outEnd hq.surj_glue
    hA.product_near_marks hA.isLocalDiffeomorphAt hq.width hs hsδ hsδ₁
    hA.isLocalDiffeomorphAt_signed fun x hx => by
      rw [hA.support] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨z, hz, rfl⟩
      obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨⟨h0, h1⟩, h0', h1'⟩ := q.2
      exact Or.inr ⟨i, _, ⟨by nlinarith, by nlinarith⟩, _,
        mem_discSegment_iff.2 ⟨(meridianPt_apply _).2, by
          rw [(meridianPt_apply _).1]
          constructor <;> nlinarith [hq.width.1]⟩, rfl⟩
  have hw : G₀.weight = 0 := by
    rw [hW'.weight_eq_of_isGluing hG₀, hN0]
    rfl
  refine ⟨G, a, hq.width, s, ⟨hs, hsδ⟩, hs1, lam, hlam, haff,
    CircleColumn.fillingVector_of_glued Z hG₀ (hw ▸ hGd), ?_⟩
  rw [hd.readFigure_squashed_absorption hW hW' G' G₀ hA.isLocalDiffeomorphAt hEj G hfig
    (W'.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}) hq.width hs.le hdisc
    hA.figure_fst hA.figure_snd,
    hd.image_outCollar_centres hH hvert hsδ hν.le hs1]
  obtain ⟨h1, -, hc, -, -⟩ := hH
  refine congrArg (_ ⊔ ·) (Prod.ext rfl (Set.ext fun w => ⟨?_, fun ⟨hw, hh⟩ => ?_⟩))
  · rintro ⟨i, hw, hh⟩
    obtain rfl : i = Fin.cast h1.symm 0 := Fin.ext (by omega)
    exact ⟨hw.trans hc, hh⟩
  · exact ⟨_, hw.trans hc.symm, hh⟩

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
