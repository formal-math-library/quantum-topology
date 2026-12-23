/-
The glued filling of a cut sheet, drawn on the surgery along the circle.
-/
import Canon.DGGPR.Proofs.LawsHold.GluingCongr
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Figure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Absorbed
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure
import Canon.Lemmas.DefectTQFT.FRS.Filling.Lagrangian

/-!
# The glued filling on the surgery along the circle

A filling `M` of a sheet cut along a circle, glued to a gluing cobordism of its caps, is a filling
on the surgery along the tube over the circle: its weight is that of `M`, and its figure is the
fold of the figure of `M`, cut off over the centres of the caps, with one coupon across each
glued disc.

## Main results

* `DefectTQFT.FRS.CircleColumn.exists_gluedFilling`: the filling.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

section Glued

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {M : DecoratedCobordism DecoratedSurface.empty D'.surface}
  {eY : M.toBordismB.carrier → Y.sheet.carrier × ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

/-- **The glued filling on the surgery.** -/
theorem exists_gluedFilling (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (he' : D'.IsConnectingManifold M.toBordismB eY) (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ} (hd : 0 < d)
    (hrest : ∀ σ ∈ Icc 0 d, ∀ y z, (D.incl z).1 ∉ f '' equator →
      (D'.incl y).1 = Y.rest (D.incl z).1 → (D'.incl y).2 = (D.incl z).2 →
        (eX (W.outCollar (Manifold.halfLineMk σ, z))).1 ∉ f '' equator ∧
          eY (M.toBordismB.outCollar (Manifold.halfLineMk σ, y)) =
            (Y.rest (eX (W.outCollar (Manifold.halfLineMk σ, z))).1,
              (eX (W.outCollar (Manifold.halfLineMk σ, z))).2))
    (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      eY (M.toBordismB.outCollar (Manifold.halfLineMk σ, y)) =
        ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (hbulk : ∀ b, X.bulkPt b ∉ f '' equatorialAnnulus (r / 4))
    {N : DecoratedCobordism D'.surface D.surface} (hN : IsFoldedCobordism P glue N)
    {G : DecoratedCobordism DecoratedSurface.empty D.surface} (hG : M.IsGluing N G) :
    ∃ (s δ : ℝ) (Γ : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) S.manifold),
      (0 < s ∧ s < d ∧ s < 1 ∧ δ ∈ Ioo (0 : ℝ) 1) ∧
      G.IsDiffeomorphic ⟨S.manifold, Γ, M.weight⟩ ∧
      Γ.figure = BordismFigure.map (foldGlue Y D D' eX S eY)
          ({z ∈ M.graph.figure.1 | z.1 ∉ M.toBordismB.outCollar ''
            {p | Manifold.halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, M.graph.figure.2) ⊔
        (∅, {w | ∃ n, w.2 = Arrow.mk (P.coupon n) ∧
          IsSameCoupon (P.absorbedSquare M (foldGlue Y D D' eX S eY) s δ n) w.1}) := by
  obtain ⟨hN0, q, δ, hq⟩ := hN.exists_param
  obtain ⟨q', hq'⟩ := hq.exists_normal
  obtain ⟨j₁, j₂, -, Q, D₁, s, hs, hsD, hD₁, hQ⟩ :=
    IsGluingParam.exists_absorption hq' hG (lt_min hd one_pos : 0 < min d 1)
  obtain ⟨hsd, hs1⟩ : s < d ∧ s < 1 := lt_min_iff.1 (hsD.trans hD₁)
  obtain ⟨E, Γ, hE, hΓ, hfig⟩ := exists_surgeryFilling_of_absorbed (S := S) hf he hτ hh he' hH hd
    hrest hv hbulk hq.surj_glue G hQ.continuous hQ.surjective hQ.eq_iff hQ.outEnd
    hQ.product_near_marks hQ.isLocalDiffeomorphAt hs.le hsd hs1 hq.width
    hQ.isLocalDiffeomorphAt_signed (by
      rw [hQ.support]
      refine union_subset_union_right _ (iUnion_mono fun n => ?_)
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨⟨h0, h1⟩, h0', h1'⟩ := ha
      exact ⟨(s * (2 * a.2 - 1), meridianPt (δ * (a.1 - 1 / 2))),
        ⟨⟨by nlinarith, by nlinarith⟩, mem_discSegment_iff.2 ⟨(meridianPt_apply _).2, by
          rw [(meridianPt_apply _).1]
          constructor <;> nlinarith [hq.width.1]⟩⟩, rfl⟩)
  refine ⟨s, δ, Γ, ⟨hs, hsd, hs1, hq.width⟩, ?_, ?_⟩
  · rwa [he'.weight_eq_of_isGluing hG, hN0, add_zero] at hΓ
  set g := foldGlue Y D D' eX S eY with hg
  set T : BordismFigure C M.toBordismB.carrier := ({z ∈ M.graph.figure.1 |
    z.1 ∉ M.toBordismB.outCollar '' {p | Manifold.halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}},
      M.graph.figure.2) with hT
  have hin : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Q z.1 ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) E (Q z.1) := by
    rintro z ⟨hz, -⟩
    obtain ⟨h, w, ⟨ρ, t, ht, av, -, bv, -, cv, rfl⟩, hc, rfl⟩ :=
      (M.graph.mem_figure_fst_iff z).1 hz
    set p := M.graph.diagram.strand ρ t
    have hp : p ∈ M.graph.nhd :=
      M.graph.support_subset_nhd ⟨M.graph.diagram.strand_mem_support ρ ht, hc⟩
    have hsup : M.graph.chart h p ∈ M.graph.support :=
      Or.inl (Or.inl (mem_iUnion.2 ⟨h, p, ⟨M.graph.diagram.strand_mem_support ρ ht, hc⟩, rfl⟩))
    have hi : (𝓡∂ (2 + 1)).IsInteriorPoint (M.graph.chart h p) := isInteriorPoint_chart h hp
    have hQz := hQ.isLocalDiffeomorphAt _ hsup
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
    exact ⟨hQz.contMDiffAt.mdifferentiableAt (by simp),
      (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hQz
        (isLocalDiffeomorphAt_foldGlue hf he hτ hh he' hi)
        (Eventually.of_forall hE)).contMDiffAt.mdifferentiableAt (by simp)⟩
  rw [show g = E ∘ Q from funext fun a => (hE a).symm, hfig,
    ← BordismFigure.map_map_of_mem Q E T (fun z hz => (hin z hz).1) (fun z hz => (hin z hz).2)]
  refine Prod.ext ?_ ?_
  · show _ '' _ = _ '' _ ∪ ∅
    rw [hQ.figure_fst, union_empty]
    rfl
  · show _ '' _ = _ '' _ ∪ _
    rw [hQ.figure_snd, image_union]
    refine congrArg₂ (· ∪ ·) rfl (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨w, ⟨n, hw, hs'⟩, rfl⟩
      exact ⟨n, hw, hs'.comp_left E⟩
    · rintro ⟨n, hw, ρ, hρ, hρ'⟩
      exact ⟨(fun a => P.absorbedSquare M Q s δ n (ρ a), w.2), ⟨n, hw, ρ, fun _ => rfl, hρ'⟩,
        Prod.ext (funext fun a => (hρ a).symm) rfl⟩

end Glued


end DefectTQFT.FRS.CircleColumn

end
