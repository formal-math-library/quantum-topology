/-
Relative tensor products are colimits over the discs that contain both end points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Transfer
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Vertex
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport

/-!
# Relative tensor products and colimits over discs with both end points

For an algebra `T` on `[-1, 1]`, a cocone under `T` that is a colimit cocone on the discs that
contain both end points has a colimit cocone on the opposite simplex category whose pull-back
along the count of gaps is naturally equivalent to it; conversely a cocone that exhibits a
relative tensor product is a colimit cocone on these discs.

## Main results

* `FactorizationHomology.Bridge.exists_bar_of_isColimitCocone`
* `FactorizationHomology.Bridge.isColimitCocone_containsEnds_of_isRelativeTensorProduct`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set InfinityCat Limits
open scoped Simplicial

universe u

namespace FactorizationHomology.Bridge

variable {W : SSet.{u + 1}} [SSet.Quasicategory W]

/-- Pulling back along the count of gaps keeps and reflects colimit cocones. -/
theorem isColimitCylinder_gapsMap_iff {bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ W} {y : W _⦋0⦌}
    (hbar : SSet.ι₁ ≫ bar = SSet.const y) :
    SSet.IsColimitCylinder (IntervalOp.Disc.gapsMap.{u} ▷ Δ[1] ≫ bar) y ↔
      SSet.IsColimitCylinder bar y := by
  let e := GapData.discsIso.{u}
  let s := GapData.simplicesIso.{u}
  have hk : e.hom ▷ Δ[1] ≫ IntervalOp.Disc.gapsMap.{u} ▷ Δ[1] ≫ bar =
      SSet.uliftFunctor.{u + 1, 0}.map (nerveMap GapData.gaps) ▷ Δ[1] ≫ s.hom ▷ Δ[1] ≫ bar := by
    rw [← comp_whiskerRight_assoc, GapData.discsIso_gaps, comp_whiskerRight_assoc]
  have hgaps := GapData.isColimitCylinder_gaps_iff (z := y) (bar := s.hom ▷ Δ[1] ≫ bar)
    (by rw [SSet.ι₁_comp_assoc, hbar, SSet.comp_const])
  constructor
  · intro h
    have h₁ := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso e.hom h
    rw [hk] at h₁
    have h₂ := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso s.inv (hgaps.1 h₁)
    rwa [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at h₂
  · intro h
    have h₁ := hgaps.2 (Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso s.hom h)
    rw [← hk] at h₁
    have h₂ := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso e.inv h₁
    rwa [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at h₂

/-- Constant cylinders over the discs with both end points are colimit cylinders. -/
theorem isColimitCylinder_const_endsDisc (w : W _⦋0⦌) :
    SSet.IsColimitCylinder (SSet.const w : nerve EndsDisc.{u} ⊗ Δ[1] ⟶ W) w := by
  have hΔ : Canon.IsWeakEquivalence (terminal.from (nerve SimplexCategoryᵒᵖ)) :=
    Canon.isWeakEquivalence_terminalFrom_nerve_of_eqvGen (op ⦋0⦌) (.symm _ _ (.rel _ _
      ⟨{ app := fun Y ↦ (show Y.unop ⟶ ⦋0⦌ from SimplexCategory.isTerminalZero.from _).op
         naturality := fun _ _ _ ↦ Quiver.Hom.unop_inj
           (SimplexCategory.isTerminalZero.hom_ext _ _) }⟩))
  have h := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso
    GapData.simplicesIso.{u}.inv
    (SSet.isColimitCylinder_const_of_isWeakEquivalence hΔ w)
  rw [SSet.comp_const] at h
  have h' := (isColimitCylinder_gapsMap_iff (y := w) (SSet.comp_const _ _)).2 h
  rwa [SSet.comp_const] at h'

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- An algebra on `[-1, 1]` inverts, in the underlying infinity-category, the inclusions of discs
with both end points that are bijective on gaps. -/
theorem isInvertibleEdge_of_bijective_gapMap (hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {d : nerve EndsDisc.{u} ⟶ (underlying q : SSet.{u + 1})}
    (hd : d ≫ (underlying q).ι = nerveMap IntervalOp.Disc.containsEnds.ι ≫
      nerveMap (IntervalOp.Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    {U U' : EndsDisc.{u}} (a : U ⟶ U')
    (ha : Function.Bijective (IntervalOp.gapMap a.hom.down.down)) :
    IsInvertibleEdge (SSet.Edge.mk' (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a))) := by
  have hq := hT.1
  have hin := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hle : EndsDisc.data U ≤ EndsDisc.data U' := EndsDisc.data_mono a.hom.down.down
  have hb : Function.Bijective (GapData.index hle) := by
    rw [EndsDisc.index_data a.hom.down.down hle]
    exact ha
  have hiso : IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U.obj.down.1 U'.obj.down.1 := by
    have h := GapData.isIsotopyEquivalence_outside hle hb
    rw [show (EndsDisc.data U).outside = U.obj.down.1 from
        congrArg (fun V : EndsDisc.{u} ↦ V.obj.down.1) (GapData.toDisc_data U),
      show (EndsDisc.data U').outside = U'.obj.down.1 from
        congrArg (fun V : EndsDisc.{u} ↦ V.obj.down.1) (GapData.toDisc_data U')] at h
    exact h
  have hinv := (isInvertibleEdge_iff_isEquivalenceEdge _).1 (hT.2.2 _ _ hiso)
  refine hq.isCoCartesianFibration.isInvertibleEdge_fibre _
    (isCoCartesianEdge_of_isEquivalenceEdge hin (SSet.isEquivalenceEdge_of_edge_eq ?_ hinv))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋1⦌))
    (ComposableArrows.mk₁ a)).symm
  exact congrArg (T.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    (IntervalOp.Fam.hom_ext (funext fun i ↦ by fin_cases i; rfl)))

/-- **The bar construction of a colimit over the discs with both end points.** -/
theorem exists_bar_of_isColimitCocone (hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {h : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}
    {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (hh : SSet.ι₀ ≫ h ≫ (underlying q).ι =
      nerveMap (IntervalOp.Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    (hx : SSet.ι₁ ≫ h = SSet.const x)
    (hcol : IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h) x) :
    ∃ (bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (y : (underlying q : SSet.{u + 1}) _⦋0⦌), IsColimitCocone bar y ∧
        AreNaturallyEquivalent (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h)
          (IntervalOp.Disc.gapsMap ▷ Δ[1] ≫ bar) := by
  have := hT.1.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨bar, -, heq, hiff⟩ := exists_bar_of_inverts
    (h := nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h)
    (by rw [SSet.ι₁_comp_assoc, hx, SSet.comp_const]) fun U U' a ha ↦
      isInvertibleEdge_of_bijective_gapMap hT (d := SSet.ι₀ ≫ _)
        (by rw [SSet.ι₀_comp_assoc]; simp only [Category.assoc, hh]) a ha
  exact ⟨bar, x, hiff.1 hcol, heq⟩

/-- A relative tensor product is a colimit over the discs with both end points. -/
theorem isColimitCocone_containsEnds_of_isRelativeTensorProduct
    {B : (IntervalOp.{u} Set.univ).1 ⟶ V}
    {c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}
    (hc : IsRelativeTensorProduct q B T c) :
    ∃ (h : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι = c ∧ SSet.ι₁ ≫ h = SSet.const x ∧
        IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h) x := by
  obtain ⟨hpair, -, h, x, hh, hx, bar, y, hbar, heq⟩ := hc
  have := hpair.2.1.1.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  refine ⟨h, x, hh, hx, isColimitCocone_iff_isColimitCylinder.2 ?_⟩
  obtain ⟨L, hL⟩ := areNaturallyEquivalent_iff.1 heq
  refine (isColimitCylinder_iff_of_isInvertible isColimitCylinder_const_endsDisc L hL
    (by rw [SSet.ι₁_comp_assoc, hx, SSet.comp_const])
    (by rw [SSet.ι₁_comp_assoc, hbar.1, SSet.comp_const])).2 ?_
  exact (isColimitCylinder_gapsMap_iff hbar.1).2 (isColimitCocone_iff_isColimitCylinder.1 hbar)

end FactorizationHomology.Bridge
