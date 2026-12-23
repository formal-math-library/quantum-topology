/-
Disjoint unions of bichrome cobordisms.
-/
import Canon.Lemmas.DGGPR.Bichrome.BlueLift
import Canon.Lemmas.DGGPR.Bichrome.Composite
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# Disjoint unions of bichrome cobordisms

The disjoint union of two bichrome cobordisms is bichrome, up to the identification of the blue
marked points of a disjoint union of surfaces with those of the surfaces.

## Main definitions

* `DGGPR.SurfaceIso.blue`: an isomorphism of surfaces with blue marked points.
* `DGGPR.SurfaceIso.blueSum`: the blue marked points of a disjoint union.

## Main results

* `DGGPR.DecoratedCobordism.IsDisjointUnion.blue`: disjoint unions with blue colours.
* `DGGPR.IsBichrome.union`: unions of bichrome graphs.
* `DGGPR.BichromeCobordism.exists_isDisjointUnion`: **the disjoint union is bichrome.**
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

noncomputable section

namespace DGGPR

section

variable {C : Type u} [Category.{v} C] {S T S' T' : DecoratedSurface C}

/-- An isomorphism of decorated surfaces with blue marked points. -/
def SurfaceIso.blue (g : SurfaceIso S T) : SurfaceIso S.blue T.blue where
  toDiffeomorph := g.toDiffeomorph
  preserves := g.preserves
  image_marks := (image_image _ _ _).trans ((image_image MarkedPoint.blue _ _).symm.trans
    (congrArg (image MarkedPoint.blue) g.image_marks))
  comap_lagrangian := g.comap_lagrangian

variable (S T) in
/-- The blue marked points of a disjoint union are those of the surfaces. -/
def SurfaceIso.blueSum : SurfaceIso (S.sum T).blue (S.blue.sum T.blue) where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := Manifold.Orientation.Preserves.id _
  image_marks := (SurfaceIso.refl (S.sum T).blue).image_marks.trans ((image_union _ _ _).trans
    (congrArg₂ (· ∪ ·)
      ((image_image _ _ _).trans (image_image MarkedPoint.inl MarkedPoint.blue _).symm)
      ((image_image _ _ _).trans (image_image MarkedPoint.inr MarkedPoint.blue _).symm)))
  comap_lagrangian := (SurfaceIso.refl (S.sum T)).comap_lagrangian

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {S T S' T' : DecoratedSurface C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

omit [MonoidalCategory C] [RigidCategory C] in
/-- Blue colours are kept by maps. -/
private theorem map_blue {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (T : BordismFigure C X) :
    (BordismFigure.blue T).map j = BordismFigure.blue (T.map j) :=
  Prod.ext (by simp only [BordismFigure.map, BordismFigure.blue, image_image])
    (by simp only [BordismFigure.map, BordismFigure.blue, image_image])

/-- Disjoint unions are disjoint unions with blue colours. -/
theorem DecoratedCobordism.IsDisjointUnion.blue {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism T T'} {V : DecoratedCobordism (S.sum T) (S'.sum T')}
    (h : M.IsDisjointUnion N V) : M.blue.IsDisjointUnion N.blue
      ((V.blue.relabelIn (SurfaceIso.blueSum S T).symm).relabelOut (SurfaceIso.blueSum S' T')) := by
  obtain ⟨ψ, hψ, h₁, h₂, hw⟩ := h
  have hM := (congrArg (BordismFigure.map (ψ ∘ Sum.inl)) M.graph.figure_blue).trans
    (map_blue _ _)
  have hN := (congrArg (BordismFigure.map (ψ ∘ Sum.inr)) N.graph.figure_blue).trans
    (map_blue _ _)
  refine ⟨ψ, ⟨hψ.1, hψ.2.1, hψ.2.2⟩, ?_, ?_, hw⟩
  · refine (congrArg Prod.fst V.graph.figure_blue).trans (((congrArg (image _) h₁).trans
      (image_union _ _ _)).trans (congrArg₂ (· ∪ ·) ?_ ?_))
    · exact (congrArg Prod.fst hM).symm
    · exact (congrArg Prod.fst hN).symm
  · refine (congrArg Prod.snd V.graph.figure_blue).trans (((congrArg (image _) h₂).trans
      (image_union _ _ _)).trans (congrArg₂ (· ∪ ·) ?_ ?_))
    · exact (congrArg Prod.snd hM).symm
    · exact (congrArg Prod.snd hN).symm

section

variable {A B A' B' X Y : Boundary (BichromeColour C)}

/-- The union of two bichrome graphs is bichrome. -/
theorem IsBichrome.union {D : Diagram A B} {D' : Diagram A' B'} (hD : IsBichrome i D)
    (hD' : IsBichrome i D') (hdisj : Disjoint D.support D'.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) :
    IsBichrome i (D.union D' hdisj hX hY) := by
  have hl : ∀ r, (D.union D' hdisj hX hY).colouring.ribbon (Fin.castAdd _ r) =
      D.colouring.ribbon r := fun r => by
    show Fin.addCases (motive := fun _ => BichromeColour C) _ _ _ = _
    exact Fin.addCases_left r
  have hr : ∀ r, (D.union D' hdisj hX hY).colouring.ribbon (Fin.natAdd _ r) =
      D'.colouring.ribbon r := fun r => by
    show Fin.addCases (motive := fun _ => BichromeColour C) _ _ _ = _
    exact Fin.addCases_right r
  refine .of_coupons (fun r => ?_) (fun b hb => ?_) fun c => ?_
  · refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · rw [hl]
      exact hD.ribbon r
    · rw [hr]
      exact hD'.ribbon r
  · obtain ⟨r, e⟩ := b
    revert hb
    refine Fin.addCases (fun r hb => ?_) (fun r hb => ?_) r
    · rw [hl]
      exact hD.boundary (r, e) ((sum_isFree_castAdd _ _ (r, e)).1 hb)
    · rw [hr]
      exact hD'.boundary (r, e) ((sum_isFree_natAdd _ _ (r, e)).1 hb)
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · refine ⟨_, _, D, hD, c, Colouring.sum_coupon_castAdd D.colouring D'.colouring c,
        fun top => ?_⟩
      refine (congrArg (List.map _) (sum_legs_castAdd D.graph D'.graph c top)).trans
        (List.map_map.trans ?_)
      exact List.map_congr_left fun b _ => Prod.ext (hl b.1) (sum_upward_castAdd _ _ b _)
    · refine ⟨_, _, D', hD', c, Colouring.sum_coupon_natAdd D.colouring D'.colouring c,
        fun top => ?_⟩
      refine (congrArg (List.map _) (sum_legs_natAdd D.graph D'.graph c top)).trans
        (List.map_map.trans ?_)
      exact List.map_congr_left fun b _ => Prod.ext (hr b.1) (sum_upward_natAdd _ _ b _)

end

namespace BichromeCobordism

/-- **Every two bichrome cobordisms have a bichrome disjoint union**, admissible when both are. -/
theorem exists_isDisjointUnion (M : BichromeCobordism i S S') (N : BichromeCobordism i T T') :
    ∃ U : BichromeCobordism i (S.sum T) (S'.sum T'),
      (M.IsAdmissible → N.IsAdmissible → U.IsAdmissible) ∧
        M.toDecorated.IsDisjointUnion N.toDecorated ((U.toDecorated.relabelIn
          (SurfaceIso.blueSum S T).symm).relabelOut (SurfaceIso.blueSum S' T')) := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let V : DecoratedCobordism (S.blue.sum T.blue) (S'.blue.sum T'.blue) :=
    ⟨M.toDecorated.toBordismB.sum N.toDecorated.toBordismB,
      M.toDecorated.graph.juxtapose N.toDecorated.graph hδ,
      M.toDecorated.weight + N.toDecorated.weight⟩
  have h₁ := M.toDecorated.graph.figure_juxtapose_fst N.toDecorated.graph hδ
  have h := CGP.isBordismEquiv_refl V.toBordismB
  refine ⟨⟨(V.relabelIn (SurfaceIso.blueSum S T)).relabelOut (SurfaceIso.blueSum S' T').symm, ?_⟩,
    fun hM hN x hx => ?_, Diffeomorph.refl _ _ _, ⟨h.1, h.2.1, h.2.2⟩, h₁,
    M.toDecorated.graph.figure_juxtapose_snd N.toDecorated.graph hδ, rfl⟩
  · have hM := M.isBichrome
    have hN := N.isBichrome
    exact IsBichrome.union (D := M.toDecorated.graph.diagram.moveBy _ _ _)
      (D' := N.toDecorated.graph.diagram.moveBy _ _ _) ⟨hM.ribbon, hM.boundary, hM.coupon⟩
      ⟨hN.ribbon, hN.boundary, hN.coupon⟩
      (CobordismGraph.disjoint_support_moveBy _ _ hδ) (Boundary.union_pts _ _ _)
      (Boundary.union_pts _ _ _)
  · rcases x with w | w
    · obtain ⟨z, hz, hc, hP⟩ := hM.exists_of_piece
        (continuous_inl (Y := N.toDecorated.toBordismB.carrier)) (x := Sum.inl w) (w := w)
        mem_connectedComponent fun y hy => disjoint_left.1 hx hy ⟨Sum.inl y, rfl⟩
      exact ⟨_, h₁.ge (Or.inl ⟨z, hz, rfl⟩), hc, hP⟩
    · obtain ⟨z, hz, hc, hP⟩ := hN.exists_of_piece
        (continuous_inr (X := M.toDecorated.toBordismB.carrier)) (x := Sum.inr w) (w := w)
        mem_connectedComponent fun y hy => disjoint_left.1 hx hy ⟨Sum.inr y, rfl⟩
      exact ⟨_, h₁.ge (Or.inr ⟨z, hz, rfl⟩), hc, hP⟩

end BichromeCobordism

end DGGPR

end
