import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.TriangleCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents

/-!
# Fillers with prescribed sides

In a fibrant Segal space every morphism of the homotopy category is the class of an edge with the
same ends, two composable edges are the short sides of a triangle, and when their classes compose
to an isomorphism the long side of the triangle is invertible.

## Main results

* `HigherFusion.exists_edge_of_hom`
* `HigherFusion.exists_triangle_of_sides`
* `HigherFusion.isInvertibleEdge_of_isIso`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra Limits SSet.modelCategoryQuillen

namespace HigherFusion

open HigherCat

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- In an injectively fibrant simplicial space the ends of arrows form a Kan fibration. -/
theorem fibration_vertexPair (hf : Canon.IsInjectivelyFibrant Z) : Fibration (vertexPair Z) := by
  have := Canon.SimplicialSpace.fibration_ends hf
  simpa only [SimplicialObject.δ_def, SimplexCategory.δ_one_eq_const,
    SimplexCategory.δ_zero_eq_const] using this

/-- Every morphism is the class of an edge with the same ends. -/
theorem exists_edge_of_hom (hf : Canon.IsInjectivelyFibrant Z) {p q : HoPoint hZ} (f : p ⟶ q) :
    ∃ e : (Z _⦋1⦌) _⦋0⦌, edgeSource Z e = p.point ∧ edgeTarget Z e = q.point ∧
      HoArrow.ofEdge e = HoPoint.arrow f := by
  have := fibration_vertexPair hf
  obtain ⟨e, hx, hy, he⟩ := CobordismGeneral.Algebras.exists_π₀_mk_point_eq (X := Z) f
  exact ⟨e, hx, hy, (HoArrow.mk_point_eq_ofEdge e hx hy).symm.trans
    (congrArg (fun c => (⟨p.point, q.point, c⟩ : HoArrow Z)) he)⟩

/-- Composable edges are the short sides of a triangle. -/
theorem exists_triangle_of_sides (hF : Canon.SimplicialSpace.IsDiscretelyFibrant Z)
    (hZ : IsSegalSpace Z) (e f : (Z _⦋1⦌) _⦋0⦌) (h : edgeTarget Z e = edgeSource Z f) :
    ∃ t : (Z _⦋2⦌) _⦋0⦌, (Z.δ 2).app _ t = e ∧ (Z.δ 0).app _ t = f := by
  have w : (SSet.const e : Δ[0] ⟶ _) ≫ Z.δ (0 : Fin 2) =
      (SSet.const f : Δ[0] ⟶ _) ≫ Z.δ (1 : Fin 2) := by
    rw [SimplicialObject.δ_def, SimplicialObject.δ_def, SimplexCategory.δ_zero_eq_const,
      SimplexCategory.δ_one_eq_const, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const h
  let b : (Δ[0] : SSet.{u}) ⟶
      pullback (Z.δ (0 : Fin 2)) (Z.δ (1 : Fin 2)) := pullback.lift _ _ w
  have := (hF.isStrictSegal (Bridge.canon_isSegalSpace hZ)).triangle
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (pullback.lift (Canon.SimplicialSpace.face₂ Z 2) (Canon.SimplicialSpace.face₂ Z 0)
        Canon.SimplicialSpace.δ_two_δ_zero) b :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have := this.sq_hasLift sq
  obtain ⟨l, hl⟩ : ∃ l, l ≫ _ = b := ⟨sq.lift, sq.fac_right⟩
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const e)
    exact ((congrArg (l ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _).symm).trans ((hl =≫ pullback.fst _ _).trans (pullback.lift_fst _ _ w))
  · rw [← SSet.yonedaEquiv_comp]
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const f)
    exact ((congrArg (l ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
      (Category.assoc _ _ _).symm).trans ((hl =≫ pullback.snd _ _).trans (pullback.lift_snd _ _ w))

/-- An edge whose class is an isomorphism is invertible. -/
theorem isInvertibleEdge_of_isIso (e : (Z _⦋1⦌) _⦋0⦌) {p q : HoPoint hZ} (f : p ⟶ q) [IsIso f]
    (he : HoArrow.ofEdge e = HoPoint.arrow f) : Canon.SimplicialSpace.IsInvertibleEdge Z e :=
  (Bridge.isInvertibleEdge_iff hZ.1 e).2
    ((HoArrow.isIso_ofEdge_iff e).1 (he ▸ (HoPoint.isIso_iff f).1 inferInstance))

/-- The class of the long side of a triangle is the composite of those of the short ones. -/
theorem ofEdge_δ_one_eq {p q r : HoPoint hZ} (f : p ⟶ q) (g : q ⟶ r) {t : (Z _⦋2⦌) _⦋0⦌}
    (hf : HoArrow.ofEdge ((Z.δ 2).app _ t) = HoPoint.arrow f)
    (hg : HoArrow.ofEdge ((Z.δ 0).app _ t) = HoPoint.arrow g) :
    HoArrow.ofEdge ((Z.δ 1).app _ t) = HoPoint.arrow (f ≫ g) := by
  have hc := HoArrow.isComposite_of_triangle t
  rw [hf, hg] at hc
  obtain ⟨k, hk⟩ := HoPoint.exists_arrow_eq (hZ := hZ) (HoArrow.ofEdge ((Z.δ 1).app _ t))
    (p := p) (q := r) hc.endpoints.2.1 hc.endpoints.2.2
  rw [← hk, (HoPoint.isComposite_arrow_iff f g k).1 (hk ▸ hc)]

end HigherFusion
