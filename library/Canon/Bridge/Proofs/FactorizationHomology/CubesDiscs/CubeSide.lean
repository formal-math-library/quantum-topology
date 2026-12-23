import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.FoldHomotopy
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.SectionColimit
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.UnionColimit
import Canon.FactorizationHomology.ChiralHomology

/-!
# Topological chiral homology and the section on the collage

For a symmetric monoidal map out of the families of pieces with a lift to the simplices with
slice sections, the cocone over the cubes over a framed manifold is a colimit exactly when the
section of the lift is one on the families of single cubes over the manifold.

## Main results

* `FactorizationHomology.CubeCollage.isColimitCocone_cubesCocone_iff_sectionOfLift`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology.CubeCollage

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The cocone of a map over the cubes over a framed manifold is a colimit exactly when the
section of its lift is one on the active families of cubes over the manifold. -/
theorem isColimitCocone_cubesCocone_iff_sectionOfLift (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : FrOp.{u + 1} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
    {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F) (G : FramedManifold n) :
    (∃ (h : (IsChiralHomology.cubesOver.{u + 1} G : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
        h ≫ (underlying q).ι =
            IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
          x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x) ↔
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := fun v ↦ IsCubesVertex v.down)
          (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl)
            (Canon.lift_comp_base hF hl upToFrOp_proj)))
          ⟨familyVertex (FrFam.single (Sum.inr G))⟩ (c := SegalGamma.mk 1) (𝟙 _))
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve)
          (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl)
            (Canon.lift_comp_base hF hl upToFrOp_proj)))
          ⟨familyVertex (FrFam.single (Sum.inr G))⟩ (c := SegalGamma.mk 1) (𝟙 _)) := by
  have hb : Fl ≫ elementsBase q = FrOp.proj n := (lift_elementsBase hl).trans hF.1
  let X : FrFam.{0} n := FrFam.single (Sum.inr G)
  have hC := activeIncl_sliceCocone_evalFibre hb (Canon.lift_comp_base hF hl upToFrOp_proj)
    (X := X) rfl (𝟙 _) fun _ => Option.some_ne_none _
  refine ((isColimitCocone_cubesCocone_iff hq F hF.1 G).trans
    ((isColimitCylinder_unionMap_iff (hb := hb) hq hF hl (Sum.inr G)).trans ?_)).trans
      (isColimitCylinder_sliceCocone_iff_fibre hq.isCoCartesianFibration _ _ X (𝟙 _)).symm
  refine iff_of_eq (congrArg₂ SSet.IsColimitCylinder ?_ ?_)
  · refine (cancel_mono (underlying q).ι).1 (Eq.trans ?_ hC.symm)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))
  · refine Subtype.ext ?_
    exact (evalFibre_vertexValue hb (Canon.lift_comp_base hF hl upToFrOp_proj) (X := X) rfl (𝟙 _)
      fun _ => Option.some_ne_none _).symm

end FactorizationHomology.CubeCollage
