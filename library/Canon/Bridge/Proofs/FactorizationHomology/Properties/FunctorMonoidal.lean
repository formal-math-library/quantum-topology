import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.Bridge.Proofs.FactorizationHomology.Properties.CubeSymMon
import Canon.Bridge.Proofs.FactorizationHomology.Properties.ExactEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges

/-!
# The functor of an extension from cubes is symmetric monoidal

Let a lift on cubes and families of pieces have a section equivalent to one with colimit cocones
on the cubes over every family that inverts the projections of families of cubes. The map on the
families of pieces that the lift gives sends exact morphisms to coCartesian edges, so it is
symmetric monoidal, and so is its restriction to the families of unions of cubes.

## Main results

* `FactorizationHomology.CubeCollage.isSymMonFunctor_of_isEquivalentTo`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.Rectification
open Canon (SegalGamma NerveSection coherentEdge)
open Canon.coherentNerve Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology.CubeCollage

universe u

variable {n : ℕ}

/-- The edge of a morphism of families, seen in the collage of the lowest universe. -/
theorem upOfFrOp_app_ofNerve_mk₁ {X Y : FrFam.{u} n} (f : X ⟶ Y) :
    (upOfFrOp.{u} n).app (op ⦋1⦌) ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      upSimplex (coherentEdge
        (familyArrow (X := FrFam.of X.piece) (Y := FrFam.of Y.piece) f)) := by
  refine congrArg ULift.up ?_
  refine Eq.trans ?_ (ofFrOp_app_ofNerve_mk₁ (X := FrFam.of X.piece) (Y := FrFam.of Y.piece) f)
  refine congrArg ((ofFrOp n).app (op ⦋1⦌)) ?_
  exact Canon.edge_ext (C := FrFam.{0} n) rfl rfl (heq_of_eq rfl)

/-- The map of a lift sends exact morphisms to coCartesian edges when its section is equivalent
to one with colimit cocones on the cubes that inverts the projections of families of cubes. -/
theorem isSymMonFunctor_of_isEquivalentTo {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : InfinityCat.IsSymmetricMonoidal q)
    {Φ : PartialSection (upMap.{u} (toGamma n).toNerve) (symmetricMonoidal hq).diagram
      fun {_} _ ↦ True}
    (hc : ∀ (X : FrFam.{0} n) (c : SegalGamma)
      (h : vertexObj (upMap.{u} (toGamma n).toNerve) (familyPoint X) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} (toGamma n).toNerve) (P := IsCubesPoint) Φ (familyPoint X) h)
        (vertexValue (upMap.{u} (toGamma n).toNerve) Φ (familyPoint X) h))
    (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌)
        (coherentEdge (homVertex (partProjHom (cubesObj n k) he))))))
    {l : SSet.uliftFunctor.{u, 0}.obj (nerve n) ⟶ elements q}
    (hl : l ≫ elementsBase q = SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve)
    (heq : (sectionOfLift (toGamma n).toNerve l hl).IsEquivalentTo Φ.toNerveSection.app)
    (hF : (upOfFrOp n ≫ l ≫ elementsToTotal q) ≫ q = FrOp.proj.{u} n) :
    IsSymMonFunctor (FrOp.proj n) q (upOfFrOp n ≫ l ≫ elementsToTotal q) ∧
      IsSymMonFunctor (cubeFamilies.proj n) q
        ((cubeFamilies n).ι ≫ upOfFrOp n ≫ l ≫ elementsToTotal q) := by
  have hinner : SSet.InnerFibration q := hq.isCoCartesianFibration.1
  have key : ∀ (X Y : FrFam.{u} n) (f : X ⟶ Y), FrFam.Hom.IsExact f →
      IsCoCartesianEdge q ((upOfFrOp n ≫ l ≫ elementsToTotal q).app _
        ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := fun X Y f hf => by
    have hS := (symmetricMonoidal hq).isQuasicategory
    have h := (isEquivalenceEdge_sectionOfLift_iff hq hl _).1
      (heq.isEquivalenceEdge_app hS _ (isEquivalenceEdge_of_isExact hS hc hp
        (X := FrFam.of X.piece) (Y := FrFam.of Y.piece) (f := f) hf))
    exact (congrArg (fun z => IsCoCartesianEdge q ((l ≫ elementsToTotal q).app _ z))
      (upOfFrOp_app_ofNerve_mk₁ f)).mpr h
  exact ⟨FrOp.isSymMonFunctor_of_isExact hinner hF key,
    FrOp.isSymMonFunctor_cubeFamilies_of_isExact hinner hF key⟩

end FactorizationHomology.CubeCollage
