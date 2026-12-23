import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarRetraction
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ProductLift

/-!
# The retraction of a cone by an exterior product of sheaves

If the values of a cone below its apex act on the bar construction of two monoidal functors to the
sheaves on `A` and on `B` through maps to the sheaves on constant tuples, compatibly at a stack `P`
with maps to both, and tensoring all entries at `P` is the map to the apex, then the retraction of
the cone is, below the apex, the classifying map followed by the exterior product.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_productRetraction`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} {A B P : PerfectOver S}
  {φA : P ⟶ A} {φB : P ⟶ B} {T : SSet.{u + 1}} {p : T ⟶ NDelta.{u + 1} 1}
  {f : T ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj A))}
  {g : T ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj B))}
  (G : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ CatObj.{u + 1})
  {e : (G.obj (Join.right 0)).carrier ⟶
    (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
      SSet.{u + 1})}
  (he : InfinityCat.IsEquivalence e)
  {τ : ∀ X : (DeltaN.{u + 1} 1)ᵒᵖ,
    ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ⊗ nerve (Under X) ⟶
      functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g}
  {q : functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g ⟶
    (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
  (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
  (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (h : X ⟶ Y),
    (show ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ⟶
        ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj Y).carrier from
          (Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).map h) ▷ nerve (Under Y) ≫ τ Y =
      ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ◁ nerveMap (Under.map h) ≫
        τ X)
  {rA : ∀ X, ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ⟶
    deltaSheaves A (DeltaN.addMarkedFirst.op.obj X)}
  {rB : ∀ X, ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ⟶
    deltaSheaves B (DeltaN.addMarked.op.obj X)}
  {rP : ∀ X, ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ⟶
    doubleSheaves P X}
  (hτA : ∀ X, τ X ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow _ f =
    rA X ▷ _ ≫ rightEdge A X)
  (hτB : ∀ X, τ X ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow _ g =
    rB X ▷ _ ≫ leftEdge B X)
  (hA : ∀ X, rA X ≫ (sheaves S).map (constantPullback φA _) =
    rP X ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
      (forgetLast.app (DeltaN.addMarkedFirst.op.obj X)))))
  (hB : ∀ X, rB X ≫ (sheaves S).map (constantPullback φB _) =
    rP X ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
      (DeltaN.addMarked.op.map (forgetFirst.app X)))))
  (hP : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (h : X ⟶ Y),
    (show ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj X).carrier ⟶
        ((Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).obj Y).carrier from
          (Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⋙ G).map h) ≫ rP Y =
      rP X ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
        ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.map h))))
  (hPtop : ∀ X, (rP X ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
      (tensorAll.app X)))) ≫ underlyingValue P = coneLeg G e (Join.left X))

include he hτq hτ hτA hτB hA hB hP hPtop in
/-- **The retraction of the cone restricts to the exterior product.** -/
theorem exists_productRetraction [InnerFibration q]
    {Q : functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
        SSet.{u + 1})}
    (hQ : IsExteriorProduct _ _ (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) f g
      (qcMonoidalPullback ((PerfectOver.forget S).map φA))
      (qcMonoidalPullback ((PerfectOver.forget S).map φB)) p Q) :
    ∃ R : catElements (strictDiagram G) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) :
          SSet.{u + 1}),
      InvertsTransport (strictDiagram G) R ∧
      InfinityCat.IsEquivalence (catElements.inclusion (strictDiagram G)
        (nerveEquiv.symm (Join.right 0) :
          (nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) : SSet.{u + 1}) _⦋0⦌) ≫ R) ∧
      AreNaturallyEquivalent
        (elementsPull CatObj.forget (nerveMap (Join.inclLeft (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)))
          (strictDiagram G) ≫ R)
        ((strictTransports τ hτq hτ).toFibration ≫ Q) := by
  have hE := isDeltaMonoidal_qc ((PerfectOver.forget S).obj P)
  have := hE.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  let pr := pullback.fst
    (functorBar.sides (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g
      (qcMonoidalPullback ((PerfectOver.forget S).map φA))
      (qcMonoidalPullback ((PerfectOver.forget S).map φB)))
    (exteriorSquares.sides (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P))))
  have ht : trivialFibrations pr :=
    exteriorSquares.trivialFibrations_fst hE hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2.1
  have : InnerFibration pr :=
    ⟨fun _ _ i hi => ht i (innerHornInclusions_le_monomorphisms _ hi)⟩
  have : InnerFibration (pr ≫ q) :=
    ⟨MorphismProperty.comp_mem _ _ _ (mem_innerFibrations _) (mem_innerFibrations _)⟩
  let τ' := fun X => productLift (φA := φA) (φB := φB) (rP X) (hτA X) (hτB X) (hA X) (hB X)
  have hfst : ∀ X, τ' X ≫ pr = τ X := fun X => productLift_fst _ _ _ _ _
  have hq' : ∀ X, τ' X ≫ pr ≫ q = snd _ _ ≫ nerveMap (Under.forget X) := fun X => by
    rw [← Category.assoc, hfst X, hτq X]
  have hτ' {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (h : X ⟶ Y) :=
    productLift_natural (rP X) (hτA X) (hτB X) (hA X) (hB X) (rP Y) (hτA Y) (hτB Y) (hA Y) (hB Y)
      (hτ h) (hP h)
  obtain ⟨R, hR, hapex, h⟩ := exists_coneRetraction G e τ' hq' (fun h => hτ' h) he
    (pullback.snd _ _ ≫ squaresValue _)
    (fun X => (productLift_squaresValue _ _ _ _ _).trans (congrArg (fst _ _ ≫ ·) (hPtop X)))
    (areNaturallyEquivalent_squaresValue hE hQ)
  have hb : baseTransports G τ' hq' (fun h => hτ' h) = strictTransports τ hτq hτ := by
    simp only [baseTransports, hfst]
  exact ⟨R, hR, hapex, hb ▸ h⟩

end FieldTheoryResults.SurfaceTFT

end
