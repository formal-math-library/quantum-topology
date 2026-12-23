/-
Twisting the dual defect of the regular bimodule category.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.CentralIso
import Canon.Lemmas.TensorCat.SurfaceDefects.CarriedAlong
import Canon.TensorCat.SurfaceDefects.Defect

/-!
# Twisted duals of the regular bimodule category

* `DefectTQFT.regularCanonicalIso`: for the regular bimodule category, `z ⊙ₗ -` and `- ⊙ᵣ z`
  are isomorphic bimodule endofunctors.
* `DefectTQFT.forget_iso_of_isDualOf_twist`: if a dual of the regular bimodule category stays one
  after twisting its first argument, the twist fixes the underlying objects.
-/

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] (A : FinTensorCat.{w, v, u} k)

/-- Evaluation at the unit reads the image of a pair as the product of the two central
objects. -/
def regularCanonicalEvalIso (a b : DrinfeldCenter A.carrier) :
    (RegularEnd.evalUnit (k := k) (C := A.carrier)).obj
        ((DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
          ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj (a, b))) ≅
      a ⊗ b :=
  FinBimodCat.regularCentralObjIso A a b

/-- For the regular bimodule category acting by `z` from the left and acting by it from the
right are isomorphic bimodule endofunctors. -/
def regularCanonicalIso (z : DrinfeldCenter A.carrier) :
    (DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
        ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj (z, 𝟙_ _)) ≅
      (DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
        ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj (𝟙_ _, z)) :=
  haveI : (RegularEnd.evalUnit (k := k) (C := A.carrier)).IsEquivalence :=
    RegularEnd.isEquivalence_evalUnit (k := k)
  (RegularEnd.evalUnit (k := k) (C := A.carrier)).preimageIso
    (regularCanonicalEvalIso A z (𝟙_ _) ≪≫ ρ_ z ≪≫ (λ_ z).symm ≪≫
      (regularCanonicalEvalIso A (𝟙_ _) z).symm)

/-- If a defect dual to the regular bimodule category is still dual to it after twisting the
first argument by `σ`, then `σ` fixes underlying objects up to isomorphism. -/
theorem forget_iso_of_isDualOf_twist
    (S T : SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier))
    (hS : S.IsDualOf (FinBimodCat.regular A)) (hT : T.IsDualOf (FinBimodCat.regular A))
    (σ : DrinfeldCenter A.carrier ⥤ DrinfeldCenter A.carrier)
    (u₁ : σ.obj (𝟙_ _) ≅ 𝟙_ _)
    (R : S.wall.carrier ⥤ T.wall.carrier)
    (i : ∀ x y, (DrinfeldCenter.forget T.wall.carrier).obj (T.functor.obj (x, y)) ≅
      R.obj ((DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj (σ.obj x, y))))
    (z : DrinfeldCenter A.carrier) :
    Nonempty ((DrinfeldCenter.forget A.carrier).obj (σ.obj z) ≅
      (DrinfeldCenter.forget A.carrier).obj z) := by
  obtain ⟨E, _, _, hE, -, e, -⟩ := hS
  obtain ⟨E', _, _, -, -, e', -⟩ := hT
  let cS : ∀ p, E.obj ((DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj p)) ≅
      (DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
        ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj p) := fun p => e.app p
  let cT : ∀ p, E'.obj ((DrinfeldCenter.forget T.wall.carrier).obj (T.functor.obj p)) ≅
      (DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
        ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj p) := fun p => e'.app p
  -- in the twisted defect `z ⊠ 1` is `σ z ⊠ 1`, hence `1 ⊠ σ z`
  let j : (DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj (σ.obj z, 𝟙_ _)) ≅
      (DrinfeldCenter.forget S.wall.carrier).obj (S.functor.obj (σ.obj (𝟙_ _), σ.obj z)) :=
    E.preimageIso (cS _ ≪≫ regularCanonicalIso A (σ.obj z) ≪≫ (cS _).symm) ≪≫
      (DrinfeldCenter.forget S.wall.carrier).mapIso
        (S.functor.mapIso (Iso.prod u₁.symm (Iso.refl _)))
  let l : (DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
        ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj (z, 𝟙_ _)) ≅
      (DrinfeldCenter.forget (FinBimodCat.regular A).oppositeEndCat).obj
        ((FinBimodCat.regular A).oppositeEndCentreFunctor.obj (𝟙_ _, σ.obj z)) :=
    (cT _).symm ≪≫ E'.mapIso (i z (𝟙_ _) ≪≫ R.mapIso j ≪≫ (i (𝟙_ _) (σ.obj z)).symm) ≪≫ cT _
  exact ⟨(DrinfeldCenter.forget A.carrier).mapIso ((ρ_ z).symm ≪≫
    (regularCanonicalEvalIso A z (𝟙_ _)).symm ≪≫
      (RegularEnd.evalUnit (k := k) (C := A.carrier)).mapIso l ≪≫
        regularCanonicalEvalIso A (𝟙_ _) (σ.obj z) ≪≫ λ_ (σ.obj z)).symm⟩

end DefectTQFT
