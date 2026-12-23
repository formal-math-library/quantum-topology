/-
Theorem A′ of Freed and Teleman for an invertible value at the bounding circle: statement.
-/
import Canon.Bordism.Higher.SignedPoint
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory

/-!
# Theories with an invertible circle value and a nonzero boundary: statement

* `FurtherTheorems.GappedBoundary.turaevViro_of_invertible_circleValue`: Theorem A′ of Freed and
  Teleman, with the value at the bounding circle assumed invertible and not modular.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat HigherFusion

noncomputable section

namespace FurtherTheorems.GappedBoundary

/-- **Theorem A′ of Freed and Teleman, for an invertible circle value.** Let `C` be a symmetric
monoidal 3-category whose fully dualizable part contains `Fus` as a full sub-3-category, and let
`C` be fusion tensor cocomplete. Let `F` be a framed theory in `C` such that `F(S⁰)`, the product of
its values at the two points, is equivalent to a fusion category. Then `F` has a braided category as
value at the bounding circle; and if this is an invertible object of the Morita 4-category of
braided tensor categories, then for every nonzero boundary theory of `F` the endomorphisms, in the
fully dualizable part, of its value at the point form a fusion category `Φ`; this `Φ` has a
Turaev–Viro theory; and every Turaev–Viro theory of `Φ` is equivalent to `F`, by an equivalence that
carries the boundary theory to one whose value at the point is `Φ` as a left module category over
itself.

Convention: invertibility in Alg₂(ΩC) is read in Cat_ℂ, where F(S¹_b) lies by (1.23), through ind-completion, as ΩC need not have relative tensor products; 1 → Φ is Φ as Vect–Φ bimodule; C is small complete 3-fold Segal; End is by composition; β extends F to bordisms with free boundary.

See more: freed-teleman-gapped-boundary-3d p.9
See more: freed-teleman-gapped-boundary-3d p.7
See more: freed-teleman-gapped-boundary-3d p.8

Catalogue: qt-thm-w-part-freed-teleman-gapped-boundary-1 -/
theorem turaevViro_of_invertible_circleValue :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
        (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsFusionTensorCocomplete →
        IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
          ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
        IsFusionCat Ξ → E.IsObjValue Ξ s →
        (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
          (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B) ∧
        ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
          [BraidedCategory B],
          E.IsCircleValue F B → IsInvertibleBraidedCategory ℂ B →
          ∀ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
            IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
            ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
              (Φ : FinTensorCat.{0, 0, 1} ℂ),
              E.IsPartBoundaryValue Zb f ∧ IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f ∧
                (∃ T, E.IsTuraevViroTheory Φ T) ∧
                ∀ T, E.IsTuraevViroTheory Φ T →
                  IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) F T ∧
                    ∃ Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
                      IsEquivalentObj (symmMonoidalFun (freeBoundaryBord 2) C) Zb Zb' ∧
                        IsFramedBoundaryTheory Zb' T ∧ E.IsRegularBoundaryValue Zb' Φ :=
  sorry

end FurtherTheorems.GappedBoundary
