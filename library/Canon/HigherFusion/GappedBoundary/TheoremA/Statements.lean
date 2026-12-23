/-
A nonzero topological boundary forces the value at the bounding circle to be a Drinfeld centre.
-/
import Canon.Bordism.Higher.SignedPoint
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.HigherFusion.GappedBoundary.InvertibleBraided

/-!
# Freed and Teleman's Theorem A

* `HigherFusion.circleValue_drinfeldCenter_of_nonzero_boundary`: Theorem A.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- Theorem A of Freed and Teleman. Let `C` be a symmetric monoidal 3-category, more generally an
`(∞, 3)`-category, whose fully dualizable part contains `Fus` as a full sub-3-category, and `F` a
framed theory in `C` with `F(S⁰)`, the product of its values at the two points, equivalent to a
fusion category. Then `F` has a braided category as value at the bounding circle; and if it is
invertible in the Morita 4-category of braided tensor categories, then for every nonzero boundary
theory the endomorphisms in the fully dualizable part of its value at the point form a fusion
category `Φ` whose Drinfeld centre is equivalent to the value at the circle as a braided linear
category.

Convention: ΩC need not have relative tensor products, but by (1.23) the value at the bounding circle lies in Cat_ℂ, so invertibility is read there through ind-completion; C is small, complete 3-fold Segal; End is by composition; β is an extension to free-boundary bordisms, β(+) up to equivalences of ends.

First proved or stated (we believe): Freed, Teleman (2021), Gapped boundary theories in three dimensions.
See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.7

Catalogue: qt-thm-w-freedteleman-theorem-a-a-nonzero-topological-bou -/
theorem circleValue_drinfeldCenter_of_nonzero_boundary :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete C →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
        (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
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
              E.IsPartBoundaryValue Zb f ∧
                IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f ∧
                  IsCentreOf B Φ :=
  sorry

end HigherFusion
