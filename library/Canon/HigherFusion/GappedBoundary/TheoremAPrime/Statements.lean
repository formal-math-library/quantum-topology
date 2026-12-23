/-
A theory with a nonzero topological boundary is a Turaev–Viro theory.
-/
import Canon.Bordism.Higher.SignedPoint
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory
import Canon.TensorCat.Modular

/-!
# Freed and Teleman's Theorem A′

* `HigherFusion.turaevViro_of_nonzero_boundary`: Theorem A′.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- Theorem A′ of Freed and Teleman. Let `C` be a symmetric monoidal 3-category whose fully
dualizable part contains `Fus` as a full sub-3-category. Every fusion category is then an algebra
object in the endomorphisms of the unit. Let `C` be moreover fusion tensor cocomplete, and `F` a
framed theory in `C` whose part in dimensions 1, 2, 3 is a Reshetikhin–Turaev theory: `F(S⁰)`, the
product of its values at the two points, is equivalent to a fusion category, and the value of `F`
at the bounding circle, a complex linear category, is a modular tensor category. Then for every
nonzero boundary theory the endomorphisms of its value at the point form a fusion category `Φ`;
`Φ` has a Turaev–Viro theory, of value `Φ` at the positive point; and `F` is equivalent to it, the
boundary theory being carried to one whose value at the point is `Φ` as a module category over
itself: the restriction of that equivalence of boundary theories to the bulk compares `F` with the
new theory.

Convention: p.9 is in the context of Theorem A; by p.8 its (a), F(S⁰) fusion, and (b) express that F in dimensions 1–3 is RT, so both are assumed, (b) modular; values are then linear (1.23); End is in C^fd, by composition; 1 → Φ is Φ as Vect–Φ bimodule; C is small complete 3-fold Segal; β extends to boundaries.

First proved or stated (we believe): Freed, Teleman (2021), Gapped boundary theories in three dimensions.
See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.9

Catalogue: qt-thm-w-freedteleman-theorem-a-a-3d-theory-with-a-nonzer -/
theorem turaevViro_of_nonzero_boundary :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      (∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        E.IsAlgebraObjectAtUnit Φ) ∧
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
          E.IsCircleValue F B →
            (∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ) →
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

end HigherFusion
