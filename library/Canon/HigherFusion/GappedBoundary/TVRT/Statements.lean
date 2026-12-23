/-
Turaev–Viro and Reshetikhin–Turaev theories through the Drinfeld centre.
-/
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.CircleTheory
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.HigherFusion.GappedBoundary.CircleValue.ReshetikhinTuraev
import Canon.HigherFusion.GappedBoundary.CocentreModule
import Canon.HigherFusion.GappedBoundary.NonBoundingValue
import Canon.HigherFusion.GappedBoundary.TVRT
import Canon.HigherFusion.GappedBoundary.TVRT.SameTruncation
import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.Nondegenerate
import Canon.TensorCat.Pivotal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Turaev–Viro / Reshetikhin–Turaev correspondence

* `HigherFusion.turaevViro_reshetikhinTuraev_correspondence`: the values of a Turaev–Viro theory
  at the two framed circles, its truncation, and theories that are no truncations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat

noncomputable section

namespace HigherFusion

/-- The correspondence of Turaev–Viro and Reshetikhin–Turaev theories through the Drinfeld centre,
after Freed and Teleman. Let `T` be a framed theory with values in `Fus`, realised inside a
symmetric monoidal 3-category `C` that contains `Fus` in its fully dualizable part, and let `Φ` be
its value at the positive point. Then the value of `T` at the bounding circle is a braided category
`B`, braided equivalent to the Drinfeld centre of `Φ`, and it is modular, that is, a non-degenerate
braided fusion category (`TensorCat.isNondegenerate_iff_isModular`), precisely when `Φ` is
indecomposable, as `Φ` is if its unit object is simple
(`FurtherTheorems.CentreMonoidality.isIndecomposableMultifusion_of_isFusion`; for a direct sum the
value is not modular, `HigherFusion.exists_turaevViroTheory_forall_not_isNondegenerate`); the
endomorphisms of the unit of `Fus` are the finite semisimple categories
(`Supplements.nonempty_fullyFaithfulLoopMap`), and for every such identification the truncation of
`T` is a Reshetikhin–Turaev theory whose value at the bounding circle is this `B`, the disc giving
the unit object; the product and the braiding of `B` belong to the truncation too, as every
Turaev–Viro theory with the same truncation has the braided category `B` at the bounding circle; the
value of `T` at the non-bounding circle is equivalent to the Drinfeld cocentre of `Φ` and is a
module category over `B`, central objects acting on the cocentre by tensoring,
an action that is not compared with one given by surfaces between the circles; and it is equivalent
to `B` when `Φ` is spherical. By contrast there is a Reshetikhin–Turaev theory whose value at the
bounding circle is a modular fusion category and is the Drinfeld centre of no fusion category, not
even as a linear category with a unit object. A 3-category `C` as above exists
(`HigherFusion.exists_isNCategory_fusEmbedding`), and every fusion category is the value at the
point of such a `T` (`FieldTheoryResults.TVRT.exists_theoryIn_isObjValue`).

Convention: modular: non-degenerate braided fusion, false if Φ is a sum; Fus: any model (exists_isNCategory_fusEmbedding); RT theory: any functor (1.1), its S¹_b-value read in Cat_ℂ, disc as unit; braiding: T's in (1), (2), as End(id) at the point, free in (5), where no choice is a centre; action: the centre's. In (2) the same for every T' with the truncation of T.

First proved or stated (we believe): Freed, Teleman (2021), Gapped boundary theories in three dimensions; Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories (values at the circles).
See more: freed-teleman-gapped-boundary-3d p.6
See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.8

Catalogue: qt-prop-turaev-viro-reshetikhin-turaev-correspondence-via-the-drinfe -/
theorem turaevViro_reshetikhinTuraev_correspondence :
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        ∀ T : TVRT.TuraevViroTheory E,
          E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)) →
          ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
            (_ : MonoidalCategory B) (_ : BraidedCategory B),
            (E.IsCircleValue (E.theoryIn T) B ∧ IsCentreOf B Φ ∧
              (TensorCat.IsNondegenerate ℂ B ↔ IsIndecomposableMultifusion ℂ Φ.carrier)) ∧
            (Nonempty (FullyFaithfulLoopMap T) ∧ (∀ J : FullyFaithfulLoopMap T,
              J.catC.IsPointedCircleValue (truncationIn T J) B (𝟙_ B)) ∧
              ∀ T' : TVRT.TuraevViroTheory E, HaveSameTruncation T T' →
                E.IsCircleValue (E.theoryIn T') B) ∧
            ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A),
              E.IsNonBoundingCircleValue (E.theoryIn T) A ∧ (∃ m, IsCocentreModule B A Φ m) ∧
                ∀ [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier]
                  [IsSpherical Φ.carrier],
                  ∃ (S : A ⥤ B) (_ : S.Additive), S.Linear ℂ ∧ S.IsEquivalence) ∧
    ∃ (Z : FurtherNotions.ReshetikhinTuraevTheory) (B : Type 1) (_ : Category.{0} B)
      (_ : Preadditive B) (_ : Linear ℂ B) (_ : MonoidalCategory B) (_ : BraidedCategory B),
      (TensorCat.IsNondegenerate ℂ B ∧ Z.catC.IsPointedCircleValue Z.functor B (𝟙_ B)) ∧
        ∀ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ →
          ¬ Z.catC.IsPointedCircleValue Z.functor (DrinfeldCenter Φ.carrier) (𝟙_ _) :=
  sorry

end HigherFusion

end
