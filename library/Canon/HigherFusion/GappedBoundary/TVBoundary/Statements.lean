/-
Turaev–Viro theories and their regular boundary theories.
-/
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory

/-!
# Turaev–Viro theories carry a nonzero boundary

* `HigherFusion.exists_nonzero_regularBoundaryTheory`: the theory of a fusion category `Φ` has
  value the Drinfeld centre at the bounding circle and a nonzero boundary theory given by the
  regular module.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
  CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- Turaev–Viro theories carry a nonzero topological boundary. Let `C` be a symmetric monoidal
3-category whose fully dualizable part contains `Fus` as a full sub-3-category, and let `Φ` be a
fusion category, unit not necessarily simple. The Turaev–Viro theory of `Φ`, with value `Φ` at the
positive point, exists and is unique up to equivalence. It takes the Drinfeld centre of `Φ`, as a
braided category, as its value at the bounding circle, which is unique up to braided equivalence
(`AdditionalLemmas.CircleCore.isBraidedEquivalent_of_isCircleValue`); and it has a nonzero boundary
theory whose value at the point is `Φ` as a module category over itself.

Convention: C's fully dualizable part exists by p.3 (HigherFusion.exists_isFullyDualizablePart). C is a small symmetric monoidal complete 3-fold Segal space that is a 3-category; 1 → Φ is Φ as a Vect–Φ bimodule; a boundary theory extends to bordisms with free boundary, its value up to equivalences of the two ends.

First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories [existence, Drinfeld centre as circle value]; Freed, Teleman (2021), Gapped boundary theories in three dimensions [boundary theories].
See more: freed-teleman-gapped-boundary-3d p.3
See more: freed-teleman-gapped-boundary-3d p.8
See more: freed-teleman-gapped-boundary-3d p.7

Catalogue: qt-thm-w-turaevviro-theories-carry-a-nonzero-topological -/
theorem exists_nonzero_regularBoundaryTheory :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        (∃ T, E.IsTuraevViroTheory Φ T) ∧
        (∀ T T', E.IsTuraevViroTheory Φ T →
          E.IsTuraevViroTheory Φ T' →
            IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) T T') ∧
        ∀ T, E.IsTuraevViroTheory Φ T →
          (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
              (_ : MonoidalCategory B) (_ : BraidedCategory B),
            E.IsCircleValue T B ∧ IsCentreOf B Φ) ∧
            ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
              IsFramedBoundaryTheory Zb T ∧ IsNonzeroBoundaryTheory Zb ∧
                E.IsRegularBoundaryValue Zb Φ :=
  sorry

end HigherFusion
