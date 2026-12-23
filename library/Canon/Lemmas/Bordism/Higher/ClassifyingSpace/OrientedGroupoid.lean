/-
The levels of the bordisms with a structure for a universal orientation as classifying spaces.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedLifts
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Reindex
import Canon.Lemmas.HigherCat.SimplicialUnder

/-!
# The classifying spaces of the groupoids of oriented bordisms

The bordisms with a structure for a universal orientation map to the classifying spaces of the
simplicial groupoids of oriented bordisms, compatibly with the selection of intervals.  On each
level this map is a weak equivalence.

## Main definitions and results

* `HigherBord.PBordStr.toOrientedGroupoid hω d`
* `HigherBord.PBordStr.isWeakEquivalence_toOrientedGroupoid`
-/

open Bundle CategoryTheory HigherCat Opposite Simplicial
open AdditionalLemmas.SegalCompletion (toDiag)
open CobordismProgram.Bisimplicial (diag)
open FurtherTheory.AnimatedEquivalence (diagFlip)

noncomputable section

namespace HigherBord.PBordStr

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] {ω : ∀ x, (Fin n → E x) → SignType}

variable (n) in
/-- The chains of isomorphisms in the classifying spaces of the groupoids of oriented bordisms. -/
def orientedDiagIso (d : ℕ) : orientedNerve n d ⋙ diag ≅ orientedGroupoid n d ⋙ diagNerve :=
  Functor.isoWhiskerLeft (orientedNerve n d)
    (NatIso.ofComponents (F := diag) (G := flipFunctor _ _ _ ⋙ diag) fun W => (diagFlip W).symm) ≪≫
      Functor.isoWhiskerRight (orientedNerveIso n d) diag

/-- The bordisms with a structure for a universal orientation, in the classifying spaces of the
groupoids of oriented bordisms. -/
def toOrientedGroupoid (hω : IsUniversalOrientation ω) (d : ℕ) :
    PBordStr (EuclideanSpace ℝ (Fin n)) E n d ⟶ orientedGroupoid n d ⋙ diagNerve :=
  toOrientedNerve hω d ≫ Functor.whiskerLeft (orientedNerve n d) toDiag ≫ (orientedDiagIso n d).hom

/-- **The levels of the bordisms with a structure for a universal orientation** are the classifying
spaces of the groupoids of oriented bordisms. -/
theorem isWeakEquivalence_toOrientedGroupoid (hω : IsUniversalOrientation ω) {d : ℕ}
    (K : (Fin d → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((toOrientedGroupoid hω d).app K) := by
  rw [toOrientedGroupoid, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc]
  exact (isWeakEquivalence_toOriented_toDiag hω K).comp
    (isWeakEquivalence_of_isIso ((orientedDiagIso n d).app K).hom)

end HigherBord.PBordStr
