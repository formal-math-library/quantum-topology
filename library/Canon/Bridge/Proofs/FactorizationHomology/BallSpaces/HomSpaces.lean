import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.Simplices
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens

/-!
# Spaces of maps from discs to open subsets and morphisms of pieces

The spaces of maps from families of discs to tuples of open subsets in the category of discs and
open subsets are weakly equivalent to the spaces of morphisms from balls to open pieces.

## Main definitions

* `Canon.DiscsAndOpens.toPiecesHom`: the map.

## Main results

* `Canon.DiscsAndOpens.isWeakEquivalence_toPiecesHom`
-/

noncomputable section

open CategoryTheory Opposite Simplicial TopologicalSpace
open FactorizationHomology (FrFam)

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : FramedSubmanifold n E)
  (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)
  (X : SegalGamma) (U : OpenTuple M.carrier)

namespace DiscsAndOpens

/-- The maps from discs to a tuple are the families of discs in its members. -/
def embeddingIso : homSpace M (.inl X) (.inr U) ≅ DiscsInOpens.space M X U fun _ ↦ True where
  hom :=
    { app := fun _ ↦ ↾fun f ↦ match f with | .embedding d => ⟨d, trivial⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl }
  inv :=
    { app := fun _ ↦ ↾fun d ↦ .embedding d.1
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl
  inv_hom_id := rfl

/-- The maps from discs to a tuple as simplices of morphisms from balls to pieces. -/
def toPiecesHom : homSpace M (.inl X) (.inr U) ⟶
    TopCat.toSSet.obj (TopCat.of (SegalGamma.balls n X ⟶ U.pieces L hL)) :=
  (embeddingIso M X U).hom ≫ DiscsInOpens.toContinuousMap M X U _ ≫
    ContinuousDiscs.toHom M L hL X U _

/-- The spaces of maps from discs to tuples are weakly equivalent to those of morphisms from
balls to open pieces. -/
theorem isWeakEquivalence_toPiecesHom : IsWeakEquivalence (toPiecesHom M L hL X U) :=
  (IsWeakEquivalence.of_isIso _).comp (DiscsInOpens.isWeakEquivalence_toHom M L hL X U)

end DiscsAndOpens

end Canon
