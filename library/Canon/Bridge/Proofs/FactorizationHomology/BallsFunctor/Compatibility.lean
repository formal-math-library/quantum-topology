import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.HomSpaces
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.DiscsAndOpens
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension

/-!
# Compatibility of the functors to families of pieces

The maps on spaces of morphisms of the functors from little discs and from discs and open subsets
to families of pieces are those shown to be weak equivalences.  The piece of the whole manifold
is the manifold itself.

## Main results

* `Canon.LittleDiscs.toFrFam_map`, `Canon.DiscsAndOpens.toFrFam_map_discs`,
  `Canon.DiscsAndOpens.toFrFam_map_embedding`.
* `Canon.FramedSubmanifold.openPiece_top`.
-/

open CategoryTheory Opposite Simplicial TopologicalSpace
open FactorizationHomology (FrFam FrOp)

noncomputable section

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

namespace LittleDiscs

/-- The functor from little discs is the map to the morphisms of balls. -/
theorem toFrFam_map (X Y : LittleDiscs n) :
    (toFrFam n).map X Y = toBallsHom n X.index Y.index :=
  rfl

end LittleDiscs

namespace DiscsAndOpens

/-- On discs the functor is the map to the morphisms of balls. -/
theorem toFrFam_map_discs (X Y : SegalGamma) (d : SimplexCategoryᵒᵖ)
    (f : RectilinearFamily n X Y d.unop.len) :
    ((toFrFam M L hL).map (of (.inl X)) (of (.inl Y))).app d (DiscsAndOpensHom.discs f) =
      (LittleDiscs.toBallsHom n X Y).app d f :=
  rfl

/-- From discs to open subsets the functor is the map to the morphisms of pieces. -/
theorem toFrFam_map_embedding (X : SegalGamma) (U : OpenTuple M.carrier) :
    (toFrFam M L hL).map (of (.inl X)) (of (.inr U)) = toPiecesHom M L hL X U :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
    cases f
    rfl

end DiscsAndOpens

namespace FramedSubmanifold

/-- The piece of all of a framed submanifold is the framed submanifold. -/
theorem openPiece_top (M : FramedSubmanifold n E) :
    M.openPiece L hL ⊤ = M.toFramedManifold L hL :=
  FactorizationHomology.FramedManifold.ext (Set.ext fun _ ↦
    ⟨fun ⟨⟨_, p, _, rfl⟩, w, h⟩ ↦ ⟨p, w, h⟩, fun ⟨p, w, h⟩ ↦ ⟨⟨p.1, p, trivial, rfl⟩, w, h⟩⟩)

end FramedSubmanifold

end Canon
