/-
The comparison of a complete space with its homotopy bicategory.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelBicat
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedIdentity
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedComposition
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedIdentity

/-!
# The homotopy bicategory receives a complete space

An object of a complete space gives its mark, an arrow the 1-morphism over it. The image of an
identity arrow is invertible and isomorphic to its square, hence isomorphic to the identity.

* `BraidedDualizability.Reading.nonempty_iso_id_markedHom_idHom`
* `BraidedDualizability.Reading.markedComparison`
-/

noncomputable section

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)

/-- The 1-morphism of an identity arrow is isomorphic to the identity. -/
theorem nonempty_iso_id_markedHom_idHom (x : X.Obj) :
    Nonempty ((markedHom hX x x).obj (hoCat.mk (X.idHom x)) ≅ 𝟙 (markedObj hX x)) := by
  refine nonempty_iso_id_of_idempotent (isInvertible_markedHom_idHom hX x)
    ((markedCompIsoApp hX _ _).symm ≪≫ (markedHom hX x x).mapIso ?_)
  have e₁ : (hoCat.map (X.compFirst x x x)).obj (hoCat.mk (X.idComp x)) = hoCat.mk (X.idHom x) :=
    congrArg hoCat.mk (compFirst_idComp X x)
  have e₂ : (hoCat.map (X.compSecond x x x)).obj (hoCat.mk (X.idComp x)) = hoCat.mk (X.idHom x) :=
    congrArg hoCat.mk (compSecond_idComp X x)
  have e₃ : (hoCat.map (X.compComposite x x x)).obj (hoCat.mk (X.idComp x)) =
      hoCat.mk (X.idHom x) :=
    congrArg hoCat.mk (compComposite_idComp X x)
  exact (compFunctor hX x x x).mapIso ((eqToIso e₁.symm).prod (eqToIso e₂.symm)) ≪≫
    (compFunctorIso hX x x x).app (hoCat.mk (X.idComp x)) ≪≫ eqToIso e₃

/-- The comparison of a complete space with its homotopy bicategory. -/
def markedComparison : Comparison hX (levelHomotopyBicat hX.1.1) where
  obj := markedObj hX
  hom := markedHom hX
  full := full_markedHom hX
  faithful := faithful_markedHom hX
  idIso x := (nonempty_iso_id_markedHom_idHom hX x).some
  compIso := markedCompIsoApp hX
  compIso_natural := markedCompIso_natural hX

end BraidedDualizability.Reading

end
