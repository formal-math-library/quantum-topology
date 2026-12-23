import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.RoundTrip
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Loops.Gamma
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant
import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant.OneIndex
import Canon.HigherCat.NFoldLooping
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.LoopsAtUnit

/-!
# Classifying diagrams and renamed directions

The classifying diagrams of a quasicategory in the two libraries agree, and the one is injectively
fibrant as the other is. A functor on Segal's category, read as a diagram and back, is itself with
its directions renamed.

## Main definitions and results

* `HigherBord.classifyingDiagramIso`
* `HigherBord.isInjectivelyFibrant_classifyingDiagram`
* `HigherBord.toRenumbered`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherBord

/-- The two classifying diagrams of a quasicategory agree. -/
noncomputable def classifyingDiagramIso (C : SSet.{u}) [SSet.Quasicategory C] :
    Canon.classifyingDiagram C ≅
      ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙ InfinityCat.classifyingDiagram C :
        NUpleSimplicialSpace.{u} 1) :=
  NatIso.ofComponents (fun _ ↦
    { hom := SSet.Subcomplex.homOfLE (InfinityCat.core_eq_core _).ge
      inv := SSet.Subcomplex.homOfLE (InfinityCat.core_eq_core _).le })
    fun _ ↦ rfl

/-- The classifying diagram of a quasicategory is injectively fibrant. -/
theorem isInjectivelyFibrant_classifyingDiagram (C : SSet.{u}) [SSet.Quasicategory C] :
    Canon.IsInjectivelyFibrant (Canon.classifyingDiagram C) :=
  isInjectivelyFibrant_of_iso (classifyingDiagramIso C).symm
    InfinityCat.isInjectivelyFibrant_classifyingDiagram_oneIndex

variable {n : ℕ}

/-- A functor on Segal's category, read as a diagram and back, with its directions renamed. -/
noncomputable def toRenumbered (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    ofGammaSpaceCast (toGammaSpace T) ≅ T ⋙ renumberFunctor n :=
  Functor.isoWhiskerRight (fromToGammaSpace T) (castIndex (Nat.add_comm n 1))

end HigherBord
