/-
Monoidal pseudofunctors on classes of 1-morphisms.
-/
import Canon.Lemmas.StatementNotions.OneObjectReading
import Canon.Lemmas.StatementNotions.Tricategory.DeloopingClasses
import Canon.Lemmas.StatementNotions.Trifunctor.Classes
import Canon.StatementNotions.MonoidalPseudofunctor
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.ReadingPairing

/-!
# Monoidal pseudofunctors on classes of 1-morphisms

The objects and the classes of 1-morphisms of a symmetric monoidal 3-fold Segal space form a
monoidal category. On it, a monoidal pseudofunctor to the homotopy 2-category of a dicategory object
is a monoidal functor.

## Main results

* `FieldTheoryResults.nonempty_monoidal_classFunctor`
-/

open CategoryTheory Bicategory HigherCat HigherCat.SegalDiagram StatementNotions
open StatementNotions.HomotopyTwoCategory

noncomputable section

namespace FieldTheoryResults

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hT : IsSymmetricMonoidalComplete T)
  {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}

/-- The classes of the values of 1-morphisms. -/
abbrev classFunctor (F : Bicat.of (OneBicat hT) ⥤ᵖ HomotopyTwoCategory C) :
    gammaLevel (classes hT) 1 ⥤ DeloopingClasses C :=
  HomotopyOneCategory.map F

/-- **A monoidal pseudofunctor is a monoidal functor on classes of 1-morphisms.** -/
theorem nonempty_monoidal_classFunctor {F : Bicat.of (OneBicat hT) ⥤ᵖ HomotopyTwoCategory C}
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) :
    letI := (segalDiagram_classes hT).monoidalCategory
    Nonempty (classFunctor hT F).Monoidal := by
  obtain ⟨M, h⟩ := hM
  obtain rfl := eq_of_heq h
  let S : SimplexReading (oneLabel ⋙ classes hT) (TricategoryClasses (delooping C)) := M.classes
  exact S.nonempty_monoidal (segalDiagram_classes hT)

end FieldTheoryResults
