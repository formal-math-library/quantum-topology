/-
The values of the sentences of rows of handles.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.EqNorm
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Computad
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Layers
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse

/-!
# Sentences of rows of handles

The sentence of layers of a row of handles has the tower of tori for value, and its normalisation
is an equality.

## Main results

* `Push.layeredValue_handles`, `Push.isEqNorm_handles`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalComputad (Sentence Word)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a sentence of the generators. -/
abbrev layeredValue {x y : Word PUnit.{u + 1}} (f : Sentence GeneratorHom x y) :
    x.eval (letterValue D) ⟶ y.eval (letterValue D) :=
  f.eval (letterValue D) fun g => generatorValue D g

variable {D}

/-- The sentence of a row of handles has the tower of tori for value. -/
theorem layeredValue_handles : ∀ g,
    layeredValue D (toLayered.{u} (handles g)) = tower D g
  | 0 => rfl
  | g + 1 => congrArg (torus D ≫ ·) (layeredValue_handles g)

/-- The normalisation of the sentence of a row of handles is an equality. -/
theorem isEqNorm_handles : ∀ g, Classification.IsEqNorm (N := N) (o := fun _ => D.obj)
    (val := @dataHom.{w, v, u₁, u} N D) (handles.{u} g)
  | 0 => ⟨rfl, rfl⟩
  | g + 1 => (isEqNorm_handles g).comp (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)

end BordismPresentation.Push
