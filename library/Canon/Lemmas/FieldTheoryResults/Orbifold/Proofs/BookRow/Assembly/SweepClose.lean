/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterSweep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.PipeSlots
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction

/-!
# The row at rest closed onto the product of the pipes

In the order of the sweep the turned flips at the gaps leave between two dual lines at the left
end and two lines at the right end one segment for each slot, around the object of its strand at
rest.  The segments map with their weights to the pipes and these, glued from the right end, to
the product of the pipes in `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.segmentMap`: a segment with its weights onto its pipe.
* `FieldTheoryResults.Orbifold.glueStrands`: a segment glued to what the others map to.
* `FieldTheoryResults.Orbifold.segmentsClose`, `gapsClose`: the segments and gaps of the sweep closed.
* `FieldTheoryResults.Orbifold.rowClose`: the row at rest closed.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj)
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  [IsIdempotentComplete C]

/-- **A segment with its weights onto its pipe**: the outer weight on the first line and the
inverse weight of the first sheet on the last. -/
def segmentMap (S : C) : pipeStrands D S ⟶ (pipeObject D S).X :=
  ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).invᘁ) ≫ segmentProj D S

/-- The strands of a segment before others, bracketed. -/
def strandsIso (S R : C) :
    D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ R)))) ≅ pipeStrands D S ⊗ R :=
  whiskerLeftIso D.T ((α_ D.T S _).symm ≪≫ (α_ (D.T ⊗ S) (D.Tᘁ : C) _).symm) ≪≫
    (α_ D.T (innerPipe D S) _).symm ≪≫ (α_ _ (D.Tᘁ : C) R).symm

/-- **A map of the strands of a segment to an object glued to the object that the others map
to.** -/
def glueStrands {S R W : C} {P Z : D.CrossingObject} (π : pipeStrands D S ⟶ P.X)
    (q : R ⟶ Z.X ⊗ W) :
    D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ R)))) ⟶ (P ⊗ Z).X ⊗ W :=
  (strandsIso D S R).hom ≫ (π ⊗ₘ q) ≫ (α_ P.X Z.X W).inv ≫ pairProj P Z ▷ W

/-- **The segments of a sweep closed**, after the first gap: each with the gap to its right, glued
to the lines at the right end and to one another. -/
def segmentsClose : ∀ {n : ℕ} (sl : Fin n → C),
    D.T ⊗ listObj sweepObj (gapsTail D.T sl) ⟶
      (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))
  | 0, _ => coLeft (A := D.A) (actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C))
  | _ + 1, sl =>
    D.T ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
      glueStrands D (segmentMap D ((sl 0)ᘁ : C)) (segmentsClose fun s => sl s.succ)

/-- **The gaps and segments of a sweep closed**, behind the left corner. -/
def gapsClose {n : ℕ} (sl : Fin n → C) :
    listObj sweepObj (gapsWord D.T sl) ⟶
      (D.Tᘁ : C) ⊗ ((slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))) :=
  couponFront (leftTurn θ D.T (sideVertex D)) _ ≫ (D.Tᘁ : C) ◁ segmentsClose D sl

/-- **The row at rest closed onto the product of the pipes** between two dual lines and two
lines. -/
def rowClose {n : ℕ} (sl : Fin n → C) :
    listObj signedObj (rowWord D.T sl) ⟶ (D.Tᘁ : C) ⊗
      ((D.Tᘁ : C) ⊗ ((slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) :=
  sweepMap D.T sl ≫ (D.Tᘁ : C) ◁ gapsClose D sl

end FieldTheoryResults.Orbifold

end
