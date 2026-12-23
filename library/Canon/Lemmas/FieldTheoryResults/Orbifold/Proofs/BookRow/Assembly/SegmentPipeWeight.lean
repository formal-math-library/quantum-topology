/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.WeightLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CrossWeights

/-!
# The weights of a slit on its pipe

The turned flip at a slot carries the weight of the first sheet of a dual line to that of the
second.  So the weights of the two halves of a slit go through the map of a segment to the
endomorphism of the weight on the pipe.

## Main definitions

* `FieldTheoryResults.Orbifold.slitWeights`: the weights of the two halves of a slit on a segment.

## Main results

* `FieldTheoryResults.Orbifold.segmentMap_slitWeights`: they become the weight of the pipe.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT (cupPair capPair)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory linePairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The weights of the halves of a slit**, on the inner lines of a segment. -/
def slitWeights (S : C) : pipeStrands D S ⟶ pipeStrands D S :=
  (D.T ◁ ((D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ (D.weightAt 0)ᘁ)) ▷ (D.Tᘁ : C)

/-- **The turned flip at a slot exchanges the weights of the sheets** of the inner dual line. -/
theorem weightAt_dualFlip :
    (D.weightAt 0)ᘁ ▷ (D.Tᘁ : C) ≫ dualFlip D D.vertexBar =
      dualFlip D D.vertexBar ≫ (D.weightAt 1)ᘁ ▷ (D.Tᘁ : C) := by
  rw [← halfTurn_eq_dualFlip]
  have h : D.T ◁ D.weightAt 1 ≫ D.vertexBar = D.vertexBar ≫ D.T ◁ D.weightAt 0 := by
    simp only [weightAt_eq_sheetWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [sheetSecond_vertexBar, reassoc_of% sheetSecond_vertexBar D]
  have l : (D.weightAt 0)ᘁ ▷ (D.Tᘁ : C) ≫ halfTurn θ D.T D.vertexBar =
      halfTurn θ D.T (D.vertexBar ≫ D.T ◁ D.weightAt 0) := by
    symm
    refine (congrArg (fun s => BookPicture.turnRight s (cupPair θ D.T true) (capPair θ D.T true))
      (turnRight_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T) D.vertexBar _ _
        (D.weightAt 0))).trans ?_
    exact turnRight_precomp_turned (rightTurn θ D.T D.vertexBar) _ _
      (capPair_signedEnd θ (D.weightAt 0) true)
  have r := halfTurn_legs θ D.vertexBar (D.weightAt 1) (𝟙 D.T)
  simp only [id_whiskerRight, Category.id_comp] at r
  refine l.trans ((congrArg (halfTurn θ D.T) h.symm).trans (r.symm.trans ?_))
  refine congrArg (halfTurn θ D.T D.vertexBar ≫ ·) ?_
  change (D.weightAt 1)ᘁ ⊗ₘ (𝟙 D.T)ᘁ = _
  rw [rightAdjointMate_id, tensorHom_id]

variable [IsIdempotentComplete C]

/-- **The weights of a slit become the weight of its pipe.** -/
theorem segmentMap_slitWeights (S : C) :
    slitWeights D S ≫ segmentMap D S =
      segmentMap D S ≫ (weightEndo (pipeHomEquiv D S)).1 := by
  let d := (D.sheetWeight 0).invᘁ
  let o := (outerWeight D).hom
  let b := (D.weightAt 0)ᘁ
  let c := (D.weightAt 1)ᘁ
  have h₁ : slitWeights D S ≫ ((o ▷ innerPipe D S ⊗ₘ d) ≫
        onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar)) =
      ((o ▷ innerPipe D S ⊗ₘ d) ≫ onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar)) ≫
        pipeWeight D S := by
    have e : b ▷ (D.Tᘁ : C) ≫ dualFlip D D.vertexBar =
        dualFlip D D.vertexBar ≫ c ▷ (D.Tᘁ : C) := weightAt_dualFlip D
    have pass : ∀ x : (D.Tᘁ : C) ⟶ (D.Tᘁ : C),
        (D.T ◁ ((D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ x)) ▷ (D.Tᘁ : C) ≫
            (o ▷ innerPipe D S ⊗ₘ d) =
          (o ▷ innerPipe D S ⊗ₘ d) ≫
            (D.T ◁ ((D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ x)) ▷ (D.Tᘁ : C) := fun x => by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, whisker_exchange]
      simp
    unfold slitWeights pipeWeight
    rw [reassoc_of% pass, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [onTail]
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ ((D.weightAt 1 ▷ S) ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ≫
          (D.T ⊗ S) ◁ (b ▷ (D.Tᘁ : C) ≫ dualFlip D D.vertexBar)) ⊗≫ 𝟙 _ := by
        simp only [b]; monoidal
      _ = _ := by
        rw [e, MonoidalCategory.whiskerLeft_comp (D.T ⊗ S), ← whisker_exchange_assoc]
        simp only [c]; monoidal
  have gen : ∀ {P Q R R' : C} {h : P ⟶ P} {f : P ⟶ Q} {g : Q ⟶ R} {h' : R ⟶ R} {p : R ⟶ R'}
      {E : R' ⟶ R'}, h ≫ f ≫ g = (f ≫ g) ≫ h' → h' ≫ p = p ≫ E →
      h ≫ f ≫ g ≫ p = (f ≫ g ≫ p) ≫ E := fun e₁ e₂ => by
    simp only [Category.assoc] at e₁ ⊢
    rw [reassoc_of% e₁, e₂]
  exact gen h₁ (pipeWeight_proj D S)

end FieldTheoryResults.Orbifold

end
