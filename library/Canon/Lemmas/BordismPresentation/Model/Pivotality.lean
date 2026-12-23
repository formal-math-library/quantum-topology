/-
The Pivotality relations as the cancellation of the two legs of a bubble.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Model.RigidityReversal

/-!
# Pivotality from the cancellation of the legs

In a Pivotality relation the bubble with `μ†` followed by `μ` on one leg is the composite of two
halves: `ε†` followed by the cut of the leg by `μ†`, and the tube of `μ` on that leg followed by
`ε`.  So the relation says that the second half undoes the first, and in a bicategory of bordisms
this is the cancellation of a handle pair.

## Main definitions

* `BordismPresentation.Model.firstLegOpen`, `BordismPresentation.Model.firstLegClose`,
  `BordismPresentation.Model.secondLegOpen`, `BordismPresentation.Model.secondLegClose`: the
  halves.

## Main results

* `BordismPresentation.Model.bubble_muLoop_first`, `BordismPresentation.Model.bubble_muLoop_second`:
  the bubbles are the composites of the halves.
* `BordismPresentation.Model.pivotalityLaw_iff`: Pivotality says that the halves cancel.
* `BordismPresentation.Model.CellReversal.pivotalityLaw`: it is enough that each closing half is
  invertible with its reversal as inverse.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Model

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- `ε†` followed by `μ†` on the first leg: from the identity of `A` to the bubble whose first
leg is cut into a cap and a cup. -/
def firstLegOpen : 𝟙 D.obj ⟶
    D.comul ≫ N.monoidal.tensorHom (D.counit ≫ D.unit) (𝟙 D.obj) ≫ D.mul :=
  D.epsilonDagger ⊗≫ D.comul ◁ ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
    tensorMap₂ N.monoidal.tensor D.muDagger (𝟙 (𝟙 D.obj))) ▷ D.mul ⊗≫ 𝟙 _

/-- `μ` on the first leg followed by `ε`: the closing of the bubble whose first leg is cut. -/
def firstLegClose :
    D.comul ≫ N.monoidal.tensorHom (D.counit ≫ D.unit) (𝟙 D.obj) ≫ D.mul ⟶ 𝟙 D.obj :=
  𝟙 _ ⊗≫ D.comul ◁ (tensorMap₂ N.monoidal.tensor D.mu (𝟙 (𝟙 D.obj)) ≫
    (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ⊗≫ D.epsilon

/-- `ε†` followed by `μ†` on the second leg. -/
def secondLegOpen : 𝟙 D.obj ⟶
    D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (D.counit ≫ D.unit) ≫ D.mul :=
  D.epsilonDagger ⊗≫ D.comul ◁ ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.muDagger) ▷ D.mul ⊗≫ 𝟙 _

/-- `μ` on the second leg followed by `ε`. -/
def secondLegClose :
    D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (D.counit ≫ D.unit) ≫ D.mul ⟶ 𝟙 D.obj :=
  𝟙 _ ⊗≫ D.comul ◁ (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.mu ≫
    (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ⊗≫ D.epsilon

/-- The bubble with `μ†` followed by `μ` on the first leg opens and closes that leg. -/
theorem bubble_muLoop_first :
    D.bubble (D.muDagger ≫ D.mu) (𝟙 _) = firstLegOpen D ≫ firstLegClose D := by
  have h : tensorMap₂ N.monoidal.tensor (D.muDagger ≫ D.mu) (𝟙 (𝟙 D.obj)) =
      tensorMap₂ N.monoidal.tensor D.muDagger (𝟙 (𝟙 D.obj)) ≫
        tensorMap₂ N.monoidal.tensor D.mu (𝟙 (𝟙 D.obj)) := by
    rw [← tensorMap₂_comp, Category.id_comp]
  rw [ModularObjectData.bubble, firstLegOpen, firstLegClose, h]
  simp only [bicategoricalComp, Bicategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  bicategory

/-- The bubble with `μ†` followed by `μ` on the second leg opens and closes that leg. -/
theorem bubble_muLoop_second :
    D.bubble (𝟙 _) (D.muDagger ≫ D.mu) = secondLegOpen D ≫ secondLegClose D := by
  have h : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (D.muDagger ≫ D.mu) =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.muDagger ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.mu := by
    rw [← tensorMap₂_comp, Category.id_comp]
  rw [ModularObjectData.bubble, secondLegOpen, secondLegClose, h]
  simp only [bicategoricalComp, Bicategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  bicategory

/-- **Pivotality is the cancellation of the legs**: the two relations say that on either leg the
closing half undoes the opening half. -/
theorem pivotalityLaw_iff :
    D.PivotalityLaw ↔ firstLegOpen D ≫ firstLegClose D = 𝟙 _ ∧
      secondLegOpen D ≫ secondLegClose D = 𝟙 _ := by
  rw [ModularObjectData.PivotalityLaw, bubble_muLoop_first, bubble_muLoop_second]

/-- If on each leg the opening half is an isomorphism whose inverse is the closing half, then
Pivotality holds. -/
theorem pivotalityLaw_of_iso
    (h₁ : ∃ e : 𝟙 D.obj ≅ D.comul ≫ N.monoidal.tensorHom (D.counit ≫ D.unit) (𝟙 D.obj) ≫ D.mul,
      e.hom = firstLegOpen D ∧ e.inv = firstLegClose D)
    (h₂ : ∃ e : 𝟙 D.obj ≅ D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (D.counit ≫ D.unit) ≫ D.mul,
      e.hom = secondLegOpen D ∧ e.inv = secondLegClose D) : D.PivotalityLaw := by
  obtain ⟨e, he, he'⟩ := h₁
  obtain ⟨f, hf, hf'⟩ := h₂
  exact (pivotalityLaw_iff D).2 ⟨by rw [← he, ← he', e.hom_inv_id],
    by rw [← hf, ← hf', f.hom_inv_id]⟩

namespace CellReversal

variable (R : CellReversal N)

/-- A reversal which exchanges `μ` with `μ†` and `ε` with `ε†` exchanges the two halves on the
first leg. -/
theorem rev_firstLegClose (hμ : R.rev D.mu = D.muDagger)
    (hε : R.rev D.epsilon = D.epsilonDagger) :
    R.rev (firstLegClose D) = firstLegOpen D := by
  simp only [firstLegClose, firstLegOpen, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    R.rev_comp, R.rev_id, R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_leftUnitor,
    R.rev_tensorMap₂, R.rev_tensorIdIso, hμ, hε]
  bicategory

/-- A reversal which exchanges `μ` with `μ†` and `ε` with `ε†` exchanges the two halves on the
second leg. -/
theorem rev_secondLegClose (hμ : R.rev D.mu = D.muDagger)
    (hε : R.rev D.epsilon = D.epsilonDagger) :
    R.rev (secondLegClose D) = secondLegOpen D := by
  simp only [secondLegClose, secondLegOpen, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    R.rev_comp, R.rev_id, R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_leftUnitor,
    R.rev_tensorMap₂, R.rev_tensorIdIso, hμ, hε]
  bicategory

/-- **Reduction of the Pivotality relations.**  If the reversal exchanges `μ` with `μ†` and `ε`
with `ε†`, and on each leg the closing half is invertible with its reversal as inverse, then the
Pivotality relations hold. -/
theorem pivotalityLaw (hμ : R.rev D.mu = D.muDagger) (hε : R.rev D.epsilon = D.epsilonDagger)
    (h₁ : ∃ φ : _ ≅ _, φ.hom = firstLegClose D ∧ φ.inv = R.rev (firstLegClose D))
    (h₂ : ∃ φ : _ ≅ _, φ.hom = secondLegClose D ∧ φ.inv = R.rev (secondLegClose D)) :
    D.PivotalityLaw := by
  obtain ⟨φ, a, a'⟩ := h₁
  obtain ⟨ψ, b, b'⟩ := h₂
  rw [rev_firstLegClose D R hμ hε] at a'
  rw [rev_secondLegClose D R hμ hε] at b'
  exact pivotalityLaw_of_iso D ⟨φ.symm, a', a⟩ ⟨ψ.symm, b', b⟩

end CellReversal

end BordismPresentation.Model
