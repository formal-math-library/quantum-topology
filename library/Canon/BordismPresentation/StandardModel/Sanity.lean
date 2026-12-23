/-
Tests of the predicate of being a standard model of the anomaly-free modular presentation.
-/
import Canon.BordismPresentation.StandardModel
import Canon.Bordism.CircleCells.Sanity
import Canon.Lemmas.BordismPresentation.EmptyModel
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Tests of `IsStandardModel`

The values of a standard model on the generators themselves are those which the predicate on
data describes: the circle, a pair of pants with its reverse and a disc with its reverse, the
handle attachments and the cells of a circle pseudomonoid, a formal inverse having the inverse
class, and a twist which is no identity.  The model built from anomaly-free data is standard
exactly when the data are standard values.  The model by empty manifolds is not standard.
-/

namespace BordismPresentation.StandardModelSanity

open CategoryTheory Bicategory BordismB

variable {φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}

/-- The generating object of a standard model is the circle. -/
theorem obj_eq (h : IsStandardModel φ) : φ.obj PUnit.unit = circle :=
  h.1

/-- In a standard model the handle attachments at the pants and the copants are the values of
`η`, `ε` and their daggers. -/
theorem pants_handles (h : IsStandardModel φ) :
    AreFoldedHandles (φ.hom .pants) (φ.hom .copants) (φ.hom₂ .eta) (φ.hom₂ .epsilon)
      (φ.hom₂ .etaDagger) (φ.hom₂ .epsilonDagger) :=
  h.2.2.1

/-- In a standard model the handle attachments at the cup and the cap are the values of `ν`,
`μ` and their daggers. -/
theorem cup_handles (h : IsStandardModel φ) :
    AreFoldedHandles (φ.hom .cup) (φ.hom .cap) (φ.hom₂ .nu) (φ.hom₂ .mu)
      (φ.hom₂ .nuDagger) (φ.hom₂ .muDagger) :=
  h.2.2.2

/-- In a standard model the cells of a circle pseudomonoid are the values of the pants, the cup,
`α`, `λ`, `ρ`, `β` and `θ`, and a formal inverse has the inverse class as value. -/
theorem circle_cells (h : IsStandardModel φ) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = φ.obj PUnit.unit ∧
        HEq P.mul (φ.hom .pants) ∧ HEq P.one (φ.hom .cup) ∧
        HEq P.assoc.hom (φ.hom₂ .alpha) ∧ HEq P.leftUnit.hom (φ.hom₂ .lam) ∧
        HEq P.rightUnit.hom (φ.hom₂ .rho) ∧ HEq P.braid.hom (φ.hom₂ .beta) ∧
        HEq P.twist.hom (φ.hom₂ .theta) ∧ HEq P.twist.inv (φ.hom₂ .thetaInv) := by
  obtain ⟨P, hP, hc, hm, ho, ha, hl, hr, hb, ht⟩ := h.2.1
  rcases P with ⟨⟨C, m, one, assoc, lu, ru, _, _⟩, braid, twist, _, _, _, _⟩
  dsimp only at hc hm ho ha hl hr hb ht
  subst hc
  cases hm
  cases ho
  cases ha
  cases hl
  cases hr
  cases hb
  cases ht
  exact ⟨_, hP, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- In a standard model the value of the twist is not the identity. -/
theorem theta_ne_id (h : IsStandardModel φ) : ¬ HEq (φ.hom₂ .theta) (𝟙 (𝟙 (φ.obj PUnit.unit))) := by
  obtain ⟨P, hP, hc, -, -, -, -, -, -, ht, -⟩ := circle_cells h
  intro e
  refine CircleCellsSanity.twist_ne_id _ hP ?_
  have := ht.trans e
  revert this
  rw [← hc]
  exact fun this => eq_of_heq this

/-- The model with given anomaly-free data as values is standard exactly when the data are
standard values: nothing but the values is asked of a standard model. -/
theorem isStandardModel_modelOfData_iff {D : ModularObjectData (BordismBicat 1)}
    (hD : D.IsAnomalyFree) : IsStandardModel (modelOfData D hD) ↔ IsStandard D :=
  Iff.rfl

/-- The model of the anomaly-free modular presentation by empty manifolds and bordisms satisfies
every relation and is not standard. -/
theorem not_isStandardModel_emptyModel : ¬ IsStandardModel EmptyModel.emptyModel := fun h => by
  have hc : EmptyModel.emptyObj PUnit.unit = circle := obj_eq h
  have hz : IsEmpty (EmptyModel.emptyObj PUnit.unit).as.carrier :=
    EmptyModel.isEmpty_emptyObj PUnit.unit
  rw [hc] at hz
  exact hz.false (1 : Circle)

end BordismPresentation.StandardModelSanity
