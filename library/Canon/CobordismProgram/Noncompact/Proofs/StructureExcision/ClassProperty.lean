import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions
import Canon.CobordismLow.Structured.Proofs.Frames.Pairing

/-!
# Conditions on frames read on classes

A condition on a member, a point of it and a labelled frame there which moving the frame and the
label by one matrix keeps is a condition at points both for labelled bordisms and for bordisms with
classes of a point, a label and a frame, where one representative of the class suffices.

## Main definitions

* `CobordismProgram.FrameCondition n L`: such conditions; `IsRotationStable`.
* `CobordismProgram.frameProperty R`, `classProperty R`: the two conditions at points.
* `CobordismProgram.labelledClassType`: classes of a point, a label and a frame.

## Main results

* `CobordismProgram.classProperty_iff_rep`: one representative suffices.
-/

open CategoryTheory Set Canon Canon.Bordism CobordismLow CobordismGeneral
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {L P : Type} [TopologicalSpace L] [TopologicalSpace P]

/-- A condition on a family of manifolds, a point of it and a labelled frame. -/
abbrev FrameCondition (n : ℕ) (L : Type) : Type :=
  ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄ ⦃a : SimplexCategory⦄ (T : BordismFamily n m k a.len),
    T.total → (Fin n → Ambient n) × L → Prop

/-- The condition for labelled bordisms, at the frame and label of the point. -/
def frameProperty (R : FrameCondition n L) : Tower.PointProperty (labelType n L) :=
  fun _ _ _ σ p ↦ R σ.family p (value σ p)

variable [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

/-- The kind of fields of classes of a point, a label and a frame. -/
abbrev labelledClassType (P L : Type) [TopologicalSpace P] [TopologicalSpace L]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] : FieldType n :=
  structureClassType n (P × L)

/-- Moving the frame and the label by one matrix keeps the condition. -/
def IsRotationStable (R : FrameCondition n L) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄ ⦃a : SimplexCategory⦄ (T : BordismFamily n m k a.len) (p : T.total)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → Ambient n) (l : L),
    R T p (v, l) → R T p (frameSMul g v, g • l)

/-- The condition for bordisms with classes, at every representative of the class. -/
def classProperty (R : FrameCondition n L) : Tower.PointProperty (labelledClassType (n := n) P L) :=
  fun _ _ _ σ p ↦ ∀ z, value σ p = Quotient.mk _ z → R σ.family p (z.2, z.1.2)

variable {R : FrameCondition n L}

/-- **One representative suffices.** -/
theorem classProperty_iff_rep (hR : IsRotationStable R) {m : ℕ} {k : Fin n → ℕ}
    {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (labelledClassType P L)) m k a) (p : σ.family.total)
    (z : (P × L) × (Fin n → Ambient n)) (hz : value σ p = Quotient.mk _ z) :
    classProperty R σ p ↔ R σ.family p (z.2, z.1.2) := by
  refine ⟨fun h ↦ h z hz, fun h z' hz' ↦ ?_⟩
  obtain ⟨g, h₁, h₂⟩ := Quotient.exact (hz.symm.trans hz')
  have hl : g • z.1.2 = z'.1.2 := congrArg Prod.snd h₁
  rw [← h₂, ← hl]
  exact hR σ.family p g _ _ h

end CobordismProgram
