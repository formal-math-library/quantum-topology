import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily

/-!
# Deformations by moves

A move over the parameters and a space of values which does nothing at zero, and a choice of
values at the parameters, give a deformation of a family to the moved one.  It is constant at the
parameters where the value is zero.

## Main results

* `CobordismLow.Tower.exists_moveDeformation`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField pullFamily pullField_pullField)
open CobordismLow.Generic (atParam Move)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Tower

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The parameters and values along a map into the parameters and a function to the interval. -/
def scaledValues {a : SimplexCategory} (c : C(TopologicalSimplex b.len, A))
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : C(TopologicalSimplex a.len, I)) :
    C(TopologicalSimplex a.len, TopologicalSimplex b.len × A) :=
  ⟨fun t ↦ (u t, (r t : ℝ) • c (u t)), by fun_prop⟩

/-- **Deformations by moves.** A move which does nothing at the value zero and fits all pullbacks
deforms a family to the one moved by given values, constantly where these are zero. -/
theorem exists_moveDeformation (x : StructuredFamily (fieldStructure D) m k b)
    (F : Move n N (TopologicalSimplex b.len × A)) (hF0 : ∀ e s, F.change (e, (s, 0)) = 0)
    (hfit : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × A)),
      (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) x.1))
    (c : C(TopologicalSimplex b.len, A)) :
    ∃ G : Deformation x (Move.moveField (pullField (ContinuousMap.id _) x)
        (hfit b (scaledValues c (ContinuousMap.id _) (ContinuousMap.const _ 1)))),
      (∀ (a : SimplexCategory) u (r : C(TopologicalSimplex a.len, I)),
        G.family a u r = Move.moveField (pullField u x) (hfit a (scaledValues c u r))) ∧
      ∀ Q S, (∀ s ∈ S, c s = 0) → (∀ s ∈ S, Q (atParam x s)) → G.KeepsOver Q S := by
  let fam : ∀ a : SimplexCategory, C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × A) → StructuredFamily (fieldStructure D) m k a :=
    fun a w ↦ Move.moveField (pullField ((ContinuousMap.mk Prod.fst continuous_fst).comp w) x)
      (hfit a w)
  have hnat : ∀ {a e : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × A))
      (v : C(TopologicalSimplex e.len, TopologicalSimplex a.len)),
      pullField v (fam a w) = fam e (w.comp v) := fun w v ↦
    Generic.pullField_moveField _ (hfit _ w) v
  have hzero : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × A)), (∀ t, (w t).2 = 0) →
      fam a w = pullField ((ContinuousMap.mk Prod.fst continuous_fst).comp w) x := fun a w hw ↦
    Generic.moveField_eq_self _ _ fun q ↦ by
      show F.change (q.1, w q.2) = 0
      rw [show w q.2 = ((w q.2).1, 0) from Prod.ext rfl (hw _)]
      exact hF0 _ _
  refine ⟨⟨fun a u r ↦ fam a (scaledValues c u r), fun {a e} u r v ↦ ?_,
    fun {a} u r hr ↦ ?_, fun {a} u r hr ↦ ?_⟩, fun a u r ↦ rfl, fun Q S hc hQ s hs r ↦ ?_⟩
  · exact hnat _ _
  · exact hzero _ _ fun t ↦ by simp [scaledValues, hr t]
  · change fam a (scaledValues c u r) = pullField u
      (fam b (scaledValues c (ContinuousMap.id _) (ContinuousMap.const _ 1)))
    rw [hnat]
    exact congrArg (fam a) (ContinuousMap.ext fun t ↦ by simp [scaledValues, hr t])
  · change Q (fam ⦋0⦌ _)
    rw [hzero _ _ fun t ↦ by simp [scaledValues, hc s hs]]
    exact hQ s hs

end CobordismLow.Tower
