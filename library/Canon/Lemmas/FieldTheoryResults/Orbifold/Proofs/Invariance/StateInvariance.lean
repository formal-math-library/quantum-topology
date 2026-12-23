/-
Invariance of the values under changes of triangulation and order.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PatternInvariance
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.MoveStar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.MoveValue

/-!
# Invariance of the values

Moves with a new last vertex and moves of three patterns give all changes.  So with weighted
pillows, weighted balls of the patterns `{0, 1}`, `{1, 4}` and `{3, 4}` and exponents that do not
change maps, the values are kept by all changes of triangulation and order.

## Main results

* `FieldTheoryResults.Orbifold.keepsPattern_stateSet`: a pattern with weighted balls keeps the values.
* `FieldTheoryResults.Orbifold.isChangeInvariant_stateSet`: the invariance.
-/

open Function Set
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {hθ : TensorCat.IsModular k θ}
  (hr : r ^ 2 = TensorCat.premodularDim k θ)
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {n : ℤ}

include hr in
/-- **A pattern of two or three tetrahedra with weighted balls keeps the values.** -/
theorem keepsPattern_stateSet (hfree : IsWeightFree D Z) {P : Finset (Fin 5)}
    (hP : P.card = 2 ∨ P.card = 3) (hball : ∀ σ, HasWeightedBall D hθ.1.2 σ P) :
    KeepsPattern V.orientation (fun T ε h => stateSet D Z V n T ε h) P := by
  intro p q A Q e ε ε' E E' hex hadm hAQ hPQ hp hq _ hbd hε hε' hag _ _ _
  obtain ⟨σ, hσp, hσq⟩ := hex.exists_star_signs hadm hbd hε hε' hAQ
  have hQ : Q.card = P.card := by rw [← hPQ, Finset.card_map]
  have hA : A.card + Q.card = 5 := (hadm 4 rfl).1
  refine stateSet_move hθ hr hfree hex hadm hbd hε hε' hag hAQ hPQ (by omega) (by omega) hp hq
    (σ := σ) (fun s l hl hs => (hσp s l hs).trans (by rw [cellPositive, if_pos hl]))
    (fun s l hl hs => (hσq s l hs).trans (by rw [cellPositive, if_neg hl])) (hball σ) n _ _

include hr in
/-- **The values are kept by all changes of triangulation and order.** -/
theorem isChangeInvariant_stateSet (hfree : IsWeightFree D Z)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4}) :
    IsChangeInvariant (d := 2) V.orientation (fun T ε h => stateSet D Z V n T ε h) := by
  set val : ∀ T : TriangulationB V.carrier, (T.Simplex (2 + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → PUnit.{1}) → _ :=
    fun T ε h => stateSet D Z V n T ε h
  have hnew : KeepsPattern V.orientation val {4} := by
    intro p q A Q e ε ε' E E' hex hadm hAQ hPQ hp hq _ hbd hε hε' hag _ _ _
    exact stateSet_move_new hθ hr hfree hpillow hball₁₄ hex hadm hAQ
      (by rw [← hPQ, Finset.map_singleton]) hp hq hbd hε hε' hag n _ _
  have hv : IsRenumberingInvariant V.orientation val :=
    ⟨fun p q ε η E E' hf hco hord hε hη hpush _ _ =>
        stateSet_congr hf hco hord hε hη hpush,
      fun T e ε h hfix hε hε' => stateSet_homeomorph e hfix hε hε'⟩
  exact hv.isChangeInvariant hnew
    (keepsPattern_stateSet (hθ := hθ) hr hfree (Or.inl (by decide)) hball₀₁)
    (keepsPattern_stateSet (hθ := hθ) hr hfree (Or.inl (by decide)) hball₁₄)
    (keepsPattern_stateSet (hθ := hθ) hr hfree (Or.inl (by decide)) hball₃₄)

end FieldTheoryResults.Orbifold

end
