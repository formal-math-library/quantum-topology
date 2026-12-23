/-
The product of a form on a part of the boundary with composite fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceForm
import Canon.FieldTheoryResults.BVBFV.SideForm

/-!
# The product of a form with composite fields

## Main results

* `FieldTheoryResults.BVBFV.foldl_timesField`: the sign and the form of the product.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

/-- The first two factors of a product may be multiplied first. -/
theorem wedgeForm_cons_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : HomForm E)
    (l : List (HomForm E)) (N : ℕ) :
    wedgeForm N (⟨a.1 + b.1, Manifold.wedgeAt a.2 b.2⟩ :: l) = wedgeForm N (a :: b :: l) := by
  by_cases hN : a.1 + b.1 + degreeSum l = N
  · subst hN
    have hab : wedgeForm (a.1 + b.1) [a, b] = Manifold.wedgeAt a.2 b.2 :=
      (wedgeForm_append [a] [b] (Nat.add_zero _) (Nat.add_zero _)).trans
        (congrArg₂ Manifold.wedgeAt (wedgeForm_singleton a.2) (wedgeForm_singleton b.2))
    refine (wedgeForm_append [_] l (Nat.add_zero _) rfl).trans (Eq.trans ?_
      (wedgeForm_append [a, b] l (by simp [degreeSum]) rfl).symm)
    rw [hab, wedgeForm_singleton]
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [wedgeForm_apply, wedgeForm_apply,
      wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN),
      wedgeValue_of_degreeSum_ne (by simpa [degreeSum, Nat.add_assoc] using hN)]

/-- A product is homogeneous in its first factor. -/
theorem wedgeForm_smul_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} (c : ℝ)
    (α : E [⋀^Fin q]→L[ℝ] ℝ) (l : List (HomForm E)) (N : ℕ) :
    wedgeForm N (⟨q, c • α⟩ :: l) = c • wedgeForm N (⟨q, α⟩ :: l) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.smul_apply, wedgeForm_apply, wedgeForm_apply, smul_eq_mul]
  exact wedgeValue_smul [] l c α v

/-- A product with the zero form. -/
theorem wedgeForm_zero_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ)
    (l : List (HomForm E)) (N : ℕ) : wedgeForm N (⟨q, 0⟩ :: l) = 0 := by
  have h := wedgeForm_smul_cons (0 : ℝ) (0 : E [⋀^Fin q]→L[ℝ] ℝ) l N
  rwa [zero_smul, zero_smul] at h

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {inA : Bool} {S : List (G.variables ι).Point}

/-- On composite fields a list over the boundary vertices is one over the fields. -/
theorem map_boundaryPositions (hS : IsOnPart G inA S) {α : Type*} (f : (G.variables ι).Point → α) :
    ((List.finRange (boundaryCount G S)).map fun b => f (S.get ((boundaryPositions G S).get b))) =
      S.map f := by
  have h1 := congrArg (List.map (f ∘ S.get)) (List.map_get_finRange (boundaryPositions G S))
  have h2 := congrArg (List.map f) (List.map_get_finRange S)
  rw [List.map_map] at h1 h2
  exact h1.trans ((congrArg _ (boundaryPositions_of_isOnPart hS)).trans h2)

/-- The forms of the fields. -/
theorem boundaryForms_eq (hS : IsOnPart G inA S) (y : N) :
    ((List.finRange (boundaryCount G S)).map fun b =>
      boundaryForm (G := G) ((boundaryPositions G S).get b) y) = S.map (Union.fieldAt · y) :=
  map_boundaryPositions hS (Union.fieldAt · y)

/-- The degrees of the fields. -/
theorem fieldData_eq (hS : IsOnPart G inA S) : fieldData G S =
    S.map fun x => (variableFormDegree G x.1, (G.variables ι).degree x.1) :=
  map_boundaryPositions hS fun x => (variableFormDegree G x.1, (G.variables ι).degree x.1)

/-- **The product of a form with composite fields.** -/
theorem foldl_timesField {R : Type} [Ring R] {s : Set N} (L : R × SideForm n N s)
    (hS : IsOnPart G inA S) :
    (S.foldl timesField L).1 = L.1 * ((((L.2.1 : ℤ) * ((fieldData G S).map Prod.snd).sum +
      fieldExponent (fieldData G S)).negOnePow : ℤˣ) : ℤ) ∧
    (S.foldl timesField L).2.1 = L.2.1 + ((fieldData G S).map Prod.fst).sum ∧
    ∀ y, (⟨_, (S.foldl timesField L).2.2.1 y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) =
      ⟨L.2.1 + ((fieldData G S).map Prod.fst).sum, wedgeForm _ (⟨L.2.1, L.2.2.1 y⟩ ::
        (List.finRange (boundaryCount G S)).map fun b =>
          boundaryForm (G := G) ((boundaryPositions G S).get b) y)⟩ := by
  rw [fieldData_eq hS]
  simp only [boundaryForms_eq hS]
  induction S generalizing L with
  | nil =>
    refine ⟨?_, (Nat.add_zero _).symm, fun y => ?_⟩
    · simp [fieldExponent]
    · exact congrArg (Sigma.mk L.2.1) (wedgeForm_singleton (W := EuclideanSpace ℝ (Fin n))
        (L.2.2.1 y)).symm
  | cons x S ih =>
    obtain ⟨J, hJ⟩ := hS x List.mem_cons_self
    obtain ⟨z | ⟨b, I, q⟩, α⟩ := x
    · simp [CompositeIndex.block?] at hJ
    obtain ⟨h1, h2, h3⟩ := ih (timesField L ⟨Sum.inr (b, I, q), α⟩) fun x hx => hS x
      (List.mem_cons_of_mem _ hx)
    refine ⟨h1.trans ?_, h2.trans ?_, fun y => (h3 y).trans ?_⟩
    · have hq : variableFormDegree G (Sum.inr (b, I, q)) = q := rfl
      have hr : (G.variables ι).degree (Sum.inr (b, I, q)) =
        compositeDegree n b I.1.length - q := rfl
      simp only [timesField, koszulSign, List.map_cons, List.sum_cons, fieldExponent, hq, hr]
      rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
      refine congrArg (fun a : ℤ => L.1 * (((a.negOnePow : ℤˣ) : ℤ) : R)) ?_
      push_cast
      ring
    · exact Nat.add_assoc ..
    · exact (congrArg (fun d => (⟨d, wedgeForm d _⟩ : HomForm (EuclideanSpace ℝ (Fin n))))
        (Nat.add_assoc ..)).trans (congrArg (Sigma.mk _) (wedgeForm_cons_cons
          (E := EuclideanSpace ℝ (Fin n)) ⟨L.2.1, L.2.2.1 y⟩
          (Union.fieldAt (G := G) ⟨Sum.inr (b, I, q), α⟩ y) (S.map (Union.fieldAt · y)) _))

end FieldTheoryResults.BVBFV
