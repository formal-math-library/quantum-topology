/-
Functionals of the boundary fields of a closed manifold with given values.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Functionals with given values

Every choice of values on tuples of composite fields is that of a functional of the boundary fields.
The simplest ones are the integrals of products of fields over configurations of points.

## Main definitions

* `FieldTheoryResults.BVBFV.TestFunctional.FieldTuple`: a tuple of composite fields.
* `FieldTheoryResults.BVBFV.TestFunctional.ofTuples`: the functional with given values.
* `FieldTheoryResults.BVBFV.TestFunctional.fieldsAt`: the integral of a product of fields.
* `FieldTheoryResults.BVBFV.TestFunctional.ofTerms`: the functional that is given by one such integral for
  each number of fields.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.TestFunctional

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N} {k : ℕ}

variable (n N ι aPart) in
/-- A tuple of composite fields: their number, words, degrees and forms. -/
abbrev FieldTuple : Type :=
  Σ (k : ℕ) (c : Fin k → WordKind ι) (q : Fin k → ℕ),
    ∀ a, KindForms n N aPart ((c a).inDegree (q a))

/-- The fields of a tuple as a list of variables. -/
def FieldTuple.list (x : FieldTuple n N ι aPart) : List (boundarySpace n N ι aPart).Point :=
  variableList [] _ x.2.2.2

/-- The list determines the tuple. -/
theorem FieldTuple.list_injective :
    Injective (FieldTuple.list (n := n) (ι := ι) (aPart := aPart)) := by
  rintro ⟨k, c, q, β⟩ ⟨k', c', q', β'⟩ h
  obtain rfl : k = k' := by simpa [list, variableList] using congrArg List.length h
  have h1 := fun a => congrFun (List.ofFn_injective (List.append_cancel_left h)) a
  obtain rfl : c = c' := funext fun a => congrArg (fun x : FieldKind ι => (x.1, x.2.1))
    (Sum.inr.inj (congrArg Sigma.fst (h1 a)))
  obtain rfl : q = q' := funext fun a =>
    congrArg (fun x : FieldKind ι => x.2.2) (Sum.inr.inj (congrArg Sigma.fst (h1 a)))
  obtain rfl : β = β' := funext fun a => eq_of_heq (Sigma.mk.inj (h1 a)).2
  rfl

/-- The functional of the boundary fields with given values. -/
def ofTuples (Φ : FieldTuple n N ι aPart → LaurentSeries ℂ) :
    List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ :=
  extend FieldTuple.list Φ 0

/-- It has these values. -/
theorem orderCoefficient_ofTuples (Φ : FieldTuple n N ι aPart → LaurentSeries ℂ)
    (c : Fin k → WordKind ι) (e : ℤ) :
    orderCoefficient (ofTuples Φ) [] c e = fun q β => (Φ ⟨k, c, q, β⟩).coeff e := by
  funext q β
  exact congrArg (fun z : LaurentSeries ℂ => z.coeff e)
    (FieldTuple.list_injective.extend_apply Φ 0 ⟨k, c, q, β⟩)

/-- The integral of the product of `k` fields over configurations of `m` points. -/
def fieldsAt {m : ℕ} (place : Fin k → Fin m) : ConfigurationTerm n N k where
  weight := 1
  points := m
  place := place
  degree := 0
  kernel _ := ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1
  isSmooth _ _ _ _ _ :=
    ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, contDiff_const,
      fun _ _ _ => rfl⟩

variable [T2Space N] [CompactSpace N]

/-- The functional whose values on `k` fields are those of the term `t k`. -/
def ofTerms (oN : Manifold.Orientation (𝓡 n) N) (t : ∀ k, ConfigurationTerm n N k) :
    List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ :=
  ofTuples fun x => HahnSeries.C ((t x.1).value oN x.2.1 x.2.2.1 x.2.2.2)

/-- Its orders in `ħ`. -/
theorem orderCoefficient_ofTerms (oN : Manifold.Orientation (𝓡 n) N)
    (t : ∀ k, ConfigurationTerm n N k) (c : Fin k → WordKind ι) (e : ℤ) :
    orderCoefficient (aPart := aPart) (ofTerms oN t) [] c e =
      fun q β => if e = 0 then (t k).value oN c q β else 0 := by
  rw [ofTerms, orderCoefficient_ofTuples]
  funext q β
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

end FieldTheoryResults.BVBFV.TestFunctional
