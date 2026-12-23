/-
The exterior derivative of a wedge product of a list of forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The Leibniz rule for a product of several forms

For forms on a subset of a vector space, differentiable at a point, the exterior derivative of
their product is the sum over the factors of the product with that factor differentiated, with the
sign of the degrees of the factors before it.

## Main definitions

* `BVBFV.FormField V`: a field of forms of one degree on a vector space.
* `BVBFV.FormField.derivWithin`: its exterior derivative.

## Main results

* `BVBFV.differentiableWithinAt_wedgeForm`
* `BVBFV.extDerivWithin_wedgeForm`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold Manifold.WedgeAlgebra Set

noncomputable section

namespace BVBFV

/-- A field of alternating forms of one degree on a vector space. -/
abbrev FormField (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  Σ q : ℕ, V → V [⋀^Fin q]→L[ℝ] ℝ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The form of a field at a point. -/
def FormField.at' (a : FormField V) (z : V) : HomForm V :=
  ⟨a.1, a.2 z⟩

/-- The exterior derivative of a field within a set. -/
def FormField.derivWithin (s : Set V) (a : FormField V) : FormField V :=
  ⟨a.1 + 1, extDerivWithin a.2 s⟩

/-- The sum of the degrees of the fields. -/
def totalDegree (L : List (FormField V)) : ℕ :=
  (L.map Sigma.fst).sum

/-- The degrees at a point add up to the sum of the degrees. -/
theorem degreeSum_at' (L : List (FormField V)) (z : V) :
    degreeSum (L.map fun a => a.at' z) = totalDegree L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, degreeSum, totalDegree, List.sum_cons] at ih ⊢
    rw [ih]
    rfl

variable {s : Set V} {z : V}

/-- The Leibniz rule for two fields. -/
theorem extDerivWithin_wedgeAt {p q : ℕ} {a : V → V [⋀^Fin p]→L[ℝ] ℝ}
    {b : V → V [⋀^Fin q]→L[ℝ] ℝ} (hu : UniqueDiffWithinAt ℝ s z)
    (ha : DifferentiableWithinAt ℝ a s z) (hb : DifferentiableWithinAt ℝ b s z)
    (w : Fin (p + q + 1) → V) :
    extDerivWithin (fun y => wedgeAt (a y) (b y)) s z w =
      wedgeAt (extDerivWithin a s z) (b z) (w ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℝ) ^ p • wedgeAt (a z) (extDerivWithin b s z) w := by
  obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt (E := V) (A := ℝ) (p := p) (q := q)
  have hd := B.hasFDerivWithinAt_of_bilinear ha.hasFDerivWithinAt hb.hasFDerivWithinAt
  have hfun : (fun y => wedgeAt (a y) (b y)) = fun y => B (a y) (b y) :=
    funext fun y => (hB _ _).symm
  rw [hfun]
  simp only [extDerivWithin, hd.fderivWithin hu,
    ContinuousAlternatingMap.alternatizeUncurryFin_add, ContinuousAlternatingMap.add_apply]
  rw [add_comm]
  congr 1
  · exact alternatizeUncurryFin_wedgeAt_left (fun w => by simp [hB]) w
  · exact alternatizeUncurryFin_wedgeAt_right (fun w => by simp [hB]) w

/-- The product with a first field, as a product of two fields. -/
theorem wedgeForm_cons_at' (a : FormField V) (L : List (FormField V)) (y : V) :
    wedgeForm (totalDegree (a :: L)) ((a :: L).map fun c => c.at' y) =
      wedgeAt (a.2 y) (wedgeForm (totalDegree L) (L.map fun c => c.at' y)) := by
  ext v
  rw [wedgeForm_apply]
  exact wedgeValue_cons_wedgeForm (a.at' y) _ (degreeSum_at' L y) rfl v

/-- A product of differentiable fields is differentiable. -/
theorem differentiableWithinAt_wedgeForm (L : List (FormField V))
    (hL : ∀ a ∈ L, DifferentiableWithinAt ℝ a.2 s z) :
    DifferentiableWithinAt ℝ (fun y => wedgeForm (totalDegree L) (L.map fun a => a.at' y)) s z := by
  induction L with
  | nil => exact differentiableWithinAt_const _
  | cons a L ih =>
    obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt (E := V) (A := ℝ) (p := a.1)
      (q := totalDegree L)
    refine ((B.hasFDerivWithinAt_of_bilinear
      (hL a List.mem_cons_self).hasFDerivWithinAt
      (ih fun c hc => hL c (List.mem_cons_of_mem _ hc)).hasFDerivWithinAt)
        ).differentiableWithinAt.congr (fun y _ => ?_) ?_
    · rw [hB]; exact wedgeForm_cons_at' a L y
    · rw [hB]; exact wedgeForm_cons_at' a L z

/-- A product of fields that are smooth at a point is smooth there, in every degree. -/
theorem contDiffAt_wedgeForm {r : WithTop ℕ∞} (L : List (FormField V))
    (hL : ∀ a ∈ L, ContDiffAt ℝ r a.2 z) (N : ℕ) :
    ContDiffAt ℝ r (fun y => wedgeForm N (L.map fun a => a.at' y)) z := by
  by_cases hN : totalDegree L = N
  · subst hN
    induction L with
    | nil => exact contDiffAt_const
    | cons a L ih =>
      obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt (E := V) (A := ℝ) (p := a.1)
        (q := totalDegree L)
      refine (((B.contDiff.contDiffAt).comp z (hL a List.mem_cons_self)).clm_apply
        (ih fun c hc => hL c (List.mem_cons_of_mem _ hc))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => ?_)
      exact (wedgeForm_cons_at' a L y).trans (hB _ _).symm
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    exact dif_neg (by rw [degreeSum_at']; exact hN)

/-- **The Leibniz rule for a product of several fields.** -/
theorem extDerivWithin_wedgeForm (L : List (FormField V)) (hu : UniqueDiffWithinAt ℝ s z)
    (hL : ∀ a ∈ L, DifferentiableWithinAt ℝ a.2 s z) {N : ℕ} (hN : totalDegree L = N)
    (w : Fin (N + 1) → V) :
    extDerivWithin (fun y => wedgeForm N (L.map fun a => a.at' y)) s z w =
      ∑ i : Fin L.length, (-1 : ℝ) ^ totalDegree (L.take i) *
        wedgeValue ((L.set i ((L.get i).derivWithin s)).map fun a => a.at' z) w := by
  subst hN
  induction L with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    simp [extDerivWithin, fderivWithin_const_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | cons a L ih =>
    have hL' : ∀ c ∈ L, DifferentiableWithinAt ℝ c.2 s z :=
      fun c hc => hL c (List.mem_cons_of_mem _ hc)
    have hfun : (fun y => wedgeForm (totalDegree (a :: L)) ((a :: L).map fun c => c.at' y)) =
        fun y => wedgeAt (a.2 y) (wedgeForm (totalDegree L) (L.map fun c => c.at' y)) :=
      funext fun y => wedgeForm_cons_at' a L y
    rw [hfun]
    refine (extDerivWithin_wedgeAt hu (hL a List.mem_cons_self)
      (differentiableWithinAt_wedgeForm L hL') w).trans ?_
    rw [show (∑ i : Fin (a :: L).length, (-1 : ℝ) ^ totalDegree ((a :: L).take i) *
        wedgeValue (((a :: L).set i (((a :: L).get i).derivWithin s)).map fun c => c.at' z) w) =
      _ from Fin.sum_univ_succ _]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Fin.val_zero, List.take_zero, totalDegree, List.map_nil, List.sum_nil, pow_zero,
        one_mul, List.set_cons_zero, List.map_cons]
      exact (wedgeValue_cons_wedgeForm ((a.derivWithin s).at' z) _ (degreeSum_at' L z)
        (Nat.add_right_comm a.1 1 _) w).symm
    · have hterm : ∀ i : Fin L.length,
          degreeSum ((L.set i ((L.get i).derivWithin s)).map fun c => c.at' z) =
            totalDegree L + 1 := by
        intro i
        rw [degreeSum_at', totalDegree, totalDegree, List.map_set]
        have h := List.sum_set (L.map Sigma.fst) i ((L.get i).derivWithin s).1
        rw [if_pos (by simp)] at h
        rw [h]
        have e1 := List.sum_take_add_sum_drop (L.map Sigma.fst) (i + 1)
        have e2 := List.sum_take_succ (L.map Sigma.fst) i (by simp)
        simp only [List.getElem_map] at e2
        simp only [FormField.derivWithin, List.get_eq_getElem]
        omega
      have hdb : extDerivWithin
          (fun y => wedgeForm (totalDegree L) (L.map fun c => c.at' y)) s z =
            ∑ i : Fin L.length, (-1 : ℝ) ^ totalDegree (L.take i) •
              wedgeForm (totalDegree L + 1)
                ((L.set i ((L.get i).derivWithin s)).map fun c => c.at' z) := by
        ext u
        rw [ih hL' u, ContinuousAlternatingMap.sum_apply]
        simp [wedgeForm_apply]
      obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt (E := V) (A := ℝ) (p := a.1)
        (q := totalDegree L + 1)
      rw [hdb, ← hB, map_sum]
      refine (congrArg (HSMul.hSMul ((-1 : ℝ) ^ a.1))
        (ContinuousAlternatingMap.sum_apply _ _)).trans ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hB]
      simp only [Fin.val_succ, List.take_succ_cons, List.set_cons_succ, List.map_cons,
        List.get_cons_succ', smul_eq_mul]
      rw [show totalDegree (a :: L.take i) = a.1 + totalDegree (L.take i) from rfl, pow_add,
        mul_assoc]
      congr 1
      exact congrArg (((-1 : ℝ) ^ totalDegree (L.take i)) * ·)
        (wedgeValue_cons_wedgeForm (a.at' z) _ (hterm i) (Nat.add_assoc _ _ _).symm w).symm

end BVBFV
