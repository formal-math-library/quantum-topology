/-
The signed product of factors with parameters under rearrangement.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ParameterSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingBlocks
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Rearranging factors with parameters

A factor of an integrand is a form with possibly a parameter to its left.  The wedge product of
the forms, with the sign of moving the parameters in front of the integral, changes under a
rearrangement of the factors by the Koszul rule for their total degrees.

## Main definitions

* `BVBFV.factorDegree f`: the total degree of a factor.
* `BVBFV.signedProduct fs dim w`: the product with the sign of its parameters.

## Main results

* `BVBFV.signedProduct_perm`: the Koszul rule.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {W : GradedSpace} {l : List W.Point}

/-- The total degree of a factor: of the form and of the parameter. -/
def factorDegree (f : Factor n k m l.length) : ℤ :=
  (f.1.1 : ℤ) + parameterDegree l f.2

/-- The product of the forms of the factors with the sign of moving the parameters to the left of
an integral of dimension `dim`. -/
def signedProduct (fs : List (Factor n k m l.length)) (dim : ℕ) {N : ℕ}
    (w : Fin N → ConfigurationVector n k m) : ℝ :=
  signValue (parameterSign fs dim) * wedgeValue (fs.map Prod.fst) w

/-- The sign of the parameters with a first factor. -/
theorem parameterSign_cons (f : Factor n k m l.length) (fs : List (Factor n k m l.length))
    (dim : ℕ) : parameterSign (f :: fs) dim = parameterSign fs dim *
      ((f.1.1 : ℤ) * degreeTotal (parameterItems fs) + (dim : ℤ) * parameterDegree l f.2 +
        crossParity (parameterItem f) (parameterItems fs)).negOnePow := by
  have hs : sortingParity (parameterItem f) = 0 := by
    unfold parameterItem
    cases f.2 <;> simp [sortingParity]
  unfold parameterSign sortingSign
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  show _ * (fs.map fun g => parameterDegree l g.2).sum + parameterParity fs + _ + _ = _
  simp only [List.map_cons, List.sum_cons]
  rw [show ((f :: fs).filterMap fun f => f.2.map fun a => (parameterDegree l (some a), a.1)) =
      parameterItem f ++ parameterItems fs from parameterItems_cons f fs, sortingParity_append,
    hs, degreeTotal_parameterItems]
  unfold parameterItems
  ring

/-- The degree of the parameter of a factor. -/
theorem degreeTotal_parameterItem (f : Factor n k m l.length) :
    degreeTotal (parameterItem f) = parameterDegree l f.2 := by
  unfold parameterItem
  cases f.2 <;> simp [degreeTotal, parameterDegree]

/-- Exchanging the parameters of two factors with different variables. -/
theorem crossParity_parameterItem_swap {x y : Factor n k m l.length}
    (h : ∀ a ∈ x.2, a ∉ y.2) :
    crossParity (parameterItem x) (parameterItem y) +
      crossParity (parameterItem y) (parameterItem x) =
        parameterDegree l x.2 * parameterDegree l y.2 := by
  unfold parameterItem
  cases hx : x.2 with
  | none => simp [crossParity, parameterDegree]
  | some a =>
    cases hy : y.2 with
    | none => simp [crossParity, parameterDegree]
    | some b =>
      have hab : a.1 ≠ b.1 := fun he => h a (by simp [hx]) (by simp [hy, Fin.ext he])
      rcases lt_or_gt_of_ne hab with hlt | hlt <;>
        simp [crossParity, hlt, hlt.not_gt, mul_comm]

variable {J α : Type*} [LinearOrder α]

/-- The signs of sorting the factors by their total and by their form degrees, times the sign of
the parameters, do not depend on the order of the factors. -/
theorem parameterSign_mul_sortingSign_perm (F : J → Factor n k m l.length) (g : J → α) (dim : ℕ)
    {L L' : List J} (h : L.Perm L') (hg : (L.map g).Nodup)
    (hp : (L.filterMap fun a => (F a).2).Nodup) :
    parameterSign (L.map F) dim * sortingSign (keyed (fun a => factorDegree (F a)) g L) *
        sortingSign (keyed (fun a => ((F a).1.1 : ℤ)) g L) =
      parameterSign (L'.map F) dim * sortingSign (keyed (fun a => factorDegree (F a)) g L') *
        sortingSign (keyed (fun a => ((F a).1.1 : ℤ)) g L') := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    simp only [List.map_cons, List.nodup_cons] at hg
    have hp' : (l₁.filterMap fun a => (F a).2).Nodup :=
      hp.sublist ((List.sublist_cons_self x l₁).filterMap _)
    have hi : (parameterItems (l₁.map F)).Perm (parameterItems (l₂.map F)) :=
      (h.map F).filterMap _
    simp only [keyed, List.map_cons, sortingSign_cons, parameterSign_cons,
      degreeTotal_perm hi, crossParity_perm_right hi]
    rw [crossParity_perm_right (h.map fun a => (factorDegree (F a), g a)),
      crossParity_perm_right (h.map fun a => (((F a).1.1 : ℤ), g a))]
    simp only [keyed] at ih
    have e := ih hg.2 hp'
    have hh : ∀ a b c X Y Z : ℤˣ, a * X * (b * Y) * (c * Z) = a * b * c * (X * Y * Z) :=
      fun a b c X Y Z => by rw [mul_mul_mul_comm a X b Y, mul_mul_mul_comm]
    rw [hh, hh, e]
  | @swap x y L₀ =>
    have hgne : g y ≠ g x := fun he => by simp [he] at hg
    have hxy : ∀ a ∈ (F y).2, a ∉ (F x).2 := fun a ha ha' => by
      simp [Option.mem_def.1 ha, Option.mem_def.1 ha'] at hp
    have h1 := sortingSign_swap_adjacent (x := (factorDegree (F y), g y))
      (y := (factorDegree (F x), g x)) [] (keyed (fun a => factorDegree (F a)) g L₀) hgne
    have h2 := sortingSign_swap_adjacent (x := (((F y).1.1 : ℤ), g y))
      (y := (((F x).1.1 : ℤ), g x)) [] (keyed (fun a => ((F a).1.1 : ℤ)) g L₀) hgne
    simp only [List.nil_append, keyed] at h1 h2
    simp only [keyed, List.map_cons, h1, h2, parameterSign_cons, parameterItems_cons,
      degreeTotal_append, crossParity_append_right, degreeTotal_parameterItem]
    have hc := crossParity_parameterItem_swap hxy
    have hh : ∀ (P a b t u a' b' S T : ℤˣ), a * b * t * u = a' * b' →
        P * a * b * (t * S) * (u * T) = P * a' * b' * S * T := fun P a b t u a' b' S T e => by
      rw [mul_assoc P a' b', ← e]
      ac_rfl
    refine hh _ _ _ _ _ _ _ _ _ ?_
    simp only [factorDegree, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    refine ⟨((F y).1.1 : ℤ) * (F x).1.1 + ((F y).1.1 : ℤ) * parameterDegree l (F x).2 +
      crossParity (parameterItem (F y)) (parameterItem (F x)), ?_⟩
    linear_combination -hc
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    rw [ih₁ hg hp, ih₂ ((h₁.map g).nodup_iff.mp hg) ((h₁.filterMap _).nodup_iff.mp hp)]

/-- **The Koszul rule for the signed product**: rearranging the factors costs the sign of sorting
their total degrees. -/
theorem signedProduct_perm (F : J → Factor n k m l.length) (g : J → α) (dim : ℕ)
    {L L' : List J} (h : L.Perm L') (hg : (L.map g).Nodup)
    (hp : (L.filterMap fun a => (F a).2).Nodup) {N : ℕ}
    (w : Fin N → ConfigurationVector n k m) :
    signValue (sortingSign (keyed (fun a => factorDegree (F a)) g L)) *
        signedProduct (L.map F) dim w =
      signValue (sortingSign (keyed (fun a => factorDegree (F a)) g L')) *
        signedProduct (L'.map F) dim w := by
  have hw := wedgeValue_perm (fun a => (F a).1) (g := g) h hg w
  have hs := congrArg signValue (parameterSign_mul_sortingSign_perm F g dim h hg hp)
  simp only [signValue_mul] at hs
  simp only [signedProduct, List.map_map, Function.comp_def]
  set S := signValue (sortingSign (keyed (fun a => ((F a).1.1 : ℤ)) g L))
  set S' := signValue (sortingSign (keyed (fun a => ((F a).1.1 : ℤ)) g L'))
  set W := wedgeValue (L.map fun a => (F a).1) w
  set T := signValue (sortingSign (keyed (fun a => factorDegree (F a)) g L))
  set T' := signValue (sortingSign (keyed (fun a => factorDegree (F a)) g L'))
  calc T * (signValue (parameterSign (L.map F) dim) * W) =
        (signValue (parameterSign (L.map F) dim) * T * S) * (S * W) := by
          linear_combination -(signValue (parameterSign (L.map F) dim) * T * W) *
            signValue_mul_self (sortingSign (keyed (fun a => ((F a).1.1 : ℤ)) g L))
    _ = _ := by
          rw [hs, hw]
          linear_combination (signValue (parameterSign (L'.map F) dim) * T' *
            wedgeValue (L'.map fun a => (F a).1) w) *
            signValue_mul_self (sortingSign (keyed (fun a => ((F a).1.1 : ℤ)) g L'))

/-- Factors without parameters in front cost their degree times the parameters behind. -/
theorem parameterSign_append_left (as fs : List (Factor n k m l.length)) (dim : ℕ)
    (ha : ∀ f ∈ as, f.2 = none) :
    parameterSign (as ++ fs) dim =
      ((degreeSum (as.map Prod.fst) : ℤ) * (fs.map fun g => parameterDegree l g.2).sum).negOnePow *
        parameterSign fs dim := by
  induction as with
  | nil => simp [degreeSum]
  | cons f as ih =>
    have hn : parameterItems as = [] := List.filterMap_eq_nil_iff.2 fun g hg => by
      simp [ha g (List.mem_cons_of_mem _ hg)]
    have e : parameterItems (as ++ fs) = parameterItems fs := by
      rw [parameterItems, List.filterMap_append]
      exact (congrArg (· ++ _) hn).trans (List.nil_append _)
    rw [List.cons_append, parameterSign_cons, ih fun g hg => ha g (List.mem_cons_of_mem _ hg), e,
      degreeTotal_parameterItems]
    rw [show parameterItem f = [] by simp [parameterItem, ha f List.mem_cons_self],
      show parameterDegree l f.2 = 0 by simp [parameterDegree, ha f List.mem_cons_self],
      List.map_cons, degreeSum, Nat.cast_add, add_mul, Int.negOnePow_add,
      show crossParity ([] : List (ℤ × ℕ)) (parameterItems fs) = 0 from rfl, mul_zero, add_zero,
      Int.negOnePow_zero, mul_one, Int.negOnePow_add]
    ac_rfl

end BVBFV
