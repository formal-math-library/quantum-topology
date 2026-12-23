/-
The sign of the parameters as a function of degrees and positions alone.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SignedProduct

/-!
# The sign of the parameters from degrees and positions

The sign of moving the parameters out of a product depends only on the form degrees and on the
degrees and positions of the parameters.  It is compared here for the products that the operators
of the master equation produce: one field differentiated, and a propagator cut into two residual
fields.

## Main definitions

* `BVBFV.factorData`: degree, parameter degree and position of a factor.
* `BVBFV.dataSign`: the sign.

## Main results

* `BVBFV.parameterSign_eq_dataSign`
* `BVBFV.dataSign_map_key`: monotone renaming of positions.
* `BVBFV.dataSign_raise`: a form degree raised and its parameter degree lowered.
* `BVBFV.dataSign_insert_pair`: two new parameters in front of all others.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

/-- The degree of the form and the degree and position of the parameter of a factor. -/
def factorData {n k m : ℕ} {W : GradedSpace} {l : List W.Point} (f : Factor n k m l.length) :
    ℤ × Option (ℤ × ℕ) :=
  ((f.1.1 : ℤ), f.2.map fun a => (parameterDegree l (some a), a.1))

/-- The parameters of a list of data. -/
def dataItems (ds : List (ℤ × Option (ℤ × ℕ))) : List (ℤ × ℕ) :=
  ds.filterMap Prod.snd

/-- The sign of moving the parameters out of a product with the given data, through an integral
of dimension `dim`, into the order of the positions. -/
def dataSign (dim : ℤ) : List (ℤ × Option (ℤ × ℕ)) → ℤˣ
  | [] => 1
  | d :: ds => (d.1 * degreeTotal (dataItems ds) + dim * degreeTotal d.2.toList +
      crossParity d.2.toList (dataItems ds)).negOnePow * dataSign dim ds

variable {n k m : ℕ} {W : GradedSpace} {l : List W.Point}

/-- **The sign of the parameters** depends only on the data. -/
theorem parameterSign_eq_dataSign (fs : List (Factor n k m l.length)) (dim : ℕ) :
    parameterSign fs dim = dataSign dim (fs.map factorData) := by
  induction fs with
  | nil => simp [parameterSign, parameterParity, sortingSign, sortingParity, dataSign]
  | cons f fs ih =>
    have hitems : dataItems (fs.map factorData) = parameterItems fs := by
      simp only [dataItems, parameterItems, List.filterMap_map]
      rfl
    have hf : degreeTotal (factorData f).2.toList = parameterDegree l f.2 := by
      cases h : f.2 <;> simp [factorData, h, degreeTotal, parameterDegree]
    rw [List.map_cons, dataSign, parameterSign_cons, ih, hitems, hf, mul_comm]
    rfl

/-- Exchanges with a first item. -/
theorem crossParity_cons_right (x : List (ℤ × ℕ)) (a : ℤ × ℕ) (v : List (ℤ × ℕ)) :
    crossParity x (a :: v) = crossParity x [a] + crossParity x v :=
  crossParity_append_right x [a] v

/-- The parameters of a concatenation of data. -/
theorem dataItems_append (ds es : List (ℤ × Option (ℤ × ℕ))) :
    dataItems (ds ++ es) = dataItems ds ++ dataItems es :=
  List.filterMap_append

/-- The parameters of data with a first member. -/
theorem dataItems_cons (d : ℤ × Option (ℤ × ℕ)) (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataItems (d :: ds) = d.2.toList ++ dataItems ds := by
  obtain ⟨q, _ | p⟩ := d <;> simp [dataItems]

/-- **Renaming the positions** monotonically keeps the sign. -/
theorem dataSign_map_key (dim : ℤ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (ds.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) = dataSign dim ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hitems : dataItems (ds.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) =
        (dataItems ds).map fun p => (p.1, φ p.2) := by
      simp only [dataItems, List.filterMap_map, List.map_filterMap]
      rfl
    have htoList : (d.2.map fun p => (p.1, φ p.2)).toList =
        d.2.toList.map fun p => (p.1, φ p.2) := by
      cases d.2 <;> rfl
    have hdeg : ∀ u : List (ℤ × ℕ),
        degreeTotal (u.map fun p => (p.1, φ p.2)) = degreeTotal u := fun u => by
      simp [degreeTotal, Function.comp_def]
    have hcross : crossParity (d.2.toList.map fun p => (p.1, φ p.2))
        ((dataItems ds).map fun p => (p.1, φ p.2)) =
          crossParity d.2.toList (dataItems ds) := by
      simp [crossParity, List.filter_map, Function.comp_def, hφ.lt_iff_lt]
    rw [List.map_cons, dataSign, dataSign, ih, hitems, htoList, hdeg, hdeg, hcross]

/-- **One field differentiated**: raising the degree of a form and lowering that of its parameter
costs the forms before it, the parameters after it, the integral, and the exchanges it takes part
in. -/
theorem dataSign_raise (dim : ℤ) (pre post : List (ℤ × Option (ℤ × ℕ))) (q t : ℤ) (a : ℕ)
    (ha : ∀ p ∈ dataItems pre, p.2 ≠ a) :
    dataSign dim (pre ++ (q + 1, some (t - 1, a)) :: post) =
      ((pre.map Prod.fst).sum + degreeTotal (dataItems pre) + degreeTotal (dataItems post) + dim +
          degreeTotal ((dataItems (pre ++ post)).filter fun p => p.2 < a)).negOnePow *
        dataSign dim (pre ++ (q, some (t, a)) :: post) := by
  induction pre with
  | nil =>
    have hc : ∀ s : ℤ, crossParity [(s, a)] (dataItems post) =
        s * degreeTotal ((dataItems post).filter fun p => p.2 < a) := fun s => by
      simp [crossParity, degreeTotal]
    simp only [List.nil_append, dataSign, Option.toList_some, hc]
    rw [← mul_assoc, ← Int.negOnePow_add]
    congr 1
    refine (Int.negOnePow_eq_iff _ _).mpr ⟨-dim -
      degreeTotal ((dataItems post).filter fun p => p.2 < a), ?_⟩
    simp [degreeTotal, dataItems]
    ring
  | cons d pre ih =>
    have ih := ih fun p hp => ha p (by simp [dataItems_cons, hp])
    simp only [List.cons_append, dataSign, ih, dataItems_append, dataItems_cons,
      Option.toList_some, degreeTotal_append, crossParity_append_right, List.map_cons,
      List.sum_cons, List.filter_append]
    rw [← mul_assoc, ← mul_assoc, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    refine (Int.negOnePow_eq_iff _ _).mpr ?_
    rcases hd : d.2 with _ | ⟨s, b⟩
    · exact ⟨-d.1, by simp [degreeTotal, crossParity]; ring⟩
    · have hb : b ≠ a := ha (s, b) (by simp [dataItems_cons, hd])
      rcases lt_or_gt_of_ne hb with hlt | hlt
      · exact ⟨-d.1 - s, by simp [degreeTotal, crossParity, hlt, hlt.not_gt]; ring⟩
      · exact ⟨-d.1 - s, by simp [degreeTotal, crossParity, hlt, hlt.not_gt]; ring⟩

/-- **A propagator cut into two residual fields**: two new parameters in front of all others, the
second standing first. -/
theorem dataSign_insert_pair (dim : ℤ) (pre post : List (ℤ × Option (ℤ × ℕ))) (q q' t t' : ℤ)
    (h : ∀ p ∈ dataItems (pre ++ post), 2 ≤ p.2) :
    dataSign dim (pre ++ (q, some (t, 1)) :: (q', some (t', 0)) :: post) =
      ((t + t') * ((pre.map Prod.fst).sum + degreeTotal (dataItems pre) + dim) + q * t' +
          t * t').negOnePow * dataSign dim (pre ++ (q + q', none) :: post) := by
  induction pre with
  | nil =>
    have hpost : ∀ s b, b < 2 → crossParity [(s, b)] (dataItems post) = 0 := fun s b hb =>
      crossParity_eq_zero fun x hx y hy => by
        obtain rfl := List.mem_singleton.mp hx
        exact le_trans hb.le (h y (by simpa using hy))
    simp only [List.nil_append, dataSign, dataItems_cons, Option.toList_some, Option.toList_none,
      List.singleton_append]
    rw [← mul_assoc, ← mul_assoc, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    rw [crossParity_cons_right _ (t', 0), hpost t 1 one_lt_two, hpost t' 0 two_pos]
    congr 1
    simp [degreeTotal, crossParity, dataItems]
    ring
  | cons d pre ih =>
    have ih := ih fun p hp => h p (by
      simp only [dataItems_append, List.cons_append, dataItems_cons, List.mem_append] at hp ⊢
      tauto)
    simp only [List.cons_append, dataSign, ih, dataItems_append, dataItems_cons,
      Option.toList_some, Option.toList_none, degreeTotal_append, crossParity_append_right,
      List.map_cons, List.sum_cons, List.nil_append]
    rw [← mul_assoc, ← mul_assoc, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    refine (Int.negOnePow_eq_iff _ _).mpr ?_
    rcases hd : d.2 with _ | ⟨s, b⟩
    · exact ⟨0, by simp [degreeTotal, crossParity]; ring⟩
    · have hb : 2 ≤ b := h (s, b) (by simp [dataItems_cons, hd])
      exact ⟨0, by
        simp [degreeTotal, crossParity, show 0 < b by omega, show 1 < b by omega]; ring⟩

end BVBFV
