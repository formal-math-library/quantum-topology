import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# The sign of the degree on a dg module

The involution of a dg module that is `(-1)ⁿ` in degree `n` and the projection to the even
degrees, as cases of a map that multiplies each degree by an integer.

## Main definitions and results

* `DerivedGeometry.DGModule.degreeScale M c`, which commutes with maps of degree zero.
* `DerivedGeometry.DGModule.signMap M`, with its square and its commutation with the differential.
* `DerivedGeometry.DGModule.evenMap M`: the even part, with the same.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} (M : DGModule A)

/-- The map that multiplies the piece of degree `n` by `c n`. -/
noncomputable def degreeScale (c : ℤ → ℤ) : M.carrier →+ M.carrier :=
  let _ := M.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun n => c n • (M.deg n).subtype).comp
    (decomposeAddEquiv M.deg).toAddMonoidHom

theorem degreeScale_of_mem (c : ℤ → ℤ) {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    M.degreeScale c x = c n • x := by
  let _ := M.isInternal.chooseDecomposition
  simp [degreeScale, decompose_of_mem M.deg hx]

/-- Additive maps of degree zero commute with the scalings of the degrees. -/
theorem map_degreeScale (c : ℤ → ℤ) {N : DGModule B} (f : M.carrier →+ N.carrier)
    (hf : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → f x ∈ N.deg n) (x : M.carrier) :
    f (M.degreeScale c x) = N.degreeScale c (f x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmem n x hx => rw [M.degreeScale_of_mem c hx, map_zsmul, N.degreeScale_of_mem c (hf hx)]

/-- Scalars of degree zero commute with the scalings of the degrees. -/
theorem degreeScale_smul (c : ℤ → ℤ) {a : A.carrier} (ha : a ∈ A.deg 0) (x : M.carrier) :
    M.degreeScale c (a • x) = a • M.degreeScale c x := by
  refine (M.map_degreeScale c (N := M) (DistribSMul.toAddMonoidHom M.carrier a) ?_ x).symm
  intro n y hy
  simpa using M.smul_mem ha hy

/-- The map that multiplies the piece of degree `n` by `(-1)ⁿ`. -/
noncomputable def signMap : M.carrier →+ M.carrier := M.degreeScale fun n => n.negOnePow

theorem signMap_of_mem {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    M.signMap x = (n.negOnePow : ℤ) • x :=
  M.degreeScale_of_mem _ hx

theorem signMap_signMap (x : M.carrier) : M.signMap (M.signMap x) = x := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmem n x hx =>
    rw [M.signMap_of_mem hx, map_zsmul, M.signMap_of_mem hx, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

theorem signMap_d (x : M.carrier) : M.signMap (M.d x) = -M.d (M.signMap x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp [hx, hy, add_comm]
  | hmem n x hx =>
    rw [M.signMap_of_mem hx, map_zsmul, M.signMap_of_mem (M.d_mem hx), ← neg_smul,
      Int.negOnePow_sub]
    simp

/-- Additive maps of degree zero commute with the sign. -/
theorem map_signMap {N : DGModule B} (f : M.carrier →+ N.carrier)
    (hf : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → f x ∈ N.deg n) (x : M.carrier) :
    f (M.signMap x) = N.signMap (f x) :=
  M.map_degreeScale _ f hf x

/-- Scalars of degree zero commute with the sign. -/
theorem signMap_smul {a : A.carrier} (ha : a ∈ A.deg 0) (x : M.carrier) :
    M.signMap (a • x) = a • M.signMap x :=
  M.degreeScale_smul _ ha x

/-- The projection to the even degrees. -/
noncomputable def evenMap : M.carrier →+ M.carrier :=
  M.degreeScale fun n => if Even n then 1 else 0

theorem evenMap_of_mem {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    M.evenMap x = if Even n then x else 0 :=
  (M.degreeScale_of_mem _ hx).trans (by split_ifs <;> simp)

theorem evenMap_evenMap (x : M.carrier) : M.evenMap (M.evenMap x) = M.evenMap x := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmem n x hx => by_cases h : Even n <;> simp [M.evenMap_of_mem hx, h]

theorem d_evenMap (x : M.carrier) : M.d (M.evenMap x) = M.d x - M.evenMap (M.d x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]; abel
  | hmem n x hx =>
    rw [M.evenMap_of_mem hx, M.evenMap_of_mem (M.d_mem hx)]
    rcases Int.even_or_odd n with h | h
    · rw [if_pos h, if_neg (Int.not_even_iff_odd.2 (h.sub_odd odd_one)), sub_zero]
    · rw [if_neg (Int.not_even_iff_odd.2 h), if_pos (h.sub_odd odd_one), map_zero, sub_self]

/-- The sign is the even part less the odd part. -/
theorem evenMap_sub_eq_signMap (x : M.carrier) :
    M.evenMap x - (x - M.evenMap x) = M.signMap x := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, ← hx, ← hy]; abel
  | hmem n x hx =>
    by_cases h : Even n
    · simp [M.evenMap_of_mem hx, M.signMap_of_mem hx, h, Int.negOnePow_even n h]
    · simp [M.evenMap_of_mem hx, M.signMap_of_mem hx, h,
        Int.negOnePow_odd n (Int.not_even_iff_odd.1 h)]

/-- Scalars that are cycles of degree zero commute with the differential. -/
theorem d_smul_of_cycle {a : A.carrier} (ha : a ∈ A.deg 0) (hd : A.d a = 0) (x : M.carrier) :
    M.d (a • x) = a • M.d x := by
  rw [M.d_smul x ha, hd, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

end DerivedGeometry.DGModule
