import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A module of rank three over a quiver Hecke algebra with two colours

Let `Q` be the matrix of two colours `s`, `t` joined by an arrow, with `Q_st = v - u` and
`Q_ts = u - v`, and let one strand have the colour `t` and two strands the colour `s`. The quiver
Hecke algebra `H_3(Q)` acts on `ℤ³`: the first two basis vectors belong to the sequence `(t, s, s)`
and the third one to `(s, t, s)`.
-/

noncomputable section

open MvPolynomial QuiverHecke

namespace ComplementaryLemmas.ThreeStrands

/-- `(a u + b v)(y₀, y₁) e = a y₀ e + b y₁ e`. -/
theorem evalMul_linear {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (a b : k) (y : Fin 2 → A)
    (e : A) : evalMul (C a * X 0 + C b * X 1) y e = a • (y 0 * e) + b • (y 1 * e) := by
  have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    have := DFunLike.congr_fun h 0
    simp at this
  have hs : (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) k).support ⊆
      {Finsupp.single 0 1, Finsupp.single 1 1} := by
    intro s hs
    by_contra h
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [mem_support_iff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X,
      if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at hs
    simp at hs
  rw [evalMul, Finset.sum_subset hs fun s _ h => by rw [notMem_support_iff.mp h, zero_smul],
    Finset.sum_pair hne]
  simp [coeff_X, hne, hne.symm]

/-- `(x₂ - x₀)⁻¹ (f(x₂, x₁) - f(x₀, x₁)) e = a e` for `f = a u + b v`. -/
theorem braidRHS_linear {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (a b : k)
    (x₀ x₁ x₂ e : A) : braidRHS (C a * X 0 + C b * X 1) x₀ x₁ x₂ e = a • e := by
  have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    have := DFunLike.congr_fun h 0
    simp at this
  have hs : (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) k).support ⊆
      {Finsupp.single 0 1, Finsupp.single 1 1} := by
    intro s hs
    by_contra h
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [mem_support_iff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X,
      if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at hs
    simp at hs
  rw [braidRHS, Finset.sum_subset hs fun s _ h => by simp [notMem_support_iff.mp h],
    Finset.sum_pair hne]
  simp [coeff_X, hne, hne.symm]

/-- The matrices of the generators of `H_3(Q)` on `ℤ³`, with `t = true` and `s = false`. -/
def gens : Gen Bool 3 → Matrix (Fin 3) (Fin 3) ℤ
  | .idem ν => if ν = ![true, false, false] then !![1, 0, 0; 0, 1, 0; 0, 0, 0] else
      if ν = ![false, true, false] then !![0, 0, 0; 0, 0, 0; 0, 0, 1] else 0
  | .dot a ν => if ν = ![true, false, false] then
      (if a = 1 then !![0, -1, 0; 0, 0, 0; 0, 0, 0] else
        if a = 2 then !![0, 1, 0; 0, 0, 0; 0, 0, 0] else 0) else 0
  | .cross i ν => if ν = ![true, false, false] then
      (if i.1 = 0 then !![0, 0, 0; 0, 0, 0; 0, 1, 0] else !![0, 0, 0; 1, 0, 0; 0, 0, 0]) else
      if ν = ![false, true, false] ∧ i.1 = 0 then !![0, 0, 1; 0, 0, 0; 0, 0, 0] else 0

/-- The matrices of two idempotents are equal or have the product `0`. -/
theorem gens_idem_mul_idem : ∀ ν ν' : Fin 3 → Bool, gens (.idem ν) * gens (.idem ν') =
    if ν = ν' then gens (.idem ν) else 0 := by
  decide +kernel

/-- A dot keeps the sequence of colours. -/
theorem gens_dot : ∀ (a : Fin 3) (ν : Fin 3 → Bool),
    gens (.dot a ν) = gens (.idem ν) * gens (.dot a ν) * gens (.idem ν) := by
  decide +kernel

/-- A crossing exchanges two neighbouring colours. -/
theorem gens_cross : ∀ (i : Fin (3 - 1)) (ν : Fin 3 → Bool),
    gens (.cross i ν) = gens (.idem (ν ∘ ⇑(sw i))) * gens (.cross i ν) * gens (.idem ν) := by
  decide +kernel

/-- Dots commute. -/
theorem gens_dot_mul_dot : ∀ (a b : Fin 3) (ν : Fin 3 → Bool),
    gens (.dot a ν) * gens (.dot b ν) = gens (.dot b ν) * gens (.dot a ν) := by
  decide +kernel

/-- The square of a crossing. -/
theorem gens_cross_mul_cross : ∀ (i : Fin (3 - 1)) (ν : Fin 3 → Bool),
    gens (.cross i (ν ∘ ⇑(sw i))) * gens (.cross i ν) =
      (if ν (lft i) = ν (rgt i) then 0 else if ν (lft i) then 1 else -1 : ℤ) •
          (gens (.dot (lft i) ν) * gens (.idem ν)) +
        (if ν (lft i) = ν (rgt i) then 0 else if ν (lft i) then -1 else 1 : ℤ) •
          (gens (.dot (rgt i) ν) * gens (.idem ν)) := by
  decide +kernel

/-- The braid relation. -/
theorem gens_braid : ∀ (i j : Fin (3 - 1)) (ν : Fin 3 → Bool), j.1 = i.1 + 1 →
    gens (.cross j (ν ∘ ⇑(sw j) ∘ ⇑(sw i))) * gens (.cross i (ν ∘ ⇑(sw j))) * gens (.cross j ν) -
      gens (.cross i (ν ∘ ⇑(sw i) ∘ ⇑(sw j))) * gens (.cross j (ν ∘ ⇑(sw i))) * gens (.cross i ν) =
    if ν (lft i) = ν (rgt j) then
      (if ν (lft i) = ν (rgt i) then 0 else if ν (lft i) then 1 else -1 : ℤ) • gens (.idem ν)
    else 0 := by
  decide +kernel

/-- The relation between a crossing and a dot. -/
theorem gens_cross_mul_dot : ∀ (i : Fin (3 - 1)) (a : Fin 3) (ν : Fin 3 → Bool),
    gens (.cross i ν) * gens (.dot a ν) - gens (.dot (sw i a) (ν ∘ ⇑(sw i))) * gens (.cross i ν) =
      if ν (lft i) = ν (rgt i) then (if a = lft i then -gens (.idem ν) else
        if a = rgt i then gens (.idem ν) else 0) else 0 := by
  decide +kernel

/-- The action of `H_3(Q)` on `ℤ³`. The condition on `Q` says that `Q_st = v - u`, `Q_ts = u - v`
and `Q_ss = Q_tt = 0`. -/
theorem exists_algHom {Q : Matrix Bool Bool (MvPolynomial (Fin 2) ℤ)}
    (hQ : ∀ i j, Q i j = C (if i = j then 0 else if i then 1 else -1) * X 0 +
      C (if i = j then 0 else if i then -1 else 1) * X 1) :
    ∃ ρ : Hull Q 3 ∅ →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℤ, ∀ g, ρ (Hull.gen Q 3 ∅ g) = gens g := by
  have h : ∀ ⦃a b : FreeAlgebra ℤ (Gen Bool 3)⦄,
      (Rel Q a b ∨ a ∈ (∅ : Set (FreeAlgebra ℤ (Gen Bool 3))) ∧ b = 0) →
        FreeAlgebra.lift ℤ gens a = FreeAlgebra.lift ℤ gens b := by
    rintro a b (h | ⟨h, -⟩)
    · cases h with
      | idem ν ν' =>
        rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, gens_idem_mul_idem]
        split_ifs <;> simp
      | dot a ν => simpa using gens_dot a ν
      | cross i ν => simpa using gens_cross i ν
      | dot_comm a b ν => simpa using gens_dot_mul_dot a b ν
      | quad i ν =>
        rw [hQ, evalMul_linear, map_add, map_smul, map_smul, map_mul, map_mul, map_mul]
        simp only [FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact gens_cross_mul_cross i ν
      | far i j ν h => omega
      | braid i j ν h =>
        rw [hQ, braidRHS_linear, apply_ite (FreeAlgebra.lift ℤ gens), map_smul, map_zero]
        simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]
        exact gens_braid i j ν h
      | mixed i a ν =>
        simp only [apply_ite (FreeAlgebra.lift ℤ gens), map_sub, map_mul, map_neg, map_zero,
          FreeAlgebra.lift_ι_apply]
        exact gens_cross_mul_dot i a ν
    · exact absurd h (Set.notMem_empty _)
  exact ⟨RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ gens, h⟩, fun g => by simp [Hull.gen]⟩

end ComplementaryLemmas.ThreeStrands
