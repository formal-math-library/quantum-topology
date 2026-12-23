import Canon.Burau.Basic
import Canon.Lemmas.Braid.HurwitzTuple
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Burau.ReducedVector
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# An explicit non-trivial braid in the kernel of the reduced Burau representation

Bigelow gives two braids of five strands, `A = ψ₁⁻¹ σ₄ ψ₁` and
`B = ψ₂⁻¹ σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄ ψ₂` with `ψ₁ = σ₃⁻¹ σ₂ σ₁² σ₂ σ₄³ σ₃ σ₂` and
`ψ₂ = σ₄⁻¹ σ₃ σ₂ σ₁⁻² σ₂ σ₁² σ₂² σ₁ σ₄⁵`, that do not commute although their reduced Burau
matrices do. Read on any number `n ≥ 5` of strands they still have these two properties:

* the matrices commute, by a computation with integer coefficient lists on the rows `0, …, 4`
  (`Burau.reducedBurau_bigelow_comm`); the other rows are those of the identity matrix;
* the braids do not commute, as the Hurwitz action of the two products on five elements of the
  dihedral group of order six differs (`Burau.bigelow_not_comm`).

* `Burau.exists_ne_one_reducedBurau_eq_one`: the resulting element of the kernel for `n ≥ 5`.
-/

namespace Burau

open Matrix LaurentPolynomial Braid.BraidGroup

/-- Bigelow's word `A = ψ₁⁻¹ σ₄ ψ₁`, with the generators numbered from `0`. -/
def bigelowA : List (Fin 4 × Bool) :=
  [(1, false), (2, false), (3, false), (3, false), (3, false), (1, false), (0, false), (0, false),
   (1, false), (2, true), (3, true), (2, false), (1, true), (0, true), (0, true), (1, true),
   (3, true), (3, true), (3, true), (2, true), (1, true)]

/-- Bigelow's word `B = ψ₂⁻¹ σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄ ψ₂`, with the generators numbered from `0`. -/
def bigelowB : List (Fin 4 × Bool) :=
  [(3, false), (3, false), (3, false), (3, false), (3, false), (0, false), (1, false), (1, false),
   (0, false), (0, false), (1, false), (0, true), (0, true), (1, false), (2, false), (3, true),
   (3, true), (2, true), (1, true), (0, true), (0, true), (1, true), (2, true), (3, true),
   (3, false), (2, true), (1, true), (0, false), (0, false), (1, true), (0, true), (0, true),
   (1, true), (1, true), (0, true), (3, true), (3, true), (3, true), (3, true), (3, true)]

variable {n : ℕ}

/-- A word on the first four generators, read on `n ≥ 5` strands. -/
def castWord (hn : 5 ≤ n) (w : List (Fin 4 × Bool)) : List (Fin (n - 1) × Bool) :=
  w.map fun a => (Fin.castLE (by omega) a.1, a.2)

/-- The letters of a word on the first four generators have the same numbers on `n` strands. -/
theorem map_val_castWord (hn : 5 ≤ n) (w : List (Fin 4 × Bool)) :
    (castWord hn w).map (fun a => (a.1.val, a.2)) = w.map fun a => (a.1.val, a.2) := by
  simp [castWord, Function.comp_def]

/-- Reading a word on more strands keeps the number of negative letters. -/
theorem countP_castWord (hn : 5 ≤ n) (w : List (Fin 4 × Bool)) :
    (castWord hn w).countP (fun a => !a.2) = w.countP (fun a => !a.2) := by
  simp [castWord, List.countP_map, Function.comp_def]

/-- The row vector with entry `1` in the place `j` of `N` places, as coefficient lists. -/
def unitRow (N j : ℕ) : List (List ℤ) := (List.range N).map fun l => if l = j then [1] else []

/-- The two products of Bigelow's words have the same rows in `N` places, for `N = 4` and
`N = 5`, after clearing the negative powers of the parameter. -/
theorem redRun_bigelow_eqv : ∀ N ∈ [4, 5], ∀ j < N, ∀ l < N,
    polyEqv ((redRun ((bigelowA ++ bigelowB).map fun a => (a.1.val, a.2)) (unitRow N j)).getD l [])
      ((redRun ((bigelowB ++ bigelowA).map fun a => (a.1.val, a.2)) (unitRow N j)).getD l []) =
      true := by
  decide +kernel

/-- A row vector given by a list has no entries beyond the list. -/
theorem polyAt_getD_redRun {R : Type*} [CommRing R] (x : R) (w : List (ℕ × Bool))
    (L : List (List ℤ)) {l : ℕ} (h : L.length ≤ l) :
    polyAt x ((redRun w L).getD l []) = 0 := by
  induction w generalizing L with
  | nil => exact polyAt_getD_of_length_le x L h
  | cons a w ih => exact ih (redAt a.2 [] a.1 L) (by rw [length_redAt]; exact h)

/-- Bigelow's two products have the same reduced Burau matrix on `n ≥ 5` strands. -/
theorem reducedBurau_bigelow_comm (hn : 5 ≤ n) :
    reducedBurau n (mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB)))) =
      reducedBurau n (mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA)))) := by
  have hρ : ∀ i : Fin (n - 1), (reducedBurau n (σ i)).val = reducedMat (T 1) i := fun i => by
    rw [reducedBurau, lift_σ, IsUnit.unit_spec, reducedGeneratorMatrix_eq_reducedMat]
  refine Units.ext (Matrix.ext fun j l => ?_)
  suffices h : Pi.single j 1 ᵥ* (reducedBurau n
        (mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB))))).val =
      Pi.single j 1 ᵥ* (reducedBurau n
        (mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA))))).val by
    simpa [Matrix.single_one_vecMul] using congrFun h l
  rcases lt_or_ge j.val 5 with hj | hj
  · obtain ⟨N, hN, hNn, hjN⟩ : ∃ N ∈ [4, 5], N ≤ n - 1 ∧ j.val < N := by
      rcases eq_or_lt_of_le hn with h5 | h5
      · exact ⟨4, by simp, by omega, by omega⟩
      · exact ⟨5, by simp, by omega, hj⟩
    have hN4 : 4 ≤ N := by simp at hN; omega
    have hlen : (unitRow N j.val).length = N := by simp [unitRow]
    have hmem : ∀ w : List (Fin 4 × Bool), ∀ a ∈ castWord hn w,
        a.1.val < (unitRow N j.val).length := by
      intro w a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      have := b.1.isLt
      simp only [hlen, Fin.val_castLE]
      omega
    have hunit : (polyVec (T 1) (unitRow N j.val) : Fin (n - 1) → LaurentPolynomial ℤ) =
        Pi.single j 1 := by
      funext p
      rcases eq_or_ne p j with rfl | hp
      · simp [polyVec, unitRow, List.getD, hjN, polyAt]
      · have hp' : p.val ≠ j.val := fun e => hp (Fin.ext e)
        rcases lt_or_ge p.val N with hpN | hpN
        · simp [polyVec, unitRow, List.getD, hpN, hp, hp', polyAt]
        · rw [polyVec, polyAt_getD_of_length_le (T 1 : LaurentPolynomial ℤ) _
            (le_of_eq_of_le hlen hpN), Pi.single_eq_of_ne hp]
    have e1 := pow_smul_vecMul_mk (T 1 : LaurentPolynomial ℤ) (reducedBurau n) hρ
      (castWord hn (bigelowA ++ bigelowB)) (unitRow N j.val) (by omega) (hmem _)
    have e2 := pow_smul_vecMul_mk (T 1 : LaurentPolynomial ℤ) (reducedBurau n) hρ
      (castWord hn (bigelowB ++ bigelowA)) (unitRow N j.val) (by omega) (hmem _)
    rw [hunit, map_val_castWord, countP_castWord, List.countP_append] at e1
    rw [hunit, map_val_castWord, countP_castWord, List.countP_append, Nat.add_comm] at e2
    have hu : IsUnit ((T 1 : LaurentPolynomial ℤ) ^
        (bigelowA.countP (fun a => !a.2) + bigelowB.countP (fun a => !a.2))) :=
      (isUnit_T 1).pow _
    refine hu.smul_left_cancel.1 ?_
    rw [e1, e2]
    funext p
    rcases lt_or_ge p.val N with hpN | hpN
    · exact polyAt_eq_of_polyEqv _ _ _ (redRun_bigelow_eqv N hN j.val hjN p.val hpN)
    · simp only [polyVec, polyAt_getD_redRun (T 1 : LaurentPolynomial ℤ) _ _
        (le_of_eq_of_le hlen hpN)]
  · have key : ∀ w : List (Fin 4 × Bool),
        (Pi.single j 1 : Fin (n - 1) → LaurentPolynomial ℤ) ᵥ*
          (reducedBurau n (mk n (FreeGroup.mk (castWord hn w)))).val = Pi.single j 1 := by
      intro w
      induction w with
      | nil =>
        have h : (FreeGroup.mk (castWord hn [])) = 1 := rfl
        simp [h]
      | cons a w ih =>
        have hfix : (Pi.single j 1 : Fin (n - 1) → LaurentPolynomial ℤ) ᵥ*
            (reducedBurau n (σ (Fin.castLE (by omega) a.1))).val = Pi.single j 1 := by
          rw [hρ]
          refine vecMul_reducedMat_of_eq_zero _ _ _ fun l hl => Pi.single_eq_of_ne ?_ _
          rintro rfl
          have := a.1.isLt
          simp only [Fin.val_castLE] at hl
          omega
        obtain ⟨i, s⟩ := a
        rw [show castWord hn ((i, s) :: w) = (Fin.castLE (by omega) i, s) :: castWord hn w
          from rfl, mk_mk_cons, map_mul, Units.val_mul, ← Matrix.vecMul_vecMul]
        suffices h : (Pi.single j 1 : Fin (n - 1) → LaurentPolynomial ℤ) ᵥ*
            (reducedBurau n (bif s then σ (Fin.castLE (by omega) i)
              else (σ (Fin.castLE (by omega) i))⁻¹)).val = Pi.single j 1 by
          rw [h, ih]
        cases s
        · rw [cond_false]
          conv_lhs => rw [← hfix]
          rw [Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
            Units.val_one, Matrix.vecMul_one]
        · exact hfix
    rw [key, key]

/-- The tuple of elements of the dihedral group of order six that tells Bigelow's products
apart. -/
def bigelowTuple : List (DihedralGroup 3) :=
  [1, DihedralGroup.sr 0, DihedralGroup.sr 0, DihedralGroup.sr 0, DihedralGroup.sr 2]

/-- The two products of Bigelow's words act differently on `bigelowTuple`. -/
theorem hurwitzRun_bigelow_ne :
    Braid.hurwitzRun ((bigelowA ++ bigelowB).map fun a => (a.1.val, a.2)) bigelowTuple ≠
      Braid.hurwitzRun ((bigelowB ++ bigelowA).map fun a => (a.1.val, a.2)) bigelowTuple := by
  decide +kernel

/-- Bigelow's two braids do not commute on any number `n ≥ 5` of strands. -/
theorem bigelow_not_comm (hn : 5 ≤ n) :
    mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB))) ≠
      mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA))) := by
  have hmem : ∀ w : List (Fin 4 × Bool), ∀ a ∈ castWord hn w,
      a.1.val + 1 < bigelowTuple.length := by
    intro w a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    have := b.1.isLt
    simp only [bigelowTuple, List.length_cons, List.length_nil, Fin.val_castLE]
    omega
  refine mk_mk_ne_of_hurwitzRun_ne _ _ bigelowTuple (hmem _) (hmem _) ?_
  rw [map_val_castWord, map_val_castWord]
  exact hurwitzRun_bigelow_ne

/-- **The reduced Burau representation is not faithful on five or more strands**: the commutator
of Bigelow's two braids is not trivial and has the identity as its matrix. -/
theorem exists_ne_one_reducedBurau_eq_one (hn : 5 ≤ n) :
    ∃ β : Braid.BraidGroup n, β ≠ 1 ∧ reducedBurau n β = 1 :=
  ⟨mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB))) *
      (mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA))))⁻¹,
    fun h => bigelow_not_comm hn (mul_inv_eq_one.1 h),
    by rw [map_mul, map_inv, reducedBurau_bigelow_comm hn, mul_inv_cancel]⟩

end Burau
