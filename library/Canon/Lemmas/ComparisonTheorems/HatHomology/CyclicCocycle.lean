/-
Flat functions on the Cayley graph of the symmetric group for the transpositions of cyclically
adjacent elements.
-/
import Canon.Lemmas.Coxeter.Cocycle
import Canon.Lemmas.Grid.Arc
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Flat functions for cyclically adjacent transpositions

The transpositions of `i` and its cyclic successor, for all `i` in `Fin n`, satisfy the relations of
the affine Coxeter group.  A function with values `±1` on the edges of their Cayley graph which is
trivial around these relations is a coboundary away from the last of the transpositions, and there
it is a coboundary up to the product of two values of a function on `Fin n`.  This is the first
cohomology of the lattice of translations of the affine group.

## Main results

* `ComparisonTheorems.HatHomology.exists_gauge_of_cyclic`: the two functions.
-/

namespace ComparisonTheorems.HatHomology

open Equiv

variable {n : ℕ}

/-- The transposition of an element of `Fin n` and its cyclic successor. -/
abbrev cycSwap (i : Fin n) : Perm (Fin n) :=
  swap i (finRotate n i)

/-- The cyclic successor of an element that is not the last one. -/
theorem finRotate_castSucc {m : ℕ} (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ := by
  ext
  rw [Grid.coe_finRotate_eq, if_neg (by simp; omega)]
  simp

/-- A function on permutations that is unchanged by the transpositions of adjacent elements other
than the first one depends only on the value at the first element. -/
theorem apply_eq_of_apply_zero_eq {k : ℕ} {α : Type*} {g : Perm (Fin (k + 2)) → α}
    (hg : ∀ x (i : Fin k), g (x * swap i.succ.castSucc i.succ.succ) = g x)
    {x y : Perm (Fin (k + 2))} (h : x 0 = y 0) : g x = g y := by
  have key : ∀ (w : Perm (Fin (k + 1))) (x : Perm (Fin (k + 2))),
      g (x * Perm.decomposeFin.symm (0, w)) = g x := by
    intro w
    induction w using Submonoid.induction_of_closure_eq_top_left
      (Perm.mclosure_swap_castSucc_succ k) with
    | one =>
      intro x
      congr 1
      convert mul_one x using 2
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    | mul_left s hs w ih =>
      obtain ⟨i, rfl⟩ := hs
      intro x
      have e : Perm.decomposeFin.symm ((0 : Fin (k + 2)), swap i.castSucc i.succ * w) =
          swap i.succ.castSucc i.succ.succ * Perm.decomposeFin.symm (0, w) := by
        ext j
        refine Fin.cases ?_ (fun l => ?_) j
        · simp [swap_apply_of_ne_of_ne, Fin.ext_iff]
        · simp only [Perm.decomposeFin_symm_apply_succ, Perm.mul_apply, swap_self, refl_apply]
          rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
      rw [e, ← mul_assoc, ih, hg]
  have hw : (x⁻¹ * y) 0 = 0 := by
    rw [Perm.mul_apply, ← h]
    exact x.symm_apply_apply 0
  obtain ⟨⟨p, w⟩, hpw⟩ := Perm.decomposeFin.symm.surjective (x⁻¹ * y)
  obtain rfl : p = 0 := by
    rw [← hpw] at hw
    simpa using hw
  rw [← key w x, hpw, mul_inv_cancel_left]

/-- Exchanging factors in an equation between products of units of `ℤ`. -/
theorem units_mul_eq_mul {a b c d : ℤˣ} (h : a * b = c * d) : b * d = a * c := by
  revert a b c d; decide

/-- Multiplying a product of units of `ℤ` twice by two others. -/
theorem units_eq_mul_mul (a b c d : ℤˣ) : c * d = a * b * (b * d * (a * c)) := by
  revert a b c d; decide

/-- **Flat functions for cyclically adjacent transpositions.**  Let `τ x i` be a sign for the edge
from `x` to its product with the transposition of `i` and its cyclic successor.  If `τ` has trivial
products around the commutation squares and the braid hexagons, then it is the coboundary of a
function `f` on permutations, except that at the last transposition the product of two values of a
function `u` enters. -/
theorem exists_gauge_of_cyclic {k : ℕ} {τ : Perm (Fin (k + 2)) → Fin (k + 2) → ℤˣ}
    (h1 : ∀ x i, τ (x * cycSwap i) i = τ x i)
    (h2 : ∀ x i j, i ≠ j → finRotate _ i ≠ j → finRotate _ j ≠ i →
      τ x i * τ (x * cycSwap i) j = τ x j * τ (x * cycSwap j) i)
    (h3 : ∀ x i j, finRotate _ i = j → finRotate _ j ≠ i →
      τ x i * τ (x * cycSwap i) j * τ (x * cycSwap i * cycSwap j) i =
        τ x j * τ (x * cycSwap j) i * τ (x * cycSwap j * cycSwap i) j) :
    ∃ (f : Perm (Fin (k + 2)) → ℤˣ) (u : Fin (k + 2) → ℤˣ), ∀ x i,
      τ x i = f x * f (x * cycSwap i) *
        if i = Fin.last (k + 1) then u (x i) * u (x (finRotate _ i)) else 1 := by
  set ρ := finRotate (k + 2)
  have hc : ∀ i : Fin (k + 1), ρ i.castSucc = i.succ := finRotate_castSucc
  have hs : ∀ i : Fin (k + 1), cycSwap i.castSucc = Perm.adjSwap i := fun i => by
    rw [cycSwap, finRotate_castSucc]
  have hρ : ∀ i, ((ρ i : Fin (k + 2)) : ℕ) = if (i : ℕ) + 1 = k + 2 then 0 else (i : ℕ) + 1 :=
    Grid.coe_finRotate_eq
  have hs' : ∀ (x : Perm (Fin (k + 2))) (i : Fin (k + 1)),
      x * ρ⁻¹ * cycSwap i.succ = x * Perm.adjSwap i * ρ⁻¹ := fun x i => by
    rw [cycSwap, ← hc i, swap_apply_apply]
    simp only [Perm.adjSwap, hc]
    group
  obtain ⟨f, hf⟩ := Perm.exists_sign_gauge_of_flat (fun x i => τ x i.castSucc)
    (fun x i => by rw [← hs, h1]; exact Int.units_mul_self _)
    (fun x i j hij => by
      have := h2 x i.castSucc j.castSucc
        (fun e => by simp [Fin.ext_iff] at e; omega)
        (fun e => by rw [hc] at e; simp [Fin.ext_iff] at e; omega)
        (fun e => by rw [hc] at e; simp [Fin.ext_iff] at e; omega)
      simpa only [hs] using this)
    (fun x i j hij => by
      have := h3 x i.castSucc j.castSucc
        (by rw [hc]; simp [Fin.ext_iff]; omega)
        (fun e => by rw [hc] at e; simp [Fin.ext_iff] at e; omega)
      simpa only [hs] using this)
  obtain ⟨f', hf'⟩ := Perm.exists_sign_gauge_of_flat (fun x i => τ (x * ρ⁻¹) i.succ)
    (fun x i => by rw [← hs', h1]; exact Int.units_mul_self _)
    (fun x i j hij => by
      have := h2 (x * ρ⁻¹) i.succ j.succ
        (fun e => by simp [Fin.ext_iff] at e; omega)
        (fun e => by
          have := congrArg Fin.val e
          rw [hρ] at this
          simp at this
          split_ifs at this
          all_goals omega)
        (fun e => by
          have := congrArg Fin.val e
          rw [hρ] at this
          simp at this
          split_ifs at this
          all_goals omega)
      simpa only [hs'] using this)
    (fun x i j hij => by
      have := h3 (x * ρ⁻¹) i.succ j.succ
        (by
          ext
          rw [hρ]
          have := j.isLt
          rw [if_neg (by simp; omega)]
          simp; omega)
        (fun e => by
          have := congrArg Fin.val e
          rw [hρ] at this
          simp at this
          split_ifs at this
          all_goals omega)
      simpa only [hs'] using this)
  have hF : ∀ x (i : Fin (k + 1)), τ x i.succ = f' (x * ρ) * f' (x * cycSwap i.succ * ρ) := by
    intro x i
    have h := hf' (x * ρ) i
    have e : x * ρ * Perm.adjSwap i = x * cycSwap i.succ * ρ := by
      have := hs' (x * ρ) i
      rw [mul_inv_cancel_right] at this
      rw [this, inv_mul_cancel_right]
    rwa [mul_inv_cancel_right, e] at h
  set g : Perm (Fin (k + 2)) → ℤˣ := fun x => f x * f' (x * ρ)
  have hg : ∀ x (i : Fin k), g (x * swap i.succ.castSucc i.succ.succ) = g x := by
    intro x i
    have e := hF x i.castSucc
    rw [Fin.succ_castSucc, hf x i.succ, hs i.succ] at e
    exact units_mul_eq_mul e
  have hu : ∀ x, g x = g (swap 0 (x 0)) := fun x =>
    apply_eq_of_apply_zero_eq hg (swap_apply_left 0 (x 0)).symm
  refine ⟨f, fun b => g (swap 0 b), fun x i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hlast : ρ (Fin.last (k + 1)) = 0 := finRotate_last
    have e : (x * cycSwap (Fin.last (k + 1))) 0 = x (Fin.last (k + 1)) := by
      rw [cycSwap, hlast, Perm.mul_apply, swap_apply_right]
    have h := hF x (Fin.last k)
    rw [Fin.succ_last] at h
    rw [if_pos rfl, hlast]
    beta_reduce
    rw [← hu x, ← e, ← hu, h]
    exact units_eq_mul_mul _ _ _ _
  · rw [if_neg (Fin.castSucc_ne_last j), mul_one, hf, hs]

end ComparisonTheorems.HatHomology
