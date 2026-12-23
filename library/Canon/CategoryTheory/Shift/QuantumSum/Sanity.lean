/-
Tests for the direct sum attached to a quantum integer.
-/
import Canon.CategoryTheory.Shift.QuantumSum
import Canon.Lemmas.CategoryTheory.ShiftSum
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Data.Int.Interval

/-!
# Tests for `CategoryTheory.quantumSum`

In any preadditive category with finite direct sums and a shift:

* small cases: `⊕_[0] x` is a zero object (`isZero_quantumSum_zero`), `⊕_[1] x` is `x`
  (`nonempty_quantumSum_one_iso`) and `⊕_[2] x` is `x{1} ⊕ x{-1}` (`nonempty_quantumSum_two_iso`);
* the choice of the direct sum does not matter: every direct sum of the objects `x{a - 1 - 2k}`
  is isomorphic to `⊕_[a] x` (`nonempty_iso_quantumSum_of_isBilimit`);
* the shifts are symmetric: `⊕_[a] x` is also the direct sum of the `x{1 - a + 2k}`
  (`nonempty_quantumSum_iso_rev`).

In the category of complexes of vector spaces over `ℚ`, with the shift
`(x⟦t⟧).X b = x.X (b + t)`:

* the dimension of `⊕_[a] x` in degree `b` is the sum of the dimensions of `x` in the degrees
  `b + a - 1 - 2k` (`finrank_quantumSum_X`);
* for `x` the complex `ℚ` in degree `0`, the object `⊕_[a] x` has dimension `1` in the `a`
  degrees `a - 1, a - 3, …, 1 - a` and `0` in all others (`finrank_quantumSum_rationalLine_X`,
  with the cases `a = 2`, `a = 3` in `finrank_quantumSum_two_rationalLine_X` and
  `finrank_quantumSum_three_rationalLine_X`), so that its total dimension is `a`
  (`sum_finrank_quantumSum_rationalLine`);
* the shifts matter: `⊕_[2] x` is not isomorphic to `x ⊕ x`
  (`not_nonempty_quantumSum_two_iso_biprod`), and `⊕_[2] x` is not isomorphic to `⊕_[3] x`
  (`not_nonempty_quantumSum_two_iso_three`).
-/

namespace CategoryTheory

universe v u

open Limits ShiftSum

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

/-- For `a = 0` the sum `⊕_[0] x` has no summand: it is a zero object. -/
theorem isZero_quantumSum_zero (x : C) : IsZero (quantumSum 0 x) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => j.elim0)

/-- For `a = 1` the sum `⊕_[1] x` is `x` itself: its one summand is `x{0}`. -/
theorem nonempty_quantumSum_one_iso (x : C) : Nonempty (quantumSum 1 x ≅ x) :=
  ⟨biproductUniqueIso (fun k : Fin 1 => x⟦((1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)⟧) ≪≫
    eqToIso (congrArg (fun n : ℤ => x⟦n⟧) (by simp)) ≪≫ (shiftFunctorZero C ℤ).app x⟩

omit [HasShift C ℤ] in
/-- A direct sum of two objects indexed by `Fin 2` is their binary direct sum. -/
theorem nonempty_biproduct_fin_two_iso (f : Fin 2 → C) {y z : C} (h₀ : f 0 = y) (h₁ : f 1 = z) :
    Nonempty (⨁ f ≅ y ⊞ z) := by
  subst h₀ h₁
  refine ⟨⟨biprod.lift (biproduct.π f 0) (biproduct.π f 1),
    biprod.fst ≫ biproduct.ι f 0 + biprod.snd ≫ biproduct.ι f 1, ?_, ?_⟩⟩
  · rw [Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
      ← Fin.sum_univ_two fun j => biproduct.π f j ≫ biproduct.ι f j]
    exact biproduct.total
  · have h₀₁ : biproduct.ι f 0 ≫ biproduct.π f 1 = 0 := biproduct.ι_π_ne f (by decide)
    have h₁₀ : biproduct.ι f 1 ≫ biproduct.π f 0 = 0 := biproduct.ι_π_ne f (by decide)
    ext <;> simp [Preadditive.add_comp, h₀₁, h₁₀]

/-- For `a = 2` the sum `⊕_[2] x` is `x{1} ⊕ x{-1}`. -/
theorem nonempty_quantumSum_two_iso (x : C) :
    Nonempty (quantumSum 2 x ≅ x⟦(1 : ℤ)⟧ ⊞ x⟦(-1 : ℤ)⟧) :=
  nonempty_biproduct_fin_two_iso (fun k : Fin 2 => x⟦((2 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)⟧)
    (congrArg (fun n : ℤ => x⟦n⟧) (by norm_num)) (congrArg (fun n : ℤ => x⟦n⟧) (by norm_num))

/-- The choice of a direct sum does not matter: the point of every bilimit bicone over the
objects `x{a - 1 - 2k}`, `k = 0, …, a - 1`, is isomorphic to `⊕_[a] x`. -/
theorem nonempty_iso_quantumSum_of_isBilimit (a : ℕ) (x : C)
    {b : Bicone fun k : Fin a => x⟦(a : ℤ) - 1 - 2 * (k : ℤ)⟧} (hb : b.IsBilimit) :
    Nonempty (b.pt ≅ quantumSum a x) :=
  ⟨biproduct.uniqueUpToIso _ hb⟩

/-- The shifts of `⊕_[a] x` are symmetric: read upwards from `1 - a`, it is the direct sum of
the objects `x{1 - a + 2k}`, `k = 0, …, a - 1`. -/
theorem nonempty_quantumSum_iso_rev (a : ℕ) (x : C) :
    Nonempty (quantumSum a x ≅ ⨁ fun k : Fin a => x⟦(1 : ℤ) - a + 2 * (k : ℤ)⟧) :=
  ⟨biproduct.whiskerEquiv Fin.revPerm fun j =>
    eqToIso (congrArg (fun n : ℤ => x⟦n⟧) (by
      have := j.2
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega))⟩

end General

section Complexes

attribute [local instance] hasFiniteBiproducts_cochainComplex finite_rationalLine_X

/-- For a complex `x` of finite-dimensional vector spaces over `ℚ`, the dimension of `⊕_[a] x`
in degree `b` is the sum of the dimensions of `x` in the degrees `b + a - 1 - 2k`,
`k = 0, …, a - 1`. -/
theorem finrank_quantumSum_X (a : ℕ) (x : CochainComplex (ModuleCat.{0} ℚ) ℤ)
    [∀ i, Module.Finite ℚ (x.X i)] (b : ℤ) :
    Module.finrank ℚ ((quantumSum a x).X b) =
      ∑ k : Fin a, Module.finrank ℚ (x.X (b + ((a : ℤ) - 1 - 2 * (k : ℤ)))) :=
  finrank_biproduct_shift_X _ x b

/-- For the complex `ℚ` in degree `0`, the object `⊕_[a] ℚ` has dimension `1` in the degrees
`b` with `|b| < a` and `b ≡ a - 1` modulo `2`, which are `a - 1, a - 3, …, 1 - a`, and dimension
`0` in every other degree. -/
theorem finrank_quantumSum_rationalLine_X (a : ℕ) (b : ℤ) :
    Module.finrank ℚ ((quantumSum a rationalLine).X b) =
      if |b| < (a : ℤ) ∧ Even (b + a + 1) then 1 else 0 := by
  have key : Module.finrank ℚ ((quantumSum a rationalLine).X b) =
      (Finset.univ.filter fun k : Fin a => b + ((a : ℤ) - 1 - 2 * (k : ℤ)) = 0).card :=
    finrank_biproduct_shift_rationalLine_X _ b
  rw [key]
  split_ifs with h
  · obtain ⟨h₁, c, hc⟩ := h
    rw [abs_lt] at h₁
    rw [Finset.card_eq_one]
    refine ⟨⟨(c - 1).toNat, by omega⟩, ?_⟩
    ext k
    have := k.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    have := k.2
    exact h ⟨by rw [abs_lt]; omega, ⟨(k : ℤ) + 1, by omega⟩⟩

/-- The object `⊕_[2] ℚ` has dimension `1` in the degrees `1` and `-1` and `0` elsewhere. -/
theorem finrank_quantumSum_two_rationalLine_X (b : ℤ) :
    Module.finrank ℚ ((quantumSum 2 rationalLine).X b) = if b = 1 ∨ b = -1 then 1 else 0 := by
  rw [finrank_quantumSum_rationalLine_X]
  refine if_congr ⟨fun ⟨h₁, c, hc⟩ => ?_, fun h => ⟨?_, ?_⟩⟩ rfl rfl
  · rw [abs_lt] at h₁
    push_cast at h₁ hc
    omega
  · rcases h with rfl | rfl <;> norm_num
  · rcases h with rfl | rfl <;> decide

/-- The object `⊕_[3] ℚ` has dimension `1` in the degrees `2`, `0` and `-2` and `0`
elsewhere. -/
theorem finrank_quantumSum_three_rationalLine_X (b : ℤ) :
    Module.finrank ℚ ((quantumSum 3 rationalLine).X b) =
      if b = 2 ∨ b = 0 ∨ b = -2 then 1 else 0 := by
  rw [finrank_quantumSum_rationalLine_X]
  refine if_congr ⟨fun ⟨h₁, c, hc⟩ => ?_, fun h => ⟨?_, ?_⟩⟩ rfl rfl
  · rw [abs_lt] at h₁
    push_cast at h₁ hc
    omega
  · rcases h with rfl | rfl | rfl <;> norm_num
  · rcases h with rfl | rfl | rfl <;> decide

/-- The object `⊕_[a] ℚ` has total dimension `a`: it has `a` summands. -/
theorem sum_finrank_quantumSum_rationalLine (a : ℕ) :
    ∑ b ∈ Finset.Icc (-(a : ℤ)) a, Module.finrank ℚ ((quantumSum a rationalLine).X b) = a := by
  have key : ∀ b : ℤ, Module.finrank ℚ ((quantumSum a rationalLine).X b) =
      ∑ k : Fin a, if b + ((a : ℤ) - 1 - 2 * (k : ℤ)) = 0 then 1 else 0 := fun b =>
    (finrank_biproduct_shift_rationalLine_X _ b).trans (Finset.card_filter _ _)
  rw [Finset.sum_congr rfl fun b _ => key b, Finset.sum_comm]
  have h : ∀ k : Fin a, ∑ b ∈ Finset.Icc (-(a : ℤ)) a,
      (if b + ((a : ℤ) - 1 - 2 * (k : ℤ)) = 0 then 1 else 0) = 1 := fun k => by
    have := k.2
    rw [Finset.sum_eq_single_of_mem (2 * (k : ℤ) + 1 - a) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      fun b _ hb => if_neg fun h => hb (by omega)]
    exact if_pos (by ring)
  rw [Finset.sum_congr rfl fun k _ => h k]
  simp

/-- The shifts matter: `⊕_[2] ℚ` is not isomorphic to `ℚ ⊕ ℚ`, which has dimension `2` in
degree `0`. -/
theorem not_nonempty_quantumSum_two_iso_biprod :
    ¬ Nonempty (quantumSum 2 rationalLine ≅ rationalLine ⊞ rationalLine) := by
  rintro ⟨e⟩
  have e₀ := (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).mapIso e ≪≫
    HomologicalComplex.biprodXIso rationalLine rationalLine 0 ≪≫ ModuleCat.biprodIsoProd _ _
  have h := e₀.toLinearEquiv.finrank_eq
  have h' : Module.finrank ℚ ((quantumSum 2 rationalLine).X 0) = 0 := by
    rw [finrank_quantumSum_two_rationalLine_X]
    decide
  change Module.finrank ℚ ((quantumSum 2 rationalLine).X 0) =
    Module.finrank ℚ (rationalLine.X 0 × rationalLine.X 0) at h
  rw [h', Module.finrank_prod, finrank_rationalLine_X, if_pos rfl] at h
  exact absurd h (by decide)

/-- The objects `⊕_[2] ℚ` and `⊕_[3] ℚ` are not isomorphic: in degree `0` the first has
dimension `0` and the second has dimension `1`. -/
theorem not_nonempty_quantumSum_two_iso_three :
    ¬ Nonempty (quantumSum 2 rationalLine ≅ quantumSum 3 rationalLine) := by
  rintro ⟨e⟩
  have h := ((HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).mapIso
    e).toLinearEquiv.finrank_eq
  change Module.finrank ℚ ((quantumSum 2 rationalLine).X 0) =
    Module.finrank ℚ ((quantumSum 3 rationalLine).X 0) at h
  rw [finrank_quantumSum_two_rationalLine_X, finrank_quantumSum_three_rationalLine_X] at h
  exact absurd h (by decide)

end Complexes

end CategoryTheory
