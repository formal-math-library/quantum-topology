/-
The even and the odd part of the universal enveloping superalgebra.
-/
import Canon.Lemmas.LieSuper.Enveloping

/-!
# The grading of the universal enveloping superalgebra

A superalgebra is a super vector space whose product adds the degrees.  The algebra `U(g)` of a
Lie superalgebra `g` is a superalgebra in exactly one way if the elements of `g` are to keep their
degrees, and in this way its parts are `LieSuper.UniversalEnveloping.part g`.

## Main results

* `Checks.LieSuper.one_mem_of_isCompl`: the unit of a superalgebra is even.
* `Checks.LieSuper.eq_part_iff`: the characterisation of the two parts of `U(g)`.
-/

namespace Checks.LieSuper

open _root_.LieSuper _root_.LieSuper.UniversalEnveloping

/-- The unit of a superalgebra is even: this need not be required. -/
theorem one_mem_of_isCompl {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {P : ZMod 2 → Submodule R A} (hP : IsCompl (P 0) (P 1))
    (hmul : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, x * y ∈ P (i + j)) : (1 : A) ∈ P 0 := by
  obtain ⟨e, he, f, hf, hef⟩ :=
    Submodule.mem_sup.1 (hP.sup_eq_top ▸ Submodule.mem_top (x := (1 : A)))
  -- the odd part of the unit is annihilated by the homogeneous elements
  have key : ∀ x, x * f = x - x * e := fun x =>
    eq_sub_of_add_eq' (by rw [← mul_add, hef, mul_one])
  have h0 : e * f = 0 := Submodule.disjoint_def.1 hP.disjoint _
    (key e ▸ sub_mem he (hmul 0 0 e he e he)) (hmul 0 1 e he f hf)
  have h1 : f * f = 0 := Submodule.disjoint_def.1 hP.disjoint _
    (hmul 1 1 f hf f hf) (key f ▸ sub_mem hf (hmul 1 0 f hf e he))
  have hf0 : f = 0 := by rw [← one_mul f, ← hef, add_mul, h0, h1, add_zero]
  rw [← hef, hf0, add_zero]
  exact he

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L)

/-- **The even and the odd part of `U(g)`** are the only two submodules that make `U(g)` a
superalgebra, that is, of which it is the direct sum and on which the degrees add up in products,
in such a way that the elements of `g` keep their degrees. -/
theorem eq_part_iff (P : ZMod 2 → Submodule R (UniversalEnveloping g)) :
    P = part g ↔ IsCompl (P 0) (P 1) ∧
      (∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, x * y ∈ P (i + j)) ∧
      ∀ i, ∀ x ∈ g.part i, ι g x ∈ P i := by
  have hu : (Set.univ : Set (ZMod 2)) = {0, 1} := (Set.eq_univ_of_forall (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide)).symm
  have hcompl : IsCompl (part g 0) (part g 1) :=
    (DirectSum.isInternal_submodule_iff_isCompl (part g) (by decide) hu).1
      (DirectSum.Decomposition.isInternal (part g))
  constructor
  · rintro rfl
    exact ⟨hcompl, fun i j x hx y hy => SetLike.GradedMul.mul_mem hx hy,
      fun i x hx => ι_mem_part hx⟩
  · rintro ⟨hP, hmul, hι⟩
    have hle : ∀ i, part g i ≤ P i := fun i => Submodule.span_le.2 (by
      rintro _ ⟨l, hl, rfl, rfl⟩
      induction l with
      | nil => simpa using one_mem_of_isCompl hP hmul
      | cons p l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact hmul _ _ _ (hι _ _ (hl p (by simp))) _ (ih fun q hq => hl q (by simp [hq])))
    have h0 : part g 0 = P 0 := eq_of_le_of_inf_le_of_sup_le (z := part g 1) (hle 0)
      (((inf_le_inf_left _ (hle 1)).trans hP.inf_eq_bot.le).trans bot_le)
      (le_top.trans hcompl.sup_eq_top.ge)
    have h1 : part g 1 = P 1 := eq_of_le_of_inf_le_of_sup_le (z := part g 0) (hle 1)
      (((inf_le_inf_left _ (hle 0)).trans hP.symm.inf_eq_bot.le).trans bot_le)
      (le_top.trans hcompl.symm.sup_eq_top.ge)
    funext i
    fin_cases i
    exacts [h0.symm, h1.symm]

end Checks.LieSuper
