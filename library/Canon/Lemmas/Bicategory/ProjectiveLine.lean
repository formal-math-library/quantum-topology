/-
The cohomology ring of the projective line as a graded ring and its one-object bicategory.
-/
import Canon.Lemmas.Bicategory.Graded
import Mathlib.Algebra.DualNumber

/-!
# The graded ring `ℤ[ε] / (ε²)` with `ε` in degree `2`

The cohomology ring of the projective line is `ℤ[x₁, x₂] / (x₁ + x₂, x₁ x₂) = ℤ[ε] / (ε²)`, with
`ε` in degree `2`. It is the graded ring of the middle object of the flag 2-category of two
steps, whose 1-morphisms from this object to itself are the shifts of the ring as a bimodule
over itself and whose 2-morphisms are the bimodule maps of degree zero.

* `CategoryTheory.Bicategory.dualNumberGrade`: the pieces of the grading of the dual numbers
  `ℤ[ε]`, the integers in degree `0` and the multiples of `ε` in degree `2`.
* `CategoryTheory.Bicategory.dualNumberGrading`: the grading of the one-object bicategory of
  `ℤ[ε]` that it gives.
* `CategoryTheory.Bicategory.RingBicat.eq_zero_of_mem_dualNumberGrading_deg`: there is nothing
  in the degrees other than `0` and `2`.
-/

namespace CategoryTheory.Bicategory

open TrivSqZeroExt

/-- The pieces of the grading of the dual numbers `ℤ[ε]` with `ε` in degree `2`: the integers
in degree `0`, the multiples of `ε` in degree `2`, and zero in the other degrees. -/
def dualNumberGrade (n : ℤ) : AddSubgroup (DualNumber ℤ) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ (n ≠ 2 → x.snd = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  add_mem' := fun hx hy =>
    ⟨fun h => by rw [fst_add, hx.1 h, hy.1 h, add_zero],
      fun h => by rw [snd_add, hx.2 h, hy.2 h, add_zero]⟩
  neg_mem' := fun hx =>
    ⟨fun h => by rw [fst_neg, hx.1 h, neg_zero], fun h => by rw [snd_neg, hx.2 h, neg_zero]⟩

/-- Membership in a piece of the grading of the dual numbers. -/
theorem mem_dualNumberGrade_iff {n : ℤ} {x : DualNumber ℤ} :
    x ∈ dualNumberGrade n ↔ (n ≠ 0 → x.fst = 0) ∧ (n ≠ 2 → x.snd = 0) :=
  Iff.rfl

/-- The element `ε` of the dual numbers has degree `2`. -/
theorem eps_mem_dualNumberGrade : (DualNumber.eps : DualNumber ℤ) ∈ dualNumberGrade 2 :=
  ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- The pieces of the grading of the dual numbers are multiplicative. -/
instance dualNumberGrade_gradedMonoid : SetLike.GradedMonoid dualNumberGrade where
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
  mul_mem := by
    intro i j x y hx hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [fst_mul]
      by_cases hi : i = 0
      · rw [hy.1 (fun hj => h (by rw [hi, hj, add_zero])), mul_zero]
      · rw [hx.1 hi, zero_mul]
    · rw [snd_mul]
      have h1 : x.fst • y.snd = 0 := by
        by_cases hi : i = 0
        · rw [hy.2 (fun hj => h (by rw [hi, hj, zero_add])), smul_zero]
        · rw [hx.1 hi, zero_smul]
      have h2 : MulOpposite.op y.fst • x.snd = 0 := by
        by_cases hj : j = 0
        · rw [hx.2 (fun hi => h (by rw [hi, hj, add_zero])), smul_zero]
        · rw [hy.1 hj, MulOpposite.op_zero, zero_smul]
      rw [h1, h2, add_zero]

/-- The integer part of a dual number, as an element of the piece of degree `0`. -/
def dualNumberFst : DualNumber ℤ →+ dualNumberGrade 0 where
  toFun x := ⟨inl x.fst, fun h => absurd rfl h, fun _ => snd_inl _ _⟩
  map_zero' := Subtype.ext (by
    show inl (0 : DualNumber ℤ).fst = 0
    rw [fst_zero, inl_zero])
  map_add' x y := Subtype.ext (by
    show inl (x + y).fst = inl x.fst + inl y.fst
    rw [fst_add, inl_add])

/-- The multiple of `ε` in a dual number, as an element of the piece of degree `2`. -/
def dualNumberSnd : DualNumber ℤ →+ dualNumberGrade 2 where
  toFun x := ⟨inr x.snd, fun _ => fst_inr _ _, fun h => absurd rfl h⟩
  map_zero' := Subtype.ext (by
    show inr (0 : DualNumber ℤ).snd = 0
    rw [snd_zero, inr_zero])
  map_add' x y := Subtype.ext (by
    show inr (x + y).snd = inr x.snd + inr y.snd
    rw [snd_add, inr_add])

/-- The dual numbers are the direct sum of the pieces of their grading. -/
instance dualNumberGrade_decomposition : DirectSum.Decomposition dualNumberGrade :=
  DirectSum.Decomposition.ofAddHom (ℳ := dualNumberGrade)
    ((DirectSum.of (fun n : ℤ => dualNumberGrade n) 0).comp dualNumberFst +
      (DirectSum.of (fun n : ℤ => dualNumberGrade n) 2).comp dualNumberSnd :
        DualNumber ℤ →+ DirectSum ℤ fun n => dualNumberGrade n)
    (by
      ext x : 1
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add,
        DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      exact inl_fst_add_inr_snd_eq x)
    (by
      refine DirectSum.addHom_ext fun i y => ?_
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply]
      by_cases hi : i = 0
      · subst hi
        have h1 : dualNumberSnd (y : DualNumber ℤ) = 0 :=
          Subtype.ext (by
            show inr (y : DualNumber ℤ).snd = 0
            rw [y.2.2 (by decide), inr_zero])
        have h2 : dualNumberFst (y : DualNumber ℤ) = y :=
          Subtype.ext (by
            show inl (y : DualNumber ℤ).fst = (y : DualNumber ℤ)
            ext
            · simp
            · simp [y.2.2 (by decide)])
        rw [h1, h2, map_zero, add_zero]
      · by_cases hi2 : i = 2
        · subst hi2
          have h1 : dualNumberFst (y : DualNumber ℤ) = 0 :=
            Subtype.ext (by
              show inl (y : DualNumber ℤ).fst = 0
              rw [y.2.1 (by decide), inl_zero])
          have h2 : dualNumberSnd (y : DualNumber ℤ) = y :=
            Subtype.ext (by
              show inr (y : DualNumber ℤ).snd = (y : DualNumber ℤ)
              ext
              · simp [y.2.1 (by decide)]
              · simp)
          rw [h1, h2, map_zero, zero_add]
        · have h0 : y = 0 := Subtype.ext (by
            show (y : DualNumber ℤ) = 0
            ext
            · simpa using y.2.1 hi
            · simpa using y.2.2 hi2)
          rw [h0]
          simp)

/-- The dual numbers `ℤ[ε]` are a graded ring, with `ε` in degree `2`: the cohomology ring of
the projective line. -/
instance dualNumberGrade_gradedRing : GradedRing dualNumberGrade where

/-- The one-object bicategory of the dual numbers `ℤ[ε]`, graded with `ε` in degree `2`. -/
@[instance_reducible]
def dualNumberGrading : Grading (RingBicat (DualNumber ℤ)) :=
  gradingOfGradedRing dualNumberGrade

/-- In the one-object bicategory of the dual numbers, graded with `ε` in degree `2`, a
2-morphism of a degree other than `0` and `2` is zero. -/
theorem RingBicat.eq_zero_of_mem_dualNumberGrading_deg {n : ℤ} (h0 : n ≠ 0) (h2 : n ≠ 2)
    (η : DualNumber ℤ)
    (hη : RingBicat.cell η ∈ dualNumberGrading.deg (RingBicat.one _) (RingBicat.one _) n) :
    η = 0 := by
  have h : η ∈ dualNumberGrade n := hη
  ext
  · simpa using h.1 h0
  · simpa using h.2 h2

end CategoryTheory.Bicategory
