import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Braid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Braids acting by scalars

Let `X` be an object of a linear braided monoidal category whose braiding with itself is a
scalar multiple `c` of the identity, as it is for an invertible object.  Then every Artin
generator acts on the tensor powers of `X` as `c` times the identity, and the braid of a word
acts as the product of the scalars of its letters, `c` for a generator and `c⁻¹` for the inverse
of a generator.

## Main results

* `BraidRep.gen_hom_of_braiding_eq_smul`: the generators act by the scalar `c`.
* `BraidRep.rep_mk_hom_of_braiding_eq_smul`: the braid of a word acts by the product of the
  scalars of its letters.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If the braiding of `X` with itself is `c` times the identity, the braiding of the first two
factors of `X ⊗ (X ⊗ Y)` is `c` times the identity. -/
theorem braidFirst_hom_of_braiding_eq_smul {X : C} {c : k}
    (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) (Y : C) :
    (braidFirst X Y).hom = c • 𝟙 (X ⊗ (X ⊗ Y)) := by
  rw [braidFirst_hom, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- If the braiding of `X` with itself is `c` times the identity, every generator of the braid
group acts on the tensor powers of `X` as `c` times the identity. -/
theorem gen_hom_of_braiding_eq_smul {X : C} {c : k} (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ) (i : Fin n), (gen X n i).hom = c • 𝟙 (tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [gen_zero]
      exact braidFirst_hom_of_braiding_eq_smul h _
    | succ j =>
      rw [gen_succ]
      change X ◁ (gen X n j).hom = c • 𝟙 (X ⊗ tensorPow X (n + 1))
      rw [gen_hom_of_braiding_eq_smul h n j, MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id]

/-- If the braiding of `X` with itself is `c` times the identity and `c` is not zero, the braid
of a word acts on the tensor power of `X` as the product of the scalars of the letters of the
word: `c` for a generator and `c⁻¹` for the inverse of a generator. -/
theorem rep_mk_hom_of_braiding_eq_smul {X : C} {c : k} (hc : c ≠ 0)
    (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom =
      (w.map fun l => if l.2 then c else c⁻¹).prod • 𝟙 (tensorPow X n) := by
  induction w with
  | nil =>
    have h1 : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := rfl
    rw [h1, map_one, map_one, List.map_nil, List.prod_nil, one_smul]
    rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have h1 : (FreeGroup.mk ((i, b) :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [(i, b)] * FreeGroup.mk w := rfl
    have key : (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk [(i, b)]))).hom =
        (if b then c else c⁻¹) • 𝟙 (tensorPow X n) := by
      cases n with
      | zero => exact i.elim0
      | succ m =>
        have hg := gen_hom_of_braiding_eq_smul h m i
        cases b with
        | true =>
          have h2 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (m + 1 - 1))) = FreeGroup.of i :=
            rfl
          rw [h2, Braid.BraidGroup.mk_of, rep_σ X m i, hg]
          rfl
        | false =>
          have h2 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (m + 1 - 1))) =
              (FreeGroup.of i)⁻¹ := rfl
          rw [h2, map_inv, map_inv, Braid.BraidGroup.mk_of, rep_σ X m i]
          have h3 : (gen X m i).hom ≫ (c⁻¹ • 𝟙 (tensorPow X (m + 1))) =
              𝟙 (tensorPow X (m + 1)) := by
            rw [hg, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
              mul_inv_cancel₀ hc, one_smul]
          calc (gen X m i).inv
              = (gen X m i).inv ≫ (gen X m i).hom ≫ (c⁻¹ • 𝟙 (tensorPow X (m + 1))) := by
                rw [h3, Category.comp_id]
            _ = c⁻¹ • 𝟙 (tensorPow X (m + 1)) := Iso.inv_hom_id_assoc _ _
    rw [h1, map_mul, map_mul]
    change (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom ≫
      (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk [(i, b)]))).hom = _
    rw [ih, key, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, List.map_cons,
      List.prod_cons, mul_comm]

end BraidRep
