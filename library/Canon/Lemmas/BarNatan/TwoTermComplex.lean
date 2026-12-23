/-
Complexes of two equal terms.
-/
import Canon.BarNatan.BoundedAboveOperation

/-!
# Complexes of two equal terms

`BarNatan.twoTerm f` is the cochain complex `A → A` with differential `f`, from degree `-1` to
degree `0`.

## Main results

* `BarNatan.twoTerm_degree`: its summands are in the degrees `-1` and `0`.
* `BarNatan.not_isZero_twoTerm`: both are nonzero when the identity of `A` is not zero.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : C}

/-- The cochain complex `A → A` in the degrees `-1` and `0`, with differential `f`. -/
def twoTerm (f : A ⟶ A) : CochainComplex (Mat_ C) ℤ where
  X p := ⟨PLift (p = -1 ∨ p = 0), fun _ => A⟩
  d p q _ _ := if q = p + 1 then f else 0
  shape p q h := by
    ext x y
    exact if_neg fun e => h e.symm
  d_comp_d' p q r hpq hqr := by
    ext x z
    have hx := x.down
    have hz := z.down
    have h1 : p + 1 = q := hpq
    have h2 : q + 1 = r := hqr
    omega

/-- The summands of a complex of two terms are in the degrees `-1` and `0`. -/
theorem twoTerm_degree (f : A ⟶ A) (x : ComplexSummand (twoTerm f)) :
    (x.1 : ℤ) = -1 ∨ (x.1 : ℤ) = 0 :=
  x.2.down

/-- A summand of a complex of two terms is determined by its degree. -/
theorem twoTerm_ext (f : A ⟶ A) {x y : ComplexSummand (twoTerm f)} (h : (x.1 : ℤ) = y.1) :
    x = y := by
  obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := x
  obtain ⟨⟨q, hq⟩, ⟨v⟩⟩ := y
  obtain rfl : p = q := h
  rfl

/-- Both terms are nonzero when the identity of `A` is not zero. -/
theorem not_isZero_twoTerm (f : A ⟶ A) (hA : 𝟙 A ≠ 0) {p : ℤ} (hp : p = -1 ∨ p = 0) :
    ¬ Limits.IsZero ((twoTerm f).X p) := fun h => hA (by
  have e : (𝟙 ((twoTerm f).X p) : Mat_.Hom _ _) ⟨hp⟩ ⟨hp⟩ = 0 := by
    rw [h.eq_of_src (𝟙 ((twoTerm f).X p)) 0]
    rfl
  exact (Mat_.id_apply_self ((twoTerm f).X p) ⟨hp⟩).symm.trans e)

/-- A complex of two terms is bounded above. -/
theorem boundedAbove_twoTerm (f : A ⟶ A) : boundedAbove (twoTerm f) :=
  ⟨0, fun p hp =>
    haveI : IsEmpty ((twoTerm f).X p).ι := ⟨fun x => by rcases x.down with h | h <;> omega⟩
    ⟨fun _ => ⟨⟨⟨fun i => isEmptyElim i⟩, fun _ => by ext i; exact isEmptyElim i⟩⟩,
      fun _ => ⟨⟨⟨fun _ j => isEmptyElim j⟩, fun _ => by ext _ j; exact isEmptyElim j⟩⟩⟩⟩

end BarNatan
