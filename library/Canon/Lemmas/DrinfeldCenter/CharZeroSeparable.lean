/-
Multifusion categories over a field of characteristic zero are separable.
-/
import Canon.Lemmas.DrinfeldCenter.KaroubiRegular
import Canon.Lemmas.DrinfeldCenter.MultifusionRegular
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.TensorCat.ScalarExt.Center
import Canon.Lemmas.TensorCat.ScalarExt.Multifusion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The Drinfeld centre of a multifusion category in characteristic zero

Let `C` be a multifusion category over a field `k` of characteristic zero. The field need not
be algebraically closed, the endomorphisms of the simple objects need not be the scalars, and
the unit object need not be simple.

* `TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_charZero`: every morphism `φ` of the
  Drinfeld centre of `C` is von Neumann regular in the centre, `φ ≫ ψ ≫ φ = φ` for some `ψ`.
* `TensorCat.IsMultifusion.isSeparable_of_charZero`: `C` is a separable tensor category, that
  is, its Drinfeld centre is semisimple (Douglas, Schommer-Pries and Snyder, *Dualizable
  tensor categories*, Corollary 2.6.8).

Let `K` be an algebraic closure of `k`. The extension of scalars `TensorCat.ScalarExt k K C`
has the objects of `C` and the morphism spaces `K ⊗[k] (X ⟶ Y)`; its Karoubi envelope is a
multifusion category over `K` (`TensorCat.ScalarExt.isMultifusion_karoubi`), so the morphisms
of the Drinfeld centre of the envelope are regular, by averaging over the simple objects with
the weights of `TensorCat.Ocneanu.exists_averagingData`
(`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_isMultifusion`). The centre of the extension
of scalars is a full subcategory of the centre of the envelope
(`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_karoubi`), and a regular inverse in the
centre of the extension of scalars is brought back to the centre of `C` by a `k`-linear
retraction of `K` onto `k` (`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_scalarExt`).
-/

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [CharZero k]

/-- **Regularity of the Drinfeld centre in characteristic zero.** Every morphism `φ` of the
Drinfeld centre of a multifusion category over a field of characteristic zero is von Neumann
regular in the centre: `φ ≫ ψ ≫ φ = φ` for some morphism `ψ` of the centre. The field need not
be algebraically closed and the unit object need not be simple. -/
theorem DrinfeldCenter.exists_comp_comp_eq_of_charZero {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsMultifusion k C] {A B : DrinfeldCenter C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨ρ, hρ⟩ := ScalarExt.exists_linearMap_one_eq_one k (AlgebraicClosure k)
  refine exists_comp_comp_eq_of_scalarExt (L := AlgebraicClosure k) (C := C) ρ hρ
    (fun φ' => ?_) φ
  refine exists_comp_comp_eq_of_karoubi
    (D := ScalarExt k (AlgebraicClosure k) C) (fun {A' B'} φ'' => ?_) φ'
  let _ := Karoubi.monoidalCategory (C := ScalarExt k (AlgebraicClosure k) C)
  let _ : Linear (AlgebraicClosure k) (Karoubi (ScalarExt k (AlgebraicClosure k) C)) :=
    Karoubi.linear (AlgebraicClosure k)
  have := Karoubi.monoidalLinear (k := AlgebraicClosure k)
    (C := ScalarExt k (AlgebraicClosure k) C)
  have := ScalarExt.isMultifusion_karoubi k (AlgebraicClosure k) C
  exact exists_comp_comp_eq_of_isMultifusion (AlgebraicClosure k) φ''

/-- **Multifusion categories in characteristic zero are separable.** A multifusion category
over a field of characteristic zero is a separable tensor category: its Drinfeld centre, with
the additive and linear structure inherited from the category, is semisimple. The field need
not be algebraically closed and the unit object need not be simple. -/
theorem IsMultifusion.isSeparable_of_charZero (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [h : IsMultifusion k C] : IsSeparable k C := by
  have hadd : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hlin : MonoidalLinear k C := IsMultitensor.monoidalLinear
  exact h.isSeparable_of_regular_center
    (fun φ => DrinfeldCenter.exists_comp_comp_eq_of_charZero k φ)

end TensorCat
