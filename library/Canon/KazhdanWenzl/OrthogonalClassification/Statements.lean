/-
The classification of braided categories with the fusion rules of an orthogonal group.
-/
import Canon.KazhdanWenzl.KauffmanQuotient
import Canon.KazhdanWenzl.ParityTwist
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Canon.TensorCat.Basic
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.BraidingEigenvalues
import Canon.TensorCat.Grothendieck
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Braided categories with the fusion rules of an orthogonal group

Tuba and Wenzl: such a category, or its twist along the parity, is a quotient of the Kauffman
skein category or of the Brauer category by negligible morphisms.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace TubaWenzl

/-- **Classification of braided categories with the fusion rules of `O(N)`, `3 ≤ N`** (Tuba and
Wenzl).  Let a semisimple rigid braided `ℂ`-category with simple unit have the Grothendieck
semiring of `O(N)`, simple classes matching irreducible ones, and let the simple object `X`
match the vector representation.  Every simple object is a summand of a tensor power of `X`, and
there is a parity under which a simple summand of the `n`th power has degree `n mod 2`.  For it,
either

* `q` is not a root of unity, `r` is one of `q ^ (N - 1)`, `-q ^ (1 - N)` for even `N`, one of
  `± q ^ (N - 1)`, `± q ^ (1 - N)` for odd `N`, and the loop value is
  `d = 1 + (r - r⁻¹) / (q - q⁻¹)`, or
* `q = r = ±1` and `d = N`, or `N` is odd and `d = 2 - N`,

and the category itself or its twist by a square root `ξ` of `-1` is braided equivalent, by an
equivalence taking `X` to the generator, to the quotient of the completed skein category with
these parameters by negligible morphisms.  The eigenvalues of the braiding of `X` with itself in
whichever of the two is so equivalent are `q`, `-q⁻¹`, `r⁻¹`; for the twist, those in the
category itself are these multiplied by `ξ⁻¹`.

Convention: semisimple categories are abelian; representations of O(N) are polynomial ones; a semiring isomorphism of simples is a ring isomorphism of Grothendieck rings matching simple classes.

First proved or stated (we believe): Tuba, Wenzl (2003), On braided tensor categories of type BCD.
See more: tuba-wenzl-braided p.29

Catalogue: qt-thm-w-tubawenzl-classification-of-braided-categories-w -/
theorem orthogonal_classification (N : ℕ) (hN : 3 ≤ N)
    (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
    [IsTensor ℂ C]
    (i : GrothendieckRing (FDRep.IsPolynomial
        (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses (FDRep.IsPolynomial
        (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory =
      GrothendieckRing.simpleClasses C)
    (X : C) [Simple X]
    (hX : i (GrothendieckRing.mk
        (⟨FDRep.vector (Matrix.orthogonalGroup (Fin N) ℂ).subtype,
          FDRep.isPolynomial_vector _⟩ : (FDRep.IsPolynomial
            (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory)) =
      GrothendieckRing.mk X) :
    let fits : ∀ {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
        [BraidedCategory A], A → ℂ → ℂ → ℂ → Prop :=
      fun {A} _ _ _ _ _ Y q r d =>
        ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear ℂ D)
          (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
          (_ : BraidedCategory D) (V : D),
          IsKauffmanQuotient ℂ V (q - q⁻¹) r d ∧
            ∃ (F : A ⥤ D) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj Y ≅ V)
    let allowed : ℂ → ℂ → ℂ → Prop := fun q r d =>
      (q ≠ 0 ∧ ¬ IsOfFinOrder q ∧
        (Even N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ (1 - (N : ℤ))) ∨
          Odd N ∧ (r = q ^ ((N : ℤ) - 1) ∨ r = -q ^ ((N : ℤ) - 1) ∨
            r = q ^ (1 - (N : ℤ)) ∨ r = -q ^ (1 - (N : ℤ)))) ∧
        d = 1 + (r - r⁻¹) / (q - q⁻¹)) ∨
      ((q = 1 ∨ q = -1) ∧ r = q ∧ (d = (N : ℂ) ∨ Odd N ∧ d = 2 - (N : ℂ)))
    (∀ A : C, Simple A → ∃ n, Nontrivial (A ⟶ BraidRep.tensorPow X n)) ∧
    ∃ γ : Grading (Multiplicative (ZMod 2)) C,
      (∀ (A : C) (n : ℕ), Simple A → Nontrivial (A ⟶ BraidRep.tensorPow X n) →
        γ.component (Multiplicative.ofAdd (n : ZMod 2)) A) ∧
      (∃ q r d : ℂ, allowed q r d ∧
        (fits X q r d ∨ ∃ (ξ : ℂˣ) (hξ : ξ ^ 4 = 1), (ξ : ℂ) ^ 2 = -1 ∧
          fits (A := (ParityTwist γ ξ hξ).1) X q r d)) ∧
      ∀ q r d : ℂ, allowed q r d →
        (fits X q r d → braidingEigenvalues ℂ X = {q, -q⁻¹, r⁻¹}) ∧
        ∀ (ξ : ℂˣ) (hξ : ξ ^ 4 = 1), (ξ : ℂ) ^ 2 = -1 →
          fits (A := (ParityTwist γ ξ hξ).1) X q r d →
            braidingEigenvalues ℂ (C := (ParityTwist γ ξ hξ).1) X = {q, -q⁻¹, r⁻¹} ∧
              braidingEigenvalues ℂ X = {(ξ : ℂ)⁻¹ * q, -((ξ : ℂ)⁻¹ * q⁻¹), (ξ : ℂ)⁻¹ * r⁻¹} := by
  sorry

end TubaWenzl
