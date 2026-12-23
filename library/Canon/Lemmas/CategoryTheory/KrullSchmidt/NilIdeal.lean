/-
Krull–Schmidt decompositions in linear categories whose endomorphism rings are
finite-dimensional modulo a nil ideal.
-/
import Canon.Lemmas.RingTheory.NilIdealIdempotents
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Existence of Krull–Schmidt decompositions modulo nil ideals

Let `C` be an additive category, linear over a field `k`, in which idempotents split.  Suppose
that the endomorphism ring of every object `X` has a two-sided ideal of nilpotent elements,
given as a `k`-subspace `J` of `X ⟶ X` stable under composition on both sides, such that the
quotient `(X ⟶ X) ⧸ J` is finite-dimensional.  Then every object of `C` is a finite direct sum
of objects with local endomorphism rings.  This is the existence half of the Krull–Schmidt
theorem for such categories; the categories of finitely generated graded projective modules
over graded algebras that are finite-dimensional in each degree modulo their elements of
positive degree are of this kind.

## Main results

* `CategoryTheory.nonempty_iso_biproduct_of_completeOrthogonalIdempotents`: an object is the
  direct sum of the images of a complete family of orthogonal idempotents.
* `CategoryTheory.exists_iso_biproduct_isLocalRing_end_of_nil`: the existence of the
  decompositions.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object is the direct sum of the images of a complete family of orthogonal idempotent
endomorphisms. -/
theorem nonempty_iso_biproduct_of_completeOrthogonalIdempotents [HasFiniteBiproducts C] {X : C}
    {n : ℕ} {e : Fin n → End X} (he : CompleteOrthogonalIdempotents e) (Y : Fin n → C)
    (i : ∀ j, Y j ⟶ X) (p : ∀ j, X ⟶ Y j) (hip : ∀ j, i j ≫ p j = 𝟙 (Y j))
    (hpi : ∀ j, p j ≫ i j = e j) : Nonempty (X ≅ ⨁ Y) := by
  have hortho : ∀ a b, a ≠ b → (e a : X ⟶ X) ≫ e b = 0 := fun a b hab => he.ortho (Ne.symm hab)
  have hne : ∀ a b, a ≠ b → i a ≫ p b = 0 := by
    intro a b hab
    have h : i a ≫ p b = i a ≫ (p a ≫ i a) ≫ (p b ≫ i b) ≫ p b := by
      rw [Category.assoc, Category.assoc, hip b, Category.comp_id, ← Category.assoc, hip a,
        Category.id_comp]
    rw [h, hpi a, hpi b, ← Category.assoc (e a : X ⟶ X), hortho a b hab, zero_comp, comp_zero]
  exact
    ⟨{ hom := biproduct.lift p
       inv := biproduct.desc i
       hom_inv_id := by
         rw [biproduct.lift_desc]
         simp only [hpi]
         exact he.complete
       inv_hom_id := by
         refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
         simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
         by_cases hab : a = b
         · subst hab
           rw [hip a, biproduct.ι_π_self]
         · rw [hne a b hab, biproduct.ι_π_ne _ hab] }⟩

/-- The image of a primitive idempotent endomorphism has no idempotent endomorphisms but `0`
and the identity. -/
theorem eq_zero_or_eq_id_of_primitive {X Y : C} {e : End X} (i : Y ⟶ X) (p : X ⟶ Y)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e)
    (hprim : ∀ g : End X, IsIdempotentElem g → e * g = g → g * e = g → g = 0 ∨ g = e)
    (g : Y ⟶ Y) (hg : g ≫ g = g) : g = 0 ∨ g = 𝟙 Y := by
  let g' : End X := p ≫ g ≫ i
  have hg' : IsIdempotentElem g' := by
    change (p ≫ g ≫ i) ≫ (p ≫ g ≫ i) = p ≫ g ≫ i
    simp only [Category.assoc]
    rw [← Category.assoc i p, hip, Category.id_comp, ← Category.assoc g g, hg]
  have hl : e * g' = g' := by
    change (p ≫ g ≫ i) ≫ e = p ≫ g ≫ i
    rw [← hpi]
    simp only [Category.assoc]
    rw [← Category.assoc i p, hip, Category.id_comp]
  have hr : g' * e = g' := by
    change e ≫ (p ≫ g ≫ i) = p ≫ g ≫ i
    rw [← hpi]
    simp only [Category.assoc]
    rw [← Category.assoc i p, hip, Category.id_comp]
  have hback : g = i ≫ (p ≫ g ≫ i) ≫ p := by
    simp only [Category.assoc]
    rw [hip, Category.comp_id, ← Category.assoc i p, hip, Category.id_comp]
  rcases hprim g' hg' hl hr with h0 | h1
  · left
    have h0' : p ≫ g ≫ i = 0 := h0
    rw [hback, h0', zero_comp, comp_zero]
  · right
    have h1' : p ≫ g ≫ i = e := h1
    rw [hback, h1', ← hpi]
    simp only [Category.assoc]
    rw [hip, Category.comp_id, hip]

variable (k : Type*) [Field k] [Linear k C]

/-- **Existence of Krull–Schmidt decompositions.**  In an additive category, linear over a
field, in which idempotents split and every endomorphism ring is finite-dimensional modulo a
two-sided ideal of nilpotent elements, every object is a finite direct sum of objects with
local endomorphism rings. -/
theorem exists_iso_biproduct_isLocalRing_end_of_nil [HasFiniteBiproducts C]
    [IsIdempotentComplete C]
    (hJ : ∀ X : C, ∃ J : Submodule k (X ⟶ X),
      (∀ f ∈ J, ∀ g : X ⟶ X, g ≫ f ∈ J ∧ f ≫ g ∈ J) ∧
        (∀ f ∈ J, IsNilpotent (show End X from f)) ∧ FiniteDimensional k ((X ⟶ X) ⧸ J))
    (X : C) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨J, hJc, hJn, hJf⟩ := hJ X
  obtain ⟨n, e, he, hprim⟩ :=
    @FiniteDimensional.exists_completeOrthogonalIdempotents_primitive_of_nil k _ (End X) _ _ J hJf
      (fun a x hx => (hJc x hx a).2) (fun a x hx => (hJc x hx a).1) hJn
  choose Y i p hip hpi using fun j =>
    IsIdempotentComplete.idempotents_split X (e j) (he.idem j)
  refine ⟨n, Y, fun j => ?_, nonempty_iso_biproduct_of_completeOrthogonalIdempotents he Y i p
    hip hpi⟩
  obtain ⟨J', hJc', hJn', hJf'⟩ := hJ (Y j)
  have hnt : Nontrivial (End (Y j)) := by
    refine ⟨⟨1, 0, fun h10 => (hprim j).1 ?_⟩⟩
    have h1 : 𝟙 (Y j) = 0 := h10
    have h2 : p j ≫ 𝟙 (Y j) ≫ i j = e j := by rw [Category.id_comp, hpi]
    rw [← h2, h1, zero_comp, comp_zero]
  exact @FiniteDimensional.isLocalRing_of_forall_idempotent_of_nil k _ (End (Y j)) _ _ J' hJf' hnt
    (fun a x hx => (hJc' x hx a).2) (fun a x hx => (hJc' x hx a).1) hJn'
    fun g hg => eq_zero_or_eq_id_of_primitive (i j) (p j) (hip j) (hpi j) (hprim j).2 g hg

end CategoryTheory
