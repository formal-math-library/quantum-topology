/-
Semisimple abelian categories through internal direct sums of simple subobjects.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Semisimple abelian categories and internal direct sums

Etingof, Gelaki, Nikshych and Ostrik, Definition 1.5.1: an object of an abelian category is simple
when it is not zero and has no subobjects other than zero and itself; it is semisimple when it is a
direct sum of simple objects; the category is semisimple when each of its objects is.  Here the
direct sum is taken inside the object: its summands are subobjects, and the sum of their inclusions
is an isomorphism.

## Main statements

* `Checks.SemisimpleCategory.isSemisimpleObject_iff`
* `Checks.SemisimpleCategory.isSemisimple_iff`
-/

open CategoryTheory Limits TensorCat

universe v u

namespace Checks.SemisimpleCategory

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A simple object of an abelian category is one that is not zero and whose only subobjects are
zero and itself. -/
theorem simple_iff (S : C) : Simple S ↔ ¬ IsZero S ∧ ∀ P : Subobject S, P = ⊥ ∨ P = ⊤ := by
  rw [simple_iff_subobject_isSimpleOrder]
  refine ⟨fun h => ⟨fun hz => ?_, h.eq_bot_or_eq_top⟩, fun ⟨hz, h⟩ => ?_⟩
  · have hbot (R : Subobject S) : R = ⊥ := by
      rw [← Subobject.mk_arrow R, Subobject.mk_eq_bot_iff_zero]
      exact hz.eq_of_tgt _ _
    obtain ⟨P, Q, hPQ⟩ := h.toNontrivial
    exact hPQ ((hbot P).trans (hbot Q).symm)
  · have := Subobject.nontrivial_of_not_isZero hz
    exact ⟨h⟩

/-- An object of an abelian category is semisimple exactly when it is the internal direct sum of
finitely many of its simple subobjects. -/
theorem isSemisimpleObject_iff (X : C) :
    IsSemisimpleObject X ↔ ∃ (n : ℕ) (S : Fin n → Subobject X),
      (∀ i, ¬ IsZero (S i : C) ∧ ∀ P : Subobject (S i : C), P = ⊥ ∨ P = ⊤) ∧
        IsIso (biproduct.desc fun i => (S i).arrow) := by
  constructor
  · rintro ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩
    have hmono (i : Fin n) : Mono (b.ι i ≫ e.inv) := by
      have : IsSplitMono (b.ι i) := ⟨⟨b.π i, bicone_ι_π_self b i⟩⟩
      infer_instance
    refine ⟨n, fun i => Subobject.mk (b.ι i ≫ e.inv), fun i => ?_, ?_⟩
    · exact (simple_iff _).1 (@Simple.of_iso _ _ _ _ _ (hS i) (Subobject.underlyingIso _))
    · have h : biproduct.desc (fun i => (Subobject.mk (b.ι i ≫ e.inv)).arrow) =
          (biproduct.mapIso fun i => Subobject.underlyingIso (b.ι i ≫ e.inv)).hom ≫
            (biproduct.uniqueUpToIso S hb).inv ≫ e.inv := by
        ext i
        simp [biproduct.uniqueUpToIso_inv]
      rw [h]
      infer_instance
  · rintro ⟨n, S, hS, h⟩
    exact ⟨n, fun i => (S i : C), biproduct.bicone _, fun i => (simple_iff _).2 (hS i),
      ⟨biproduct.isBilimit _⟩, ⟨(asIso (biproduct.desc fun i => (S i).arrow)).symm⟩⟩

/-- An abelian category is semisimple exactly when each of its objects is the internal direct sum of
finitely many of its simple subobjects. -/
theorem isSemisimple_iff :
    IsSemisimple C ↔ ∀ X : C, ∃ (n : ℕ) (S : Fin n → Subobject X),
      (∀ i, ¬ IsZero (S i : C) ∧ ∀ P : Subobject (S i : C), P = ⊥ ∨ P = ⊤) ∧
        IsIso (biproduct.desc fun i => (S i).arrow) :=
  ⟨fun h X => (isSemisimpleObject_iff X).1 (h.isSemisimpleObject X),
    fun h => ⟨fun X => (isSemisimpleObject_iff X).2 (h X)⟩⟩

end Checks.SemisimpleCategory
