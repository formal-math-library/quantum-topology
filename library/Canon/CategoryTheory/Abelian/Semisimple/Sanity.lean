import Canon.CategoryTheory.Abelian.Semisimple
import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.CategoryTheory.Linear.Semisimple.Sanity
import Canon.Lemmas.CategoryTheory.CountableModules
import Canon.Lemmas.CategoryTheory.SemisimpleModuleCat
import Canon.Lemmas.TensorCat.SimpleCofanOfBicone
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for semisimple abelian categories

The first clause, finite direct sums:

* an abelian category each of whose objects is a semisimple object, the apex of a bilimit
  bicone of finitely many simple objects, is semisimple; for a category that is not locally
  presentable this is an equivalence, and semisimplicity is then the same as being a
  semisimple category in the sense of `CategoryTheory.IsSemisimpleCategory`, and the same as
  being semisimple in the sense of `TensorCat.IsSemisimple` with every object of finite length;
* the finite-dimensional vector spaces over a field form a semisimple abelian category, which
  is not locally presentable; an abelian category all of whose objects are zero is semisimple,
  for instance the modules over the zero ring.

The second clause, arbitrary direct sums in a locally presentable category:

* for a locally presentable abelian category semisimplicity agrees with
  `CategoryTheory.IsCoproductSemisimple` and with `TensorCat.IsSemisimple`, which are stated
  with colimit cofans;
* all vector spaces over a field form a semisimple abelian category, by the existence of bases,
  although the space of finitely supported sequences is not a finite direct sum of simple
  vector spaces.

Both clauses:

* a semisimple abelian category is semisimple in the sense of `TensorCat.IsSemisimple`, and
  each of its nonzero objects has a simple direct summand;
* the abelian groups do not form a semisimple abelian category: `ℤ` has no simple direct
  summand;
* the countable vector spaces over the field with two elements do not form a semisimple
  abelian category, although each of them is a direct sum of simple objects: the category is
  not locally presentable, and the direct sums cannot all be finite.
-/

namespace CategoryTheory.AbelianSemisimpleSanity

open Limits

universe v u

attribute [local instance] Abelian.hasFiniteBiproducts

section General

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An abelian category each of whose objects is a semisimple object, the apex of a bilimit
bicone of finitely many simple objects, is semisimple. -/
theorem isSemisimple_of_forall_isSemisimpleObject (h : ∀ X : C, IsSemisimpleObject X) :
    Abelian.IsSemisimple C := by
  refine ⟨fun X => Or.inl ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h X
  exact ⟨n, S, hS, ⟨e.symm ≪≫ biproduct.uniqueUpToIso S hb⟩⟩

/-- An abelian category that is not locally presentable is semisimple exactly when each of its
objects is a semisimple object: only finite direct sums are allowed. -/
theorem isSemisimple_iff_forall_isSemisimpleObject (hC : ¬IsLocallyPresentable.{v} C) :
    Abelian.IsSemisimple C ↔ ∀ X : C, IsSemisimpleObject X := by
  refine ⟨fun h X => ?_, isSemisimple_of_forall_isSemisimpleObject⟩
  rcases h.exists_iso_sum X with ⟨n, S, hS, ⟨e⟩⟩ | ⟨hP, -⟩
  · exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e.symm⟩⟩
  · exact absurd hP hC

/-- An abelian category that is not locally presentable is semisimple exactly when it is a
semisimple category in the sense that asks for additivity, the splitting of idempotents and
nonzero composites of nonzero morphisms between simple objects: in an abelian category these
hold automatically. -/
theorem isSemisimple_iff_isSemisimpleCategory (hC : ¬IsLocallyPresentable.{v} C) :
    Abelian.IsSemisimple C ↔ IsSemisimpleCategory C := by
  constructor
  · intro h
    exact
      { isSemisimpleObject := (isSemisimple_iff_forall_isSemisimpleObject hC).1 h
        comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
          have := isIso_of_hom_simple hf
          exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
        toHasFiniteBiproducts := inferInstance
        toIsIdempotentComplete := inferInstance }
  · intro h
    exact isSemisimple_of_forall_isSemisimpleObject fun X =>
      IsPresemisimple.isSemisimpleObject X

/-- An abelian category all of whose objects are zero is semisimple: each object is the empty
direct sum. -/
theorem isSemisimple_of_forall_isZero (h : ∀ X : C, IsZero X) : Abelian.IsSemisimple C :=
  isSemisimple_of_forall_isSemisimpleObject fun X => isSemisimpleObject_of_isZero (h X)

/-- In a semisimple abelian category every object is the apex of a colimit cofan of simple
objects: a finite direct sum is such an apex. -/
theorem exists_cofan_simple_of_isSemisimple [Abelian.IsSemisimple C] (X : C) :
    ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  rcases Abelian.IsSemisimple.exists_iso_sum X with ⟨n, S, hS, ⟨e⟩⟩ | ⟨-, h⟩
  · exact TensorCat.exists_cofan_simple_of_exists_bicone
      ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e⟩⟩
  · exact h

/-- Link. A locally presentable abelian category is semisimple exactly when each of its objects
is a small coproduct of simple objects, the property `CategoryTheory.IsCoproductSemisimple`:
direct sums over arbitrary index sets are allowed. -/
theorem isSemisimple_iff_isCoproductSemisimple (hC : IsLocallyPresentable.{v} C) :
    Abelian.IsSemisimple C ↔ CategoryTheory.IsCoproductSemisimple C := by
  constructor
  · intro h X
    obtain ⟨ι, S, c, hS, hc, ⟨e⟩⟩ := exists_cofan_simple_of_isSemisimple X
    exact ⟨ι, S, hS, c, hc, ⟨e.symm⟩⟩
  · intro h
    refine ⟨fun X => Or.inr ⟨hC, ?_⟩⟩
    obtain ⟨ι, S, hS, c, hc, ⟨e⟩⟩ := h X
    exact ⟨ι, S, c, hS, hc, ⟨e.symm⟩⟩

/-- Link. An abelian category that is not locally presentable is semisimple exactly when it is
semisimple in the sense of `TensorCat.IsSemisimple`, where the direct sums are finite. -/
theorem isSemisimple_iff_tensorCat_isSemisimple (hC : ¬IsLocallyPresentable.{v} C) :
    Abelian.IsSemisimple C ↔ TensorCat.IsSemisimple C := by
  rw [isSemisimple_iff_forall_isSemisimpleObject hC]
  exact ⟨fun h => ⟨fun X => (isSemisimpleObject_iff_tensorCat_isSemisimpleObject X).1 (h X)⟩,
    fun h X => (isSemisimpleObject_iff_tensorCat_isSemisimpleObject X).2 (h.isSemisimpleObject X)⟩

/-- In a semisimple abelian category every nonzero object has a simple direct summand: the
direct sum is not empty, and each summand of a direct sum splits off. -/
theorem exists_simple_retract_of_isSemisimple [Abelian.IsSemisimple C] (X : C)
    (hX : ¬IsZero X) : ∃ (S : C) (_ : Simple S) (ι : S ⟶ X) (π : X ⟶ S), ι ≫ π = 𝟙 S := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := exists_cofan_simple_of_isSemisimple X
  have : HasCoproduct S := ⟨⟨⟨c, hc⟩⟩⟩
  let e' : X ≅ ∐ S := e ≪≫ hc.coconePointUniqueUpToIso (colimit.isColimit _)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hX
    have h0 : 𝟙 (∐ S) = 0 := Sigma.hom_ext _ _ fun i => isEmptyElim i
    rw [← cancel_mono e'.hom, Category.id_comp, zero_comp, ← Category.comp_id e'.hom, h0,
      comp_zero]
  · exact ⟨S i, hS i, Sigma.ι S i ≫ e'.inv, e'.hom ≫ retraction (Sigma.ι S i), by simp⟩

end General

/-- The finite-dimensional vector spaces over a field form a semisimple abelian category. -/
theorem isSemisimple_fgModuleCat (k : Type) [Field k] :
    Abelian.IsSemisimple (FGModuleCat.{0} k) :=
  isSemisimple_of_forall_isSemisimpleObject (FGModuleCat.isSemisimpleObject k)

/-- The finite-dimensional vector spaces over a field are semisimple by the first clause alone:
their category is not locally presentable, and each of them, a finite direct sum of simple
objects, has finite length. -/
theorem not_isLocallyPresentable_fgModuleCat (k : Type) [Field k] :
    Abelian.IsSemisimple (FGModuleCat.{0} k) ∧ ¬IsLocallyPresentable.{0} (FGModuleCat.{0} k) ∧
      ∀ X : FGModuleCat.{0} k, TensorCat.HasFiniteLength X :=
  ⟨isSemisimple_fgModuleCat k, FGModuleCat.not_isLocallyPresentable k, fun X =>
    TensorCat.induction_simple_extension_of_exists_bicone TensorCat.HasFiniteLength.zero
      TensorCat.HasFiniteLength.step
      (((isSemisimple_iff_tensorCat_isSemisimple (FGModuleCat.not_isLocallyPresentable k)).1
        (isSemisimple_fgModuleCat k)).isSemisimpleObject X)⟩

/-- The modules over the zero ring form a semisimple abelian category with no simple objects:
each of them is the empty direct sum. -/
theorem isSemisimple_moduleCat_punit : Abelian.IsSemisimple (ModuleCat.{0} PUnit.{1}) :=
  isSemisimple_of_forall_isZero fun X =>
    haveI := Module.subsingleton PUnit.{1} X
    ModuleCat.isZero_of_subsingleton X

/-- All vector spaces over a field form a semisimple abelian category, by the second clause:
the category is locally presentable, and a basis makes a vector space a direct sum of copies
of the line. -/
theorem isSemisimple_moduleCat (k : Type) [Field k] : Abelian.IsSemisimple (ModuleCat.{0} k) :=
  ⟨fun X => Or.inr ⟨PrTensor.isLocallyPresentable_moduleCat k,
    ModuleCat.exists_cofan_simple_of_field k X⟩⟩

/-- In the semisimple abelian category of all vector spaces over a field the direct sums of the
second clause cannot be replaced by finite ones: the space of finitely supported sequences has
infinite length. -/
theorem not_hasFiniteLength_moduleCat (k : Type) [Field k] :
    Abelian.IsSemisimple (ModuleCat.{0} k) ∧
      ¬TensorCat.HasFiniteLength (ModuleCat.of k (ℕ →₀ k)) := by
  refine ⟨isSemisimple_moduleCat k, fun hfl =>
    ModuleCat.not_exists_iso_biproduct_simple_finsupp k ?_⟩
  have := isSemisimple_moduleCat k
  have : IsNoetherianObject (ModuleCat.of k (ℕ →₀ k)) :=
    ((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject _).1 hfl).2
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_simple_of_cofan_of_isNoetherianObject
    (exists_cofan_simple_of_isSemisimple (ModuleCat.of k (ℕ →₀ k)))
  exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩

/-- The abelian groups do not form a semisimple abelian category: `ℤ` is not a direct sum of
simple groups, finite or infinite. -/
theorem not_isSemisimple_moduleCat_int : ¬Abelian.IsSemisimple (ModuleCat.{0} ℤ) := fun h =>
  haveI := h
  ModuleCat.not_exists_simple_retract_int
    (exists_simple_retract_of_isSemisimple (ModuleCat.of ℤ ℤ) ModuleCat.not_isZero_int)

/-- Arbitrary direct sums count only in a locally presentable category.  The countable vector
spaces over the field with two elements form an abelian category that is not locally
presentable: it has no uncountable direct sums.  Each of its objects is the direct sum of a
family of simple objects, but the family cannot always be finite, so the category is not
semisimple. -/
theorem not_isSemisimple_countableModules :
    ¬Abelian.IsSemisimple (ModuleCat.countableModules (ZMod 2)).FullSubcategory ∧
      ∀ X : (ModuleCat.countableModules (ZMod 2)).FullSubcategory,
        ∃ (ι : Type) (S : ι → (ModuleCat.countableModules (ZMod 2)).FullSubcategory)
          (c : Cofan S), (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  refine ⟨fun h => ?_, ModuleCat.countableModules.exists_cofan_simple (ZMod 2)⟩
  obtain ⟨X, hX⟩ := ModuleCat.countableModules.not_exists_iso_biproduct_simple (ZMod 2)
  rcases h.exists_iso_sum X with h1 | ⟨hP, -⟩
  · exact hX h1
  · exact ModuleCat.countableModules.not_isLocallyPresentable (ZMod 2) hP

end CategoryTheory.AbelianSemisimpleSanity
