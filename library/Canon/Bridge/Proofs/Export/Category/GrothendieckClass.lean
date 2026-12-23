import Canon.CategoryTheory.Abelian.CompositionMultiplicity
import Canon.CategoryTheory.Abelian.GrothendieckClass
import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Canon.Lemmas.TensorCat.CompositionMultiplicityFamily
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Multiplicity
import Canon.TensorCat.Basic

/-!
# Grothendieck classes and multiplicities of semisimple categories

A category that is semisimple in the sense of `TensorCat.IsSemisimple` is semisimple in the sense
of `Canon.IsSemisimpleCategory`. In it the composition multiplicities of
`CategoryTheory.Abelian.compositionMultiplicity` are those of `Canon.multiplicity`, and two
objects have equal classes in the Grothendieck group if and only if they have the same
multiplicity at every simple object.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace Export

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A semisimple abelian category is semisimple in the sense of the older part of the library. -/
theorem isSemisimpleCategory_of_isSemisimple [TensorCat.IsSemisimple C] :
    Canon.IsSemisimpleCategory C where
  isSemisimpleObject X := by
    obtain ⟨n, S, b, hS, hb, e⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
    exact ⟨n, S, hS, b, hb, e⟩

/-- Every object of a semisimple abelian category has a Jordan–Hölder series. -/
theorem exists_isJordanHolderSeries_of_isSemisimple [TensorCat.IsSemisimple C] (X : C) :
    ∃ s : RelSeries (Abelian.simpleQuotient X), Abelian.IsJordanHolderSeries s :=
  Abelian.exists_isJordanHolderSeries_iff.2
    ((TensorCat.hasFiniteLength_iff_exists_compositionValue (fun _ => (1 : ℕ)) X).1
      (TensorCat.IsSemisimple.isSemisimpleObject X).hasFiniteLength)

/-- The composition multiplicity at a simple object is the multiplicity of its class, as the older
part of the library counts it. -/
theorem compositionMultiplicity_eq_multiplicity [TensorCat.IsSemisimple C]
    [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X] (X S : C) [Simple S] :
    Abelian.compositionMultiplicity X S = Canon.multiplicity Unit X (Canon.SimpleClass.mk S) := by
  classical
  refine (Abelian.eq_of_additive_of_compositionValue S
    (fun X => Canon.multiplicity Unit X (Canon.SimpleClass.mk S))
    (fun X hX => Canon.multiplicity_of_isZero _ hX _)
    (fun T hT => Canon.multiplicity_shortExact _ hT _) (fun T hT => ?_)
    (Abelian.compositionValue_compositionMultiplicity
      (exists_isJordanHolderSeries_of_isSemisimple X) S)).symm
  simp only [Canon.multiplicity_simple, Abelian.isoIndicator, Canon.SimpleClass.mk_eq_mk_iff]

/-- Objects with equal Grothendieck classes have equal older classes. -/
theorem classOf_eq_of_grothendieckClass_eq [∀ X : C, IsArtinianObject X]
    [∀ X : C, IsNoetherianObject X] {X Y : C}
    (h : Abelian.grothendieckClass X = Abelian.grothendieckClass Y) :
    Canon.GrothendieckRing.classOf Unit X = Canon.GrothendieckRing.classOf Unit Y := by
  have hle : Abelian.grothendieckClassRelations C ≤
      (FreeAbelianGroup.lift (Canon.GrothendieckRing.classOf (C := C) Unit)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨S, hS, rfl⟩
    simp [Canon.GrothendieckRing.classOf_shortExact _ hS]
  have := hle (QuotientAddGroup.eq.1 h)
  simpa [neg_add_eq_zero] using this

/-- Isomorphic objects have the same Grothendieck class. -/
theorem grothendieckClass_eq_of_iso {X Y : C} (e : X ≅ Y) :
    Abelian.grothendieckClass X = Abelian.grothendieckClass Y := by
  have key : ∀ S : ShortComplex C, S.ShortExact →
      Abelian.grothendieckClass S.X₂ =
        Abelian.grothendieckClass S.X₁ + Abelian.grothendieckClass S.X₃ := fun S hS => by
    have h : -FreeAbelianGroup.of S.X₂ + (FreeAbelianGroup.of S.X₁ + FreeAbelianGroup.of S.X₃) ∈
        Abelian.grothendieckClassRelations C := by
      rw [show -FreeAbelianGroup.of S.X₂ + (FreeAbelianGroup.of S.X₁ + FreeAbelianGroup.of S.X₃) =
        -(FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃) by abel]
      exact neg_mem (AddSubgroup.subset_closure ⟨S, hS, rfl⟩)
    exact QuotientAddGroup.eq.2 h
  exact AdditiveOnShortExact.map_iso _ key e

/-- Two objects of a semisimple abelian category with the same class in the Grothendieck group are
isomorphic. -/
theorem iso_nonempty_of_grothendieckClass_eq [TensorCat.IsSemisimple C] {X Y : C}
    (h : Abelian.grothendieckClass X = Abelian.grothendieckClass Y) : Nonempty (X ≅ Y) := by
  have := isSemisimpleCategory_of_isSemisimple (C := C)
  exact Canon.GrothendieckRing.nonempty_iso_of_classOf_eq _ (classOf_eq_of_grothendieckClass_eq h)

/-- In a semisimple abelian category classes agree exactly when all multiplicities of simple
objects agree. -/
theorem grothendieckClass_eq_iff_compositionMultiplicity [TensorCat.IsSemisimple C] {X Y : C} :
    Abelian.grothendieckClass X = Abelian.grothendieckClass Y ↔
      ∀ S : C, Simple S →
        Abelian.compositionMultiplicity X S = Abelian.compositionMultiplicity Y S := by
  have := isSemisimpleCategory_of_isSemisimple (C := C)
  constructor
  · intro h S hS
    rw [compositionMultiplicity_eq_multiplicity, compositionMultiplicity_eq_multiplicity]
    have := congrArg (fun c => (Canon.GrothendieckRing.basis Unit C).repr c
      (Canon.SimpleClass.mk S)) (classOf_eq_of_grothendieckClass_eq h)
    simpa using this
  · intro h
    have h' : Canon.GrothendieckRing.classOf Unit X = Canon.GrothendieckRing.classOf Unit Y := by
      refine (Canon.GrothendieckRing.basis Unit C).ext_elem fun s => ?_
      simp only [Canon.GrothendieckRing.repr_classOf, Nat.cast_inj]
      rw [← Canon.SimpleClass.mk_rep s, ← compositionMultiplicity_eq_multiplicity,
        ← compositionMultiplicity_eq_multiplicity, h _ inferInstance]
    obtain ⟨e⟩ := Canon.GrothendieckRing.nonempty_iso_of_classOf_eq _ h'
    exact grothendieckClass_eq_of_iso e

end Export
