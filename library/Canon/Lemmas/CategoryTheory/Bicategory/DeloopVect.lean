/-
The one-object bicategory of finite-dimensional vector spaces: local structure, adjoints and the
simple object.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjAdjoint
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The one-object bicategory of finite-dimensional vector spaces

For a field `k`, the monoidal category of finite-dimensional `k`-vector spaces is a bicategory
`B(Vec_k)` with one object: its 1-morphisms are the vector spaces, composed by the tensor
product, and its 2-morphisms are the linear maps.  This file collects what makes it the standard
example of a presemisimple 2-category: its category of 1-morphisms is finite semisimple, every
1-morphism has both adjoints, and its object is simple.

## Main results

* `CategoryTheory.MonoidalSingleObj.isLocallyAdditive`,
  `CategoryTheory.MonoidalSingleObj.isLocallySemisimple`,
  `CategoryTheory.MonoidalSingleObj.isLocallyFiniteSemisimple`: the one-object bicategory of a
  monoidal category inherits these from the category.
* `CategoryTheory.MonoidalSingleObj.exists_eq_smul_id_of_simple`: an endomorphism of a simple
  finite-dimensional vector space is a scalar.
* `CategoryTheory.MonoidalSingleObj.nonempty_iso_unit_of_isFullyFaithful`: a fully faithful
  1-morphism of `B(Vec_k)` is isomorphic to the identity.
* `CategoryTheory.MonoidalSingleObj.isSimple_fgModuleCat`: the object of `B(Vec_k)` is simple.
-/

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory Limits

universe v u

attribute [local instance] preadditiveHom linearHom

section General

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The one-object bicategory of a monoidal category with finite direct sums and an additive
tensor product is locally additive. -/
theorem isLocallyAdditive [HasFiniteBiproducts C] :
    Bicategory.IsLocallyAdditive (MonoidalSingleObj C) where
  homBiproducts _ _ := inferInstanceAs (HasFiniteBiproducts C)
  whiskerLeft_add f _ _ η θ := MonoidalPreadditive.whiskerLeft_add (C := C) (X := f) η θ
  add_whiskerRight η θ h := MonoidalPreadditive.add_whiskerRight (C := C) (X := h) η θ

/-- The one-object bicategory of a semisimple monoidal category is locally semisimple. -/
theorem isLocallySemisimple [IsSemisimpleCategory C] :
    Bicategory.IsLocallySemisimple (MonoidalSingleObj C) where
  toIsLocallyAdditive := isLocallyAdditive C
  isSemisimpleCategory _ _ := inferInstanceAs (IsSemisimpleCategory C)

/-- The one-object bicategory of a finite semisimple monoidal category is locally finite
semisimple. -/
theorem isLocallyFiniteSemisimple (k : Type*) [Field k] [Linear k C]
    [IsFiniteSemisimpleCategory C k] :
    Bicategory.IsLocallyFiniteSemisimple (MonoidalSingleObj C) where
  toIsLocallySemisimple := isLocallySemisimple C
  finite_simpleClasses _ _ := IsFiniteSemisimpleCategory.finite_simpleClasses (C := C) k

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The one-object bicategory of a monoidal category has at most one object. -/
theorem subsingleton : Subsingleton (MonoidalSingleObj C) :=
  ⟨fun _ _ => rfl⟩

section Linear

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

/-- Whiskering on the left in the one-object bicategory of a linear monoidal category commutes
with the scalars. -/
theorem whiskerLeft_smul {a b c : MonoidalSingleObj C} (p : a ⟶ b) {q r : b ⟶ c} (t : k)
    (η : q ⟶ r) : Bicategory.whiskerLeft p (t • η) = t • Bicategory.whiskerLeft p η :=
  MonoidalLinear.whiskerLeft_smul (C := C) p t η

/-- Whiskering on the right in the one-object bicategory of a linear monoidal category commutes
with the scalars. -/
theorem smul_whiskerRight {a b c : MonoidalSingleObj C} {p q : a ⟶ b} (t : k) (η : p ⟶ q)
    (r : b ⟶ c) : Bicategory.whiskerRight (t • η) r = t • Bicategory.whiskerRight η r :=
  MonoidalLinear.smul_whiskerRight (C := C) t η r

end Linear

end General

section Vect

variable (k : Type u) [Field k]

/-- The unit of the tensor product of finite-dimensional vector spaces, the line, is simple. -/
theorem simple_unit_fgModuleCat : Simple (𝟙_ (FGModuleCat.{u} k)) :=
  FinSemisimpleLinCat.simple_fgModuleCat_self k

/-- Every endomorphism of the line is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_unit_fgModuleCat (φ : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    ∃ c : k, φ = c • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine ⟨φ.hom.hom (1 : k), ?_⟩
  ext
  change φ.hom.hom (1 : k) = φ.hom.hom (1 : k) • (1 : k)
  rw [smul_eq_mul, mul_one]

/-- The identity of the line is not zero. -/
theorem id_unit_fgModuleCat_ne_zero : 𝟙 (𝟙_ (FGModuleCat.{u} k)) ≠ 0 :=
  have := simple_unit_fgModuleCat k
  id_nonzero _

/-- Every endomorphism of a simple finite-dimensional vector space is a scalar multiple of the
identity. -/
theorem exists_eq_smul_id_of_simple (V : FGModuleCat.{u} k) [Simple V] (φ : V ⟶ V) :
    ∃ c : k, φ = c • 𝟙 V := by
  obtain ⟨e⟩ : Nonempty (V ≅ 𝟙_ (FGModuleCat.{u} k)) :=
    FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self k V
  obtain ⟨c, hc⟩ := exists_eq_smul_id_unit_fgModuleCat k (e.inv ≫ φ ≫ e.hom)
  refine ⟨c, ?_⟩
  have := congrArg (fun ψ => e.hom ≫ ψ ≫ e.inv) hc
  simpa using this

/-- A finite-dimensional vector space `V` such that tensoring with `V` is fully faithful is
isomorphic to the line: a fully faithful 1-morphism of the one-object bicategory of
finite-dimensional vector spaces is isomorphic to the identity 1-morphism. -/
theorem nonempty_iso_unit_of_isFullyFaithful (V : FGModuleCat.{u} k)
    (hV : Bicategory.IsFullyFaithful (B := MonoidalSingleObj (FGModuleCat.{u} k))
      (A := MonoidalSingleObj.star _) (X := MonoidalSingleObj.star _) V) :
    Nonempty (V ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  let F : FGModuleCat.{u} k ⥤ FGModuleCat.{u} k :=
    Bicategory.postcomp (B := MonoidalSingleObj (FGModuleCat.{u} k))
      (b := MonoidalSingleObj.star _) (c := MonoidalSingleObj.star _)
      (MonoidalSingleObj.star _) V
  have hF : ∀ {X Y : FGModuleCat.{u} k} (φ : X ⟶ Y), F.map φ = φ ▷ V := fun _ => rfl
  obtain ⟨hfull, hfaith⟩ : F.Full ∧ F.Faithful := hV (MonoidalSingleObj.star _)
  have hu := simple_unit_fgModuleCat k
  -- every endomorphism of `V` is a scalar
  have hsc : ∀ ψ : V ⟶ V, ∃ c : k, ψ = c • 𝟙 V := fun ψ => by
    obtain ⟨φ, hφ⟩ := F.map_surjective (X := 𝟙_ (FGModuleCat.{u} k))
      (Y := 𝟙_ (FGModuleCat.{u} k)) ((λ_ V).hom ≫ ψ ≫ (λ_ V).inv)
    obtain ⟨c, hc⟩ := exists_eq_smul_id_unit_fgModuleCat k φ
    refine ⟨c, ?_⟩
    rw [hF, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at hφ
    have h : (λ_ V).inv ≫ (c • 𝟙 (𝟙_ (FGModuleCat.{u} k) ⊗ V)) ≫ (λ_ V).hom =
        (λ_ V).inv ≫ ((λ_ V).hom ≫ ψ ≫ (λ_ V).inv) ≫ (λ_ V).hom :=
      congrArg (fun χ => (λ_ V).inv ≫ χ ≫ (λ_ V).hom) hφ
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] at h
    exact h.symm
  -- `V` is not zero
  have hV0 : ¬ IsZero V := fun h0 => by
    have hz : IsZero (𝟙_ (FGModuleCat.{u} k) ⊗ V) := by
      rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero V).1 h0,
        MonoidalPreadditive.whiskerLeft_zero]
    have h1 : F.map (𝟙 (𝟙_ (FGModuleCat.{u} k))) =
        F.map (0 : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) := hz.eq_of_src _ _
    exact id_unit_fgModuleCat_ne_zero k (F.map_injective h1)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨eV⟩⟩ := FinSemisimpleLinCat.isSemisimpleObject_fgModuleCat k V
  have hscb : ∀ ψ : b.pt ⟶ b.pt, ∃ c : k, ψ = c • 𝟙 b.pt := fun ψ => by
    obtain ⟨c, hc⟩ := hsc (eV.inv ≫ ψ ≫ eV.hom)
    refine ⟨c, ?_⟩
    have := congrArg (fun χ => eV.hom ≫ χ ≫ eV.inv) hc
    simpa using this
  obtain _ | m := n
  · refine absurd (IsZero.of_iso ?_ eV.symm) hV0
    rw [IsZero.iff_id_eq_zero, ← Limits.IsBilimit.total hb]
    simp
  · have := hS 0
    obtain ⟨c, hc⟩ := hscb (b.π 0 ≫ b.ι 0)
    have hι : b.ι 0 ≠ 0 := fun h0 =>
      id_nonzero (S 0) (by rw [← Limits.bicone_ι_π_self b 0, h0, zero_comp])
    have h2 : (c - 1) • b.ι 0 = 0 := by
      have h3 : b.ι 0 ≫ b.π 0 ≫ b.ι 0 = c • b.ι 0 := by rw [hc, Linear.comp_smul, Category.comp_id]
      rw [← Category.assoc, Limits.bicone_ι_π_self b 0, Category.id_comp] at h3
      rw [sub_smul, one_smul, ← h3, sub_self]
    have hc1 : c = 1 := by
      rcases smul_eq_zero.1 h2 with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hι
    rw [hc1, one_smul] at hc
    obtain ⟨e⟩ := FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self k (S 0)
    exact ⟨eV.symm ≪≫ ⟨b.π 0, b.ι 0, hc, Limits.bicone_ι_π_self b 0⟩ ≪≫ e⟩

/-- Every object of the one-object bicategory of finite-dimensional vector spaces is simple: it
is not a zero object, as its identity 1-morphism, the line, is not zero, and a fully faithful
1-morphism into it is isomorphic to the identity. -/
theorem isSimple_fgModuleCat (X : MonoidalSingleObj (FGModuleCat.{u} k)) :
    Bicategory.IsSimple X := by
  refine ⟨fun h => ?_, fun A f hf => Or.inr ?_⟩
  · have := simple_unit_fgModuleCat k
    exact Simple.not_isZero (𝟙_ (FGModuleCat.{u} k)) (h.isZero (𝟙 X))
  · obtain ⟨e⟩ := nonempty_iso_unit_of_isFullyFaithful k f hf
    exact ⟨Bicategory.Equivalence.id _, ⟨e.symm⟩⟩

/-- Every finite-dimensional vector space is a left adjoint in the one-object bicategory: its
right adjoint is its dual. -/
theorem isLeftAdjoint_fgModuleCat (V : FGModuleCat.{u} k) :
    Bicategory.IsLeftAdjoint (B := MonoidalSingleObj (FGModuleCat.{u} k))
      (a := MonoidalSingleObj.star _) (b := MonoidalSingleObj.star _) V :=
  isLeftAdjoint_of_hasRightDual V

/-- Every finite-dimensional vector space is a right adjoint in the one-object bicategory: the
tensor product is symmetric, so its dual is also its left adjoint. -/
theorem isRightAdjoint_fgModuleCat (V : FGModuleCat.{u} k) :
    Bicategory.IsRightAdjoint (B := MonoidalSingleObj (FGModuleCat.{u} k))
      (a := MonoidalSingleObj.star _) (b := MonoidalSingleObj.star _) V :=
  haveI : HasLeftDual V := BraidedCategory.hasLeftDualOfHasRightDual
  isRightAdjoint_of_hasLeftDual V

end Vect

end CategoryTheory.MonoidalSingleObj
