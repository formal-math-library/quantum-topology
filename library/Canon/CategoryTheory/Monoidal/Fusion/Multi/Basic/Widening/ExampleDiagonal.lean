import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple

universe u

namespace CategoryTheory.MultiBasicDiagonalExample

open MonoidalCategory Limits ZeroObject

section Product

variable {C : Type*} {D : Type*} [Category C] [Category D]

/-- The componentwise zero morphisms `(0, 0) : (X₁, X₂) ⟶ (Y₁, Y₂)` of a product category. -/
scoped instance prodHasZeroMorphisms [HasZeroMorphisms C] [HasZeroMorphisms D] :
    HasZeroMorphisms (C × D) :=
  { zero := fun X Y => ⟨((0 : X.1 ⟶ Y.1), (0 : X.2 ⟶ Y.2))⟩
    comp_zero := fun {X Y} f Z => by
      have h₁ : f.1 ≫ (0 : Y.1 ⟶ Z.1) = 0 := comp_zero
      have h₂ : f.2 ≫ (0 : Y.2 ⟶ Z.2) = 0 := comp_zero
      exact Prod.hom_ext h₁ h₂
    zero_comp := fun X {Y Z} f => by
      have h₁ : (0 : X.1 ⟶ Y.1) ≫ f.1 = 0 := zero_comp
      have h₂ : (0 : X.2 ⟶ Y.2) ≫ f.2 = 0 := zero_comp
      exact Prod.hom_ext h₁ h₂ }

/-- The first component of the zero morphism of `C × D` is zero. -/
theorem zero_fst [HasZeroMorphisms C] [HasZeroMorphisms D] (X Y : C × D) :
    (0 : X ⟶ Y).1 = 0 := rfl

/-- The second component of the zero morphism of `C × D` is zero. -/
theorem zero_snd [HasZeroMorphisms C] [HasZeroMorphisms D] (X Y : C × D) :
    (0 : X ⟶ Y).2 = 0 := rfl

/-- A morphism of `C × D` whose two components are monomorphisms is a monomorphism. -/
theorem mono_of_components {X Y : C × D} (f : X ⟶ Y) (h₁ : Mono f.1) (h₂ : Mono f.2) : Mono f :=
  ⟨fun g h w => by
    have w₁ : g.1 ≫ f.1 = h.1 ≫ f.1 := (Prod.hom_ext_iff.1 w).1
    have w₂ : g.2 ≫ f.2 = h.2 ≫ f.2 := (Prod.hom_ext_iff.1 w).2
    exact Prod.hom_ext (Mono.right_cancellation _ _ w₁) (Mono.right_cancellation _ _ w₂)⟩

/-- The first component of a monomorphism of `C × D` is a monomorphism. -/
theorem mono_fst_of_mono {X Y : C × D} (f : X ⟶ Y) [Mono f] : Mono f.1 :=
  ⟨fun {Z} g h w => by
    have e := Mono.right_cancellation (f := f) (((g, 𝟙 X.2) : (Z, X.2) ⟶ X))
      (((h, 𝟙 X.2) : (Z, X.2) ⟶ X)) (Prod.hom_ext w rfl)
    exact (Prod.hom_ext_iff.1 e).1⟩

/-- The second component of a monomorphism of `C × D` is a monomorphism. -/
theorem mono_snd_of_mono {X Y : C × D} (f : X ⟶ Y) [Mono f] : Mono f.2 :=
  ⟨fun {Z} g h w => by
    have e := Mono.right_cancellation (f := f) (((𝟙 X.1, g) : (X.1, Z) ⟶ X))
      (((𝟙 X.1, h) : (X.1, Z) ⟶ X)) (Prod.hom_ext rfl w)
    exact (Prod.hom_ext_iff.1 e).2⟩

end Product

section Diagonal

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]

/-- For a simple object `X` of `C`, the object `(X, 0)` of `C × C` is simple. -/
theorem simple_left (X : C) [Simple X] : Simple ((X, 0) : C × C) :=
  Simple.mk fun {Y} f _ => by
    have h₁ : Mono f.1 := mono_fst_of_mono f
    have h₂ : Mono f.2 := mono_snd_of_mono f
    have hY₂ : IsZero Y.2 := IsZero.of_mono f.2 (isZero_zero _)
    have hf₂ : IsIso f.2 :=
      isIso_of_source_target_iso_zero f.2 hY₂.isoZero (isZero_zero _).isoZero
    constructor
    · intro hf h0
      have : IsIso f.1 := (Prod.fst _ _).map_isIso f
      exact ((Simple.mono_isIso_iff_nonzero f.1).1 this) ((Prod.hom_ext_iff.1 h0).1)
    · intro hf
      have h01 : f.1 ≠ 0 := fun h0 =>
        hf (Prod.hom_ext h0 ((isZero_zero C).eq_of_tgt _ _))
      have : IsIso f.1 := (Simple.mono_isIso_iff_nonzero f.1).2 h01
      exact (isIso_prod_iff _ _).2 ⟨this, hf₂⟩

/-- For a simple object `X` of `C`, the object `(0, X)` of `C × C` is simple. -/
theorem simple_right (X : C) [Simple X] : Simple ((0, X) : C × C) :=
  Simple.mk fun {Y} f _ => by
    have h₁ : Mono f.1 := mono_fst_of_mono f
    have h₂ : Mono f.2 := mono_snd_of_mono f
    have hY₁ : IsZero Y.1 := IsZero.of_mono f.1 (isZero_zero _)
    have hf₁ : IsIso f.1 :=
      isIso_of_source_target_iso_zero f.1 hY₁.isoZero (isZero_zero _).isoZero
    constructor
    · intro hf h0
      have : IsIso f.2 := (Prod.snd _ _).map_isIso f
      exact ((Simple.mono_isIso_iff_nonzero f.2).1 this) ((Prod.hom_ext_iff.1 h0).2)
    · intro hf
      have h02 : f.2 ≠ 0 := fun h0 =>
        hf (Prod.hom_ext ((isZero_zero C).eq_of_tgt _ _) h0)
      have : IsIso f.2 := (Simple.mono_isIso_iff_nonzero f.2).2 h02
      exact (isIso_prod_iff _ _).2 ⟨hf₁, this⟩

omit [HasZeroObject C] in
/-- The diagonal `V ↦ (V, V)` is dominant: every object `(Y₁, Y₂)` of `C × C`, simple or not, is
a subobject of the image `(Y₁ ⊞ Y₂, Y₁ ⊞ Y₂)` of `Y₁ ⊞ Y₂`, by the two inclusions. -/
theorem diag_isDominant [HasBinaryBiproducts C] : (Functor.diag C).IsDominant := fun Y _ =>
  ⟨Y.1 ⊞ Y.2, ((biprod.inl, biprod.inr) : Y ⟶ (Y.1 ⊞ Y.2, Y.1 ⊞ Y.2)),
    mono_of_components _ (inferInstanceAs (Mono (biprod.inl : Y.1 ⟶ Y.1 ⊞ Y.2)))
      (inferInstanceAs (Mono (biprod.inr : Y.2 ⟶ Y.1 ⊞ Y.2)))⟩

/-- For a simple object `X`, the simple object `(X, 0)` is isomorphic to no image `(V, V)` of the
diagonal. -/
theorem not_iso_diag_left (X : C) [Simple X] (V : C) :
    IsEmpty ((Functor.diag C).obj V ≅ (X, 0)) := by
  refine ⟨fun e => ?_⟩
  have hV : IsZero V := (isZero_zero C).of_iso ((Prod.snd _ _).mapIso e)
  exact Simple.not_isZero X (hV.of_iso ((Prod.fst _ _).mapIso e).symm)

/-- If `C` has a simple object, the diagonal is not essentially surjective, hence not an
equivalence. -/
theorem diag_not_essSurj (X : C) [Simple X] : ¬ (Functor.diag C).EssSurj := by
  intro h
  exact (not_iso_diag_left X ((Functor.diag C).objPreimage (X, 0))).false
    ((Functor.diag C).objObjPreimageIso (X, 0))

/-- For a simple object `X`, the simple object `(X, 0)` is a proper subobject of the image
`(X, X)` of `X`: the inclusion `(𝟙, 0) : (X, 0) ⟶ (X, X)` is a monomorphism and not an
isomorphism. -/
theorem left_properSubobject (X : C) [Simple X] :
    ∃ f : ((X, 0) : C × C) ⟶ (Functor.diag C).obj X, Mono f ∧ ¬ IsIso f := by
  refine ⟨((𝟙 X, 0) : ((X, 0) : C × C) ⟶ (X, X)), ?_, ?_⟩
  · refine mono_of_components _ (inferInstanceAs (Mono (𝟙 X))) ?_
    exact ⟨fun g h _ => (isZero_zero C).eq_of_tgt g h⟩
  · intro hf
    have : IsIso (0 : (0 : C) ⟶ X) := ((isIso_prod_iff _ _).1 hf).2
    exact Simple.not_isZero X ((isZero_zero C).of_iso (asIso (0 : (0 : C) ⟶ X)).symm)

/-- Near miss: for a simple object `X`, the functor `V ↦ (V, 0)` is not dominant: the simple object
`(0, X)` is a subobject of no `(V, 0)`, since a monomorphism `X ⟶ 0` would make `X` zero. -/
theorem sectL_zero_not_isDominant (X : C) [Simple X] :
    ¬ (Prod.sectL C (0 : C)).IsDominant := by
  intro h
  obtain ⟨V, f, hf⟩ := h (0, X) (simple_right X)
  have : Mono f.2 := mono_snd_of_mono f
  exact Simple.not_isZero X (IsZero.of_mono f.2 (isZero_zero C))

end Diagonal

section FiniteDimensional

variable (k : Type u) [Field k]

/-- The line `k` is a simple object of `FGModuleCat k`: its only subspaces are `0` and `k`. -/
theorem fgModuleCat_simple_self : Simple (FGModuleCat.of k k) :=
  haveI : Simple ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj (FGModuleCat.of k k)) :=
    simple_of_isSimpleModule (R := k) (M := k)
  Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) _

/-- The diagonal `FGModuleCat k ⥤ FGModuleCat k × FGModuleCat k` is monoidal
(Mathlib's structure). -/
theorem fg_diag_monoidal : Nonempty (Functor.diag (FGModuleCat.{u} k)).Monoidal := ⟨inferInstance⟩

/-- The unit of `FGModuleCat k × FGModuleCat k` is `(k, k)`, the image of the unit `k`. -/
theorem fg_unit_eq : 𝟙_ (FGModuleCat.{u} k × FGModuleCat.{u} k) =
    (Functor.diag (FGModuleCat.{u} k)).obj (𝟙_ (FGModuleCat.{u} k)) := rfl

/-- The diagonal of finite-dimensional spaces is dominant. -/
theorem fg_diag_isDominant : (Functor.diag (FGModuleCat.{u} k)).IsDominant :=
  diag_isDominant

/-- The diagonal of finite-dimensional spaces is not essentially surjective: `(k, 0)` is not of
the form `(V, V)`. -/
theorem fg_diag_not_essSurj : ¬ (Functor.diag (FGModuleCat.{u} k)).EssSurj :=
  haveI := fgModuleCat_simple_self k
  diag_not_essSurj (FGModuleCat.of k k)

/-- `(k, 0)` and `(0, k)` are simple objects of `FGModuleCat k × FGModuleCat k`. -/
theorem fg_simple_left_right :
    Simple ((FGModuleCat.of k k, 0) : FGModuleCat.{u} k × FGModuleCat.{u} k) ∧
      Simple ((0, FGModuleCat.of k k) : FGModuleCat.{u} k × FGModuleCat.{u} k) :=
  haveI := fgModuleCat_simple_self k
  ⟨simple_left _, simple_right _⟩

/-- Near miss on finite-dimensional spaces: `V ↦ (V, 0)` is not dominant. -/
theorem fg_sectL_zero_not_isDominant :
    ¬ (Prod.sectL (FGModuleCat.{u} k) (0 : FGModuleCat.{u} k)).IsDominant :=
  haveI := fgModuleCat_simple_self k
  sectL_zero_not_isDominant (FGModuleCat.of k k)

end FiniteDimensional

section AllVectorSpaces

variable (k : Type u) [Field k]

/-- The diagonal `ModuleCat k ⥤ ModuleCat k × ModuleCat k` (all `k`-vector spaces) is monoidal. -/
theorem diag_monoidal : Nonempty (Functor.diag (ModuleCat.{u} k)).Monoidal := ⟨inferInstance⟩

/-- The diagonal of all `k`-vector spaces is dominant. -/
theorem vec_diag_isDominant : (Functor.diag (ModuleCat.{u} k)).IsDominant :=
  diag_isDominant

/-- The diagonal of all `k`-vector spaces is not essentially surjective. -/
theorem vec_diag_not_essSurj : ¬ (Functor.diag (ModuleCat.{u} k)).EssSurj :=
  diag_not_essSurj (ModuleCat.of k k)

/-- Near miss on all `k`-vector spaces: `V ↦ (V, 0)` is not dominant. -/
theorem vec_sectL_zero_not_isDominant :
    ¬ (Prod.sectL (ModuleCat.{u} k) (0 : ModuleCat.{u} k)).IsDominant :=
  sectL_zero_not_isDominant (ModuleCat.of k k)

end AllVectorSpaces

end CategoryTheory.MultiBasicDiagonalExample
