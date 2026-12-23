import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Vector spaces as a triangulated category

The `ℚ`-vector spaces with the trivial shift `V⟦n⟧ = V` form a pretriangulated category, whose
distinguished triangles are the exact ones. It is the smallest category of coefficients on which a
formalism of four functors can be tried out. `Vec` is a copy of `ModuleCat ℚ`, so that the trivial
shift is not imposed on all modules.
-/

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated

noncomputable section

namespace ComplementaryLemmas

/-- The trivial shift, in which every `n` acts by the identity functor. -/
@[reducible] def trivialShift (C : Type*) [Category C] : HasShift C ℤ :=
  hasShiftMk C ℤ { F := fun _ => 𝟭 C, zero := Iso.refl _, add := fun _ _ => Iso.refl _ }

/-- Every functor commutes with trivial shifts. -/
@[reducible] def trivialCommShift {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    @Functor.CommShift C D _ _ F ℤ _ (trivialShift C) (trivialShift D) :=
  letI := trivialShift C
  letI := trivialShift D
  { commShiftIso _ := Iso.refl _
    commShiftIso_zero := by
      ext X
      simp only [Functor.CommShift.isoZero_hom_app, ShiftMkCore.shiftFunctorZero_eq]
      exact ((Category.comp_id _).trans (F.map_id _)).symm
    commShiftIso_add _ _ := by
      ext X
      simp only [Functor.CommShift.isoAdd, Functor.CommShift.isoAdd'_hom_app,
        ShiftMkCore.shiftFunctorAdd_eq, shiftFunctorAdd'_eq_shiftFunctorAdd]
      change 𝟙 _ = F.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      rw [F.map_id, Category.comp_id, Category.comp_id, Category.comp_id] }

/-- A triangle `A → B → C → A` of vector spaces that is exact at each vertex. -/
def IsExactTriangle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : C →ₗ[ℚ] A) :
    Prop :=
  LinearMap.ker g = LinearMap.range f ∧ LinearMap.ker h = LinearMap.range g ∧
    LinearMap.ker f = LinearMap.range h

namespace IsExactTriangle

variable {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [Module ℚ A] [Module ℚ B] [Module ℚ C]
  [Module ℚ A'] [Module ℚ B'] [Module ℚ C'] {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} {h : C →ₗ[ℚ] A}
  {f' : A' →ₗ[ℚ] B'} {g' : B' →ₗ[ℚ] C'} {h' : C' →ₗ[ℚ] A'}

/-- Exactness of `A → B → C` in terms of elements. -/
theorem exact_iff : LinearMap.ker g = LinearMap.range f ↔ ∀ y, g y = 0 ↔ ∃ x, f x = y :=
  SetLike.ext_iff

/-- Exact triangles may be rotated, with a sign. -/
theorem rotate_iff : IsExactTriangle f g h ↔ IsExactTriangle g h (-f) := by
  rw [IsExactTriangle, IsExactTriangle, LinearMap.ker_neg, LinearMap.range_neg, and_comm, and_assoc]

/-- Exact triangles are invariant under isomorphism. -/
theorem of_equiv (a : A ≃ₗ[ℚ] A') (b : B ≃ₗ[ℚ] B') (c : C ≃ₗ[ℚ] C')
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ y, c (g y) = g' (b y)) (hh : ∀ z, a (h z) = h' (c z))
    (H : IsExactTriangle f' g' h') : IsExactTriangle f g h := by
  obtain ⟨H₁, H₂, H₃⟩ := H
  rw [exact_iff] at H₁ H₂ H₃
  refine ⟨exact_iff.2 fun y => ?_, exact_iff.2 fun z => ?_, exact_iff.2 fun x => ?_⟩
  · rw [← c.map_eq_zero_iff, hg, H₁, a.surjective.exists]
    exact exists_congr fun x => by rw [← hf, b.injective.eq_iff]
  · rw [← a.map_eq_zero_iff, hh, H₂, b.surjective.exists]
    exact exists_congr fun y => by rw [← hg, c.injective.eq_iff]
  · rw [← b.map_eq_zero_iff, hf, H₃, c.surjective.exists]
    exact exists_congr fun z => by rw [← hh, a.injective.eq_iff]

/-- Every linear map `f : A → B` lies in an exact triangle, with third vertex
`coker f × ker f`. -/
theorem cone (f : A →ₗ[ℚ] B) : IsExactTriangle f
    (LinearMap.prod (LinearMap.range f).mkQ (0 : B →ₗ[ℚ] LinearMap.ker f))
    ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd ℚ (B ⧸ LinearMap.range f) (LinearMap.ker f)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.ker_prod, Submodule.ker_mkQ, LinearMap.ker_zero, inf_top_eq]
  · refine exact_iff.2 fun z => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ z.1
      exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩
    · rintro ⟨y, rfl⟩
      rfl
  · rw [LinearMap.range_comp, Submodule.range_snd, Submodule.map_top, Submodule.range_subtype]

/-- A map of the first two vertices extends to a map of exact triangles. -/
theorem exists_fill (H : IsExactTriangle f g h) (H' : IsExactTriangle f' g' h') (a : A →ₗ[ℚ] A')
    (b : B →ₗ[ℚ] B') (hab : ∀ x, b (f x) = f' (a x)) :
    ∃ c : C →ₗ[ℚ] C', (∀ y, c (g y) = g' (b y)) ∧ ∀ z, a (h z) = h' (c z) := by
  obtain ⟨H₁, H₂, H₃⟩ := H
  obtain ⟨H₁', H₂', H₃'⟩ := H'
  rw [exact_iff] at H₁ H₂ H₃ H₁' H₂' H₃'
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range g)
  have hker : LinearMap.ker g ≤ LinearMap.ker (g' ∘ₗ b) := fun y hy => by
    obtain ⟨x, rfl⟩ := (H₁ y).1 hy
    exact (congrArg g' (hab x)).trans ((H₁' _).2 ⟨_, rfl⟩)
  let d₁ : LinearMap.range g →ₗ[ℚ] C' :=
    (LinearMap.ker g).liftQ (g' ∘ₗ b) hker ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  have hd₁ (y : B) : d₁ ⟨g y, y, rfl⟩ = g' (b y) :=
    congrArg ((LinearMap.ker g).liftQ (g' ∘ₗ b) hker)
      (LinearMap.quotKerEquivRange_symm_apply_image g y ⟨y, rfl⟩)
  have hmem (w : W) : (a ∘ₗ h ∘ₗ W.subtype) w ∈ LinearMap.range h' :=
    (H₃' _).1 ((hab _).symm.trans ((congrArg b ((H₃ _).2 ⟨_, rfl⟩)).trans (map_zero b)))
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective h'.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let d₂ : W →ₗ[ℚ] C' := s ∘ₗ (a ∘ₗ h ∘ₗ W.subtype).codRestrict _ hmem
  have hd₂ (w : W) : h' (d₂ w) = a (h w) :=
    congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, hmem w⟩)
  refine ⟨LinearMap.ofIsCompl hW d₁ d₂, fun y => ?_, fun z => ?_⟩
  · exact (LinearMap.ofIsCompl_apply_left hW ⟨g y, y, rfl⟩).trans (hd₁ y)
  · obtain ⟨_, w, ⟨y, rfl⟩, hw, rfl⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.1 hW.codisjoint z
    rw [map_add, map_add, map_add, (H₂ _).2 ⟨y, rfl⟩, map_zero, zero_add,
      LinearMap.ofIsCompl_apply_left hW ⟨g y, y, rfl⟩, hd₁, map_add, (H₂' _).2 ⟨_, rfl⟩, zero_add,
      LinearMap.ofIsCompl_apply_right hW ⟨w, hw⟩, hd₂]

end IsExactTriangle

/-- A triangle `X → Y → Z → X` of the category of vector spaces that is exact. -/
def IsExactTriangleHom {X Y Z : ModuleCat.{0} ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X) : Prop :=
  IsExactTriangle f.hom g.hom h.hom

namespace IsExactTriangleHom

variable {X Y Z X' Y' Z' : ModuleCat.{0} ℚ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X} {f' : X' ⟶ Y'}
  {g' : Y' ⟶ Z'} {h' : Z' ⟶ X'}

/-- Exact triangles are invariant under isomorphism. -/
theorem of_iso (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') (hf : f ≫ b.hom = a.hom ≫ f')
    (hg : g ≫ c.hom = b.hom ≫ g') (hh : h ≫ a.hom = c.hom ≫ h') (H : IsExactTriangleHom f' g' h') :
    IsExactTriangleHom f g h :=
  IsExactTriangle.of_equiv a.toLinearEquiv b.toLinearEquiv c.toLinearEquiv
    (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) x)
    (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) x)
    (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x) H

/-- The triangle `X → X → 0 → X` is exact. -/
theorem contractible (X : ModuleCat.{0} ℚ) (hZ : IsZero Z) (g : X ⟶ Z) (h : Z ⟶ X) :
    IsExactTriangleHom (𝟙 X) g h := by
  have := ModuleCat.subsingleton_of_isZero hZ
  refine ⟨?_, ?_, ?_⟩
  · rw [ModuleCat.hom_id, LinearMap.range_id, LinearMap.ker_eq_top]
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · rw [ModuleCat.hom_id, LinearMap.ker_id, eq_comm, LinearMap.range_eq_bot]
    exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]

/-- Exact triangles may be rotated, with a sign. -/
theorem rotate_iff : IsExactTriangleHom f g h ↔ IsExactTriangleHom g h (-f) :=
  IsExactTriangle.rotate_iff

/-- Every morphism lies in an exact triangle. -/
theorem exists_cone (f : X ⟶ Y) : ∃ (Z : ModuleCat.{0} ℚ) (g : Y ⟶ Z) (h : Z ⟶ X),
    IsExactTriangleHom f g h :=
  ⟨ModuleCat.of ℚ _, ModuleCat.ofHom _, ModuleCat.ofHom _, IsExactTriangle.cone f.hom⟩

/-- A map of the first two vertices extends to a map of exact triangles. -/
theorem exists_fill (H : IsExactTriangleHom f g h) (H' : IsExactTriangleHom f' g' h') (a : X ⟶ X')
    (b : Y ⟶ Y') (hab : f ≫ b = a ≫ f') : ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ a = c ≫ h' := by
  obtain ⟨c, hc, hc'⟩ := IsExactTriangle.exists_fill H H' a.hom b.hom
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hab) x
  exact ⟨ModuleCat.ofHom c, ModuleCat.hom_ext (LinearMap.ext hc),
    ModuleCat.hom_ext (LinearMap.ext hc')⟩

end IsExactTriangleHom

/-- The `ℚ`-vector spaces, as a category of coefficients with the trivial shift. -/
def Vec : Type 1 := ModuleCat.{0} ℚ

namespace Vec

instance : Category Vec := inferInstanceAs (Category (ModuleCat.{0} ℚ))
instance : Preadditive Vec := inferInstanceAs (Preadditive (ModuleCat.{0} ℚ))
instance : HasZeroObject Vec := inferInstanceAs (HasZeroObject (ModuleCat.{0} ℚ))
instance : MonoidalCategory Vec := inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))
instance : MonoidalClosed Vec := inferInstanceAs (MonoidalClosed (ModuleCat.{0} ℚ))
instance : HasShift Vec ℤ := trivialShift Vec
instance (n : ℤ) : (shiftFunctor Vec n).Additive := inferInstanceAs (𝟭 Vec).Additive

/-- The vector spaces with the trivial shift are pretriangulated: the distinguished triangles are
the exact ones. -/
instance : Pretriangulated Vec where
  distinguishedTriangles := {T | IsExactTriangleHom T.mor₁ T.mor₂ T.mor₃}
  isomorphic_distinguished _ h _ e := IsExactTriangleHom.of_iso
    ((Triangle.π₁ : Triangle Vec ⥤ Vec).mapIso e) ((Triangle.π₂ : Triangle Vec ⥤ Vec).mapIso e)
    ((Triangle.π₃ : Triangle Vec ⥤ Vec).mapIso e) e.hom.comm₁ e.hom.comm₂ e.hom.comm₃ h
  contractible_distinguished X := IsExactTriangleHom.contractible X (isZero_zero Vec) _ _
  distinguished_cocone_triangle f := IsExactTriangleHom.exists_cone f
  rotate_distinguished_triangle _ := IsExactTriangleHom.rotate_iff
  complete_distinguished_triangle_morphism _ _ h₁ h₂ a b comm :=
    IsExactTriangleHom.exists_fill h₁ h₂ a b comm

end Vec

end ComplementaryLemmas
