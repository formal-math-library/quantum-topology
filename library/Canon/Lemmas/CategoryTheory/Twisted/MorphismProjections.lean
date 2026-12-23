/-
Projections of the morphisms of a differential graded symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.CategoryTheory.Twisted.Indexed

/-!
# Projections of morphisms

A projection of the complexes of morphisms of a differential graded symmetric monoidal category `C`
that respects composition and unions has an ideal as its kernel.  If its values at the morphisms
between the objects `F a`, for a faithful functor `F : A ⥤ C`, are the morphisms of `A`, then `A` is
a quotient of the category of these objects.

## Main definitions

* `CategoryTheory.MorphismProjection`
* `CategoryTheory.MorphismProjection.IsImage.retraction`: the functor to `A`.
-/

universe w v u u' v'

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory

/-- A projection of the complexes of morphisms that respects composition and unions. -/
structure MorphismProjection (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] where
  /-- The projection. -/
  app (X Y : C) : (X ⟶ Y) →ₗ[R] (X ⟶ Y)
  app_mem : ∀ {X Y : C} {n : ℤ} {f : X ⟶ Y}, f ∈ homDeg X Y n → app X Y f ∈ homDeg X Y n
  d_app : ∀ {X Y : C} (f : X ⟶ Y), d X Y (app X Y f) = app X Y (d X Y f)
  app_app : ∀ {X Y : C} (f : X ⟶ Y), app X Y (app X Y f) = app X Y f
  app_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), app X Z (f ≫ g) = app X Y f ≫ app Y Z g
  app_tensorHom : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'), app _ _ (tensorHom f g) =
    tensorHom (app X X' f) (app Y Y' g)

namespace MorphismProjection

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] (P : MorphismProjection R C)

theorem app_inv {X Y : C} {e : X ≅ Y} (he : P.app X Y e.hom = e.hom) (hY : P.app Y Y (𝟙 Y) = 𝟙 Y) :
    P.app Y X e.inv = e.inv := by
  rw [← cancel_mono e.hom, e.inv_hom_id, ← hY, ← e.inv_hom_id, P.app_comp, he]

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]

/-- The functor `F` identifies the morphisms of `A` with the values of the projection at the
morphisms between the objects `F a`. -/
structure IsImage (F : DGSymmetricMonoidalFunctor R A C) : Prop where
  injective : ∀ {a b : A} {f g : a ⟶ b}, F.map f = F.map g → f = g
  app_map : ∀ {a b : A} (f : a ⟶ b), P.app _ _ (F.map f) = F.map f
  app_μ : ∀ a b : A, P.app _ _ (F.μ a b) = F.μ a b
  exists_map_eq : ∀ {a b : A} (f : F.obj a ⟶ F.obj b), ∃ g : a ⟶ b, F.map g = P.app _ _ f

namespace IsImage

variable {P} {F : DGSymmetricMonoidalFunctor R A C} (h : P.IsImage F)

/-- The morphism of `A` that a morphism between objects `F a` gives. -/
def lift {a b : A} (f : F.obj a ⟶ F.obj b) : a ⟶ b := (h.exists_map_eq f).choose

theorem map_lift {a b : A} (f : F.obj a ⟶ F.obj b) : F.map (h.lift f) = P.app _ _ f :=
  (h.exists_map_eq f).choose_spec

theorem lift_map {a b : A} (f : a ⟶ b) : h.lift (F.map f) = f :=
  h.injective ((h.map_lift _).trans (h.app_map f))

theorem lift_id (a : A) : h.lift (𝟙 (F.obj a)) = 𝟙 a := by
  rw [← F.map_id, h.lift_map]

theorem lift_comp {a b c : A} (f : F.obj a ⟶ F.obj b) (g : F.obj b ⟶ F.obj c) :
    h.lift (f ≫ g) = h.lift f ≫ h.lift g :=
  h.injective (by rw [F.map_comp, h.map_lift, h.map_lift, h.map_lift, P.app_comp])

theorem lift_add {a b : A} (f g : F.obj a ⟶ F.obj b) : h.lift (f + g) = h.lift f + h.lift g :=
  h.injective (by rw [F.map_add, h.map_lift, h.map_lift, h.map_lift, map_add])

theorem lift_smul {a b : A} (r : R) (f : F.obj a ⟶ F.obj b) : h.lift (r • f) = r • h.lift f :=
  h.injective (by rw [F.map_smul, h.map_lift, h.map_lift, map_smul])

theorem lift_d {a b : A} (f : F.obj a ⟶ F.obj b) : h.lift (d _ _ f) = d a b (h.lift f) :=
  h.injective (by rw [F.map_d, h.map_lift, h.map_lift, P.d_app])

theorem lift_mem {a b : A} {f : F.obj a ⟶ F.obj b} {n : ℤ} (hf : f ∈ homDeg _ _ n) :
    h.lift f ∈ homDeg a b n := by
  have e : F.map (DirectSum.decompose (homDeg a b) (h.lift f) n).1 =
      DirectSum.decompose (homDeg _ _) (F.map (h.lift f)) n :=
    decompose_map (LeftModule.restrictScalarsMonoidalMap F a b) F.map_mem (h.lift f) n
  rw [h.map_lift, DirectSum.decompose_of_mem_same _ (P.app_mem hf), ← h.map_lift] at e
  exact h.injective e ▸ SetLike.coe_mem _

theorem lift_tensorHom {a a' b b' : A} (f : F.obj a ⟶ F.obj a') (g : F.obj b ⟶ F.obj b')
    [IsIso (F.μ a b)] : h.lift (inv (F.μ a b) ≫ tensorHom f g ≫ F.μ a' b') =
      tensorHom (h.lift f) (h.lift g) := by
  have e : P.app _ _ (inv (F.μ a b)) = inv (F.μ a b) :=
    P.app_inv (e := asIso (F.μ a b)) (h.app_μ a b) (by rw [← F.map_id, h.app_map])
  refine h.injective ?_
  rw [h.map_lift, P.app_comp, e, IsIso.inv_comp_eq, ← F.μ_natural, P.app_comp, h.app_μ,
    P.app_tensorHom, h.map_lift, h.map_lift]

variable [∀ a b, IsIso (F.μ a b)]

variable (F) in
/-- The objects `F a`. -/
@[simps]
def family : ObjectFamily R C (tensorObj (R := R) (C := A)) where
  obj := F.obj
  iso a b := asIso (F.μ a b)
  iso_mem a b := F.μ_mem a b

theorem map_associator (a b c : A) :
    ((family F).associator a b c).hom = F.map (associator (R := R) a b c).hom := by
  have h₁ := F.associativity a b c
  have h₂ := (ObjectFamily.Index.eval (family F)).associativity ⟨a⟩ ⟨b⟩ ⟨c⟩
  have := isIso_tensorHom (F.μ_mem a b) ((closedDegZero C).id_mem (F.obj c))
  exact (cancel_epi (F.μ (tensorObj (R := R) a b) c)).1
    ((cancel_epi (tensorHom (F.μ a b) (𝟙 (F.obj c)))).1 (h₂.trans h₁.symm))

theorem map_braiding (a b : A) :
    ((family F).braiding a b).hom = F.map (braiding (R := R) a b).hom := by
  have h₁ := F.symmetry a b
  have h₂ := (ObjectFamily.Index.eval (family F)).symmetry ⟨a⟩ ⟨b⟩
  exact (cancel_epi (F.μ a b)).1 (h₂.symm.trans h₁)

/-- The category `A` as a quotient of the category of the objects `F a`. -/
def retraction : DGSymmetricMonoidalFunctor R (ObjectFamily.Index (family F)) A where
  obj a := a.val
  map f := h.lift f
  map_id a := h.lift_id a.val
  map_comp f g := h.lift_comp f g
  map_add f g := h.lift_add f g
  map_smul r f := h.lift_smul r f
  map_mem hf := h.lift_mem hf
  map_d f := h.lift_d f
  μ a b := 𝟙 _
  μ_mem a b := (closedDegZero A).id_mem _
  μ_natural f g := by
    rw [Category.comp_id, Category.id_comp]
    exact (h.lift_tensorHom f g).symm
  associativity a b c := by
    have e : h.lift ((family F).associator a.val b.val c.val).hom = _ :=
      (congrArg h.lift (map_associator a.val b.val c.val)).trans (h.lift_map _)
    rw [tensorHom_id, tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id]
    exact e.trans (Category.comp_id _).symm
  symmetry a b := by
    have e : h.lift ((family F).braiding a.val b.val).hom = _ :=
      (congrArg h.lift (map_braiding a.val b.val)).trans (h.lift_map _)
    rw [Category.comp_id, Category.id_comp]
    exact e.symm

end IsImage

end MorphismProjection

end CategoryTheory

end
