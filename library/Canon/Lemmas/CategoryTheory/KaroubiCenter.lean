import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal

/-!
# The Drinfeld centre of a monoidal category maps to that of its Karoubi envelope

An object `(X, σ)` of the Drinfeld centre of a monoidal category `C` gives the object
`Karoubi.centerObj (X, σ)` of the centre of the Karoubi envelope: the half-braiding at a retract
`(W, p)` is `σ W` cut down by `p`.  This file makes the construction a functor
`CategoryTheory.Idempotents.Karoubi.centerFunctor C : Center C ⥤ Center (Karoubi C)`, which is
braided monoidal, full and faithful.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] monoidalCategory

/-- A morphism of the centre commutes with the half-braidings cut down by idempotents. -/
theorem centerObj_comm {T T' : Center C} (f : T ⟶ T') (U : Karoubi C) :
    (toKaroubi C).map f.f ▷ U ≫ ((centerObj T').2.β U).hom =
      ((centerObj T).2.β U).hom ≫ U ◁ (toKaroubi C).map f.f := by
  apply Hom.ext
  change (f.f ⊗ₘ U.p) ≫ (T'.1 ◁ U.p) ≫ (T'.2.β U.X).hom =
    ((T.1 ◁ U.p) ≫ (T.2.β U.X).hom) ≫ (U.p ⊗ₘ f.f)
  have h1 : T'.1 ◁ U.p ≫ T'.1 ◁ U.p = T'.1 ◁ U.p := by rw [← whiskerLeft_comp, idem]
  have h2 : T.1 ◁ U.p ≫ T.1 ◁ U.p = T.1 ◁ U.p := by rw [← whiskerLeft_comp, idem]
  rw [tensorHom_def f.f U.p, tensorHom_def U.p f.f, Category.assoc, reassoc_of% h1,
    HalfBraiding.naturality, f.comm_assoc, Category.assoc, ← HalfBraiding.naturality_assoc,
    reassoc_of% h2, HalfBraiding.naturality_assoc, whisker_exchange]

variable (C) in
/-- The functor from the Drinfeld centre of `C` to that of its Karoubi envelope: the
half-braiding at a retract `(W, p)` is the half-braiding at `W` cut down by `p`. -/
def centerFunctor : Center C ⥤ Center (Karoubi C) :=
  Center.liftFunctor (Center.forget C ⋙ toKaroubi C) (fun T => (centerObj T).2)
    (fun f U => centerObj_comm f U)

/-- The functor from the centre of `C` to the centre of its Karoubi envelope does not change the
underlying morphism of `C`. -/
@[simp] theorem centerFunctor_map_f_f {T T' : Center C} (f : T ⟶ T') :
    ((centerFunctor C).map f).f.f = f.f := rfl

/-- The unit comparison of the monoidal functor from the centre of `C` to the Karoubi envelope of
`C` is the identity of the unit object. -/
private theorem forget_toKaroubi_ε_f :
    (ε (Center.forget C ⋙ toKaroubi C)).f = 𝟙 (𝟙_ C) := by
  rw [Functor.LaxMonoidal.comp_ε, comp_f, toKaroubi_ε_f]
  exact Category.id_comp _

/-- The tensor comparison of the monoidal functor from the centre of `C` to the Karoubi envelope
of `C` is the identity of `T ⊗ T'`. -/
private theorem forget_toKaroubi_μ_f (T T' : Center C) :
    (μ (Center.forget C ⋙ toKaroubi C) T T').f = 𝟙 (T.1 ⊗ T'.1) := by
  rw [Functor.LaxMonoidal.comp_μ, comp_f, toKaroubi_μ_f]
  exact Category.id_comp _

/-- The half-braidings of `centerObj` are compatible with the unit: at the unit of the centre of
`C` they are the half-braiding of the unit of the centre of the Karoubi envelope. -/
private theorem centerObj_ε (U : Karoubi C) :
    ε (Center.forget C ⋙ toKaroubi C) ▷ U ≫ ((centerObj (𝟙_ (Center C))).2.β U).hom =
      ((𝟙_ (Center (Karoubi C))).2.β U).hom ≫ U ◁ ε (Center.forget C ⋙ toKaroubi C) := by
  have key : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e = 𝟙 _ →
      (e ⊗ₘ U.p) ≫ (𝟙_ C ◁ U.p) ≫ (λ_ U.X).hom ≫ (ρ_ U.X).inv =
        (((𝟙_ C ◁ U.p) ≫ (λ_ U.X).hom) ≫ U.p ≫ (ρ_ U.X).inv) ≫ (U.p ⊗ₘ e) := by
    rintro _ rfl
    simp
  exact Hom.ext (key _ forget_toKaroubi_ε_f)

/-- The half-braidings of `centerObj` are compatible with the tensor product: at `T ⊗ T'` they are
the half-braiding of the tensor product of the two central objects of the Karoubi envelope. -/
private theorem centerObj_μ (T T' : Center C) (U : Karoubi C) :
    μ (Center.forget C ⋙ toKaroubi C) T T' ▷ U ≫ ((centerObj (T ⊗ T')).2.β U).hom =
      ((α_ ((toKaroubi C).obj T.1) ((toKaroubi C).obj T'.1) U).hom ≫
        (toKaroubi C).obj T.1 ◁ ((centerObj T').2.β U).hom ≫
          (α_ ((toKaroubi C).obj T.1) U ((toKaroubi C).obj T'.1)).inv ≫
            ((centerObj T).2.β U).hom ▷ (toKaroubi C).obj T'.1 ≫
              (α_ U ((toKaroubi C).obj T.1) ((toKaroubi C).obj T'.1)).hom) ≫
        U ◁ μ (Center.forget C ⋙ toKaroubi C) T T' := by
  have key : ∀ e : T.1 ⊗ T'.1 ⟶ T.1 ⊗ T'.1, e = 𝟙 _ →
      (e ⊗ₘ U.p) ≫ ((T.1 ⊗ T'.1) ◁ U.p) ≫
        ((α_ T.1 T'.1 U.X).hom ≫ T.1 ◁ (T'.2.β U.X).hom ≫ (α_ T.1 U.X T'.1).inv ≫
          (T.2.β U.X).hom ▷ T'.1 ≫ (α_ U.X T.1 T'.1).hom) =
      ((((𝟙 T.1 ⊗ₘ 𝟙 T'.1) ⊗ₘ U.p) ≫ (α_ T.1 T'.1 U.X).hom) ≫
        (𝟙 T.1 ⊗ₘ ((T'.1 ◁ U.p) ≫ (T'.2.β U.X).hom)) ≫
          ((𝟙 T.1 ⊗ₘ (U.p ⊗ₘ 𝟙 T'.1)) ≫ (α_ T.1 U.X T'.1).inv) ≫
            (((T.1 ◁ U.p) ≫ (T.2.β U.X).hom) ⊗ₘ 𝟙 T'.1) ≫
              (((U.p ⊗ₘ 𝟙 T.1) ⊗ₘ 𝟙 T'.1) ≫ (α_ U.X T.1 T'.1).hom)) ≫
        (U.p ⊗ₘ e) := by
    rintro _ rfl
    have h1 : T.1 ◁ T'.1 ◁ U.p ≫ T.1 ◁ T'.1 ◁ U.p = T.1 ◁ T'.1 ◁ U.p := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, idem]
    have h2 : T.1 ◁ U.p ▷ T'.1 ≫ T.1 ◁ U.p ▷ T'.1 = T.1 ◁ U.p ▷ T'.1 := by
      rw [← whiskerLeft_comp, ← comp_whiskerRight, idem]
    have h3 : U.p ▷ T.1 ▷ T'.1 ≫ U.p ▷ T.1 ▷ T'.1 = U.p ▷ T.1 ▷ T'.1 := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, idem]
    have hβ' : T.1 ◁ (T'.2.β U.X).hom ≫ T.1 ◁ U.p ▷ T'.1 =
        T.1 ◁ T'.1 ◁ U.p ≫ T.1 ◁ (T'.2.β U.X).hom := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, HalfBraiding.naturality]
    have hβ : (T.2.β U.X).hom ▷ T'.1 ≫ U.p ▷ T.1 ▷ T'.1 =
        (T.1 ◁ U.p) ▷ T'.1 ≫ (T.2.β U.X).hom ▷ T'.1 := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, HalfBraiding.naturality]
    simp only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.assoc,
      tensor_whiskerLeft, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, whiskerRight_tensor, whisker_assoc,
      reassoc_of% h1, reassoc_of% h3, reassoc_of% h2]
    rw [reassoc_of% hβ, ← associator_inv_naturality_middle_assoc, reassoc_of% h2,
      reassoc_of% hβ', reassoc_of% h1]
  exact Hom.ext (key _ (forget_toKaroubi_μ_f T T'))

/-- The functor from the centre of `C` to the centre of its Karoubi envelope is monoidal, with
identity structure morphisms. -/
noncomputable instance centerFunctorMonoidal : (centerFunctor C).Monoidal :=
  Center.liftFunctorMonoidal _ _ _ centerObj_ε centerObj_μ

/-- The functor from the centre of `C` to the centre of its Karoubi envelope is braided. -/
noncomputable instance centerFunctorBraided : (centerFunctor C).Braided :=
  Center.liftFunctorBraided _ _ _ centerObj_ε centerObj_μ (fun T T' => by
    have key : ∀ e : T.1 ⊗ T'.1 ⟶ T.1 ⊗ T'.1, e = 𝟙 _ →
        ∀ e' : T'.1 ⊗ T.1 ⟶ T'.1 ⊗ T.1, e' = 𝟙 _ →
          e ≫ (T.2.β T'.1).hom = ((T.1 ◁ 𝟙 T'.1) ≫ (T.2.β T'.1).hom) ≫ e' := by
      rintro _ rfl _ rfl
      simp
    exact Hom.ext (key _ (forget_toKaroubi_μ_f T T') _ (forget_toKaroubi_μ_f T' T)))

/-- The functor from the centre of `C` to the centre of its Karoubi envelope is faithful. -/
instance centerFunctor_faithful : (centerFunctor C).Faithful :=
  haveI : (Center.forget C).Faithful := ⟨fun h => Center.ext _ _ h⟩
  Center.liftFunctor_faithful _ _ _

/-- A morphism of `C` that commutes with two half-braidings at the image of `U` in the Karoubi
envelope, whose idempotent is an identity, commutes with them at `U`. -/
private theorem comm_of_toKaroubi {T T' : Center C} (g : T.1 ⟶ T'.1) (U : C)
    (h : (g ⊗ₘ 𝟙 U) ≫ (T'.1 ◁ 𝟙 U) ≫ (T'.2.β U).hom =
      ((T.1 ◁ 𝟙 U) ≫ (T.2.β U).hom) ≫ (𝟙 U ⊗ₘ g)) :
    g ▷ U ≫ (T'.2.β U).hom = (T.2.β U).hom ≫ U ◁ g := by
  simpa using h

/-- The functor from the centre of `C` to the centre of its Karoubi envelope is full: a
morphism that commutes with the half-braidings at all retracts commutes with them at all
objects of `C`. -/
instance centerFunctor_full : (centerFunctor C).Full :=
  Center.liftFunctor_full _ _ _ (fun g hg =>
    ⟨⟨g.f, fun U => comm_of_toKaroubi g.f U (congrArg Hom.f (hg ((toKaroubi C).obj U)))⟩,
      Hom.ext rfl⟩)

end CategoryTheory.Idempotents.Karoubi
