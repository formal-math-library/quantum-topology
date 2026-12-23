import Canon.CategoryTheory.Monoidal.TensorFunctorMorphism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Action.Monoidal

/-!
# Tests of morphisms of tensor functors

* the two conditions of the definition in the form of the source, for strong monoidal functors:
  compatibility with the tensor structure maps and with the unit maps;
* for strong monoidal functors, the component at the unit object is an isomorphism;
* identities and composites are morphisms of tensor functors, and so is the inverse of a
  morphism of tensor functors whose components are all invertible;
* examples: the unitor `𝟭 C ⋙ G ≅ G` of a tensor functor, and whiskering with a tensor functor;
* example: on the forgetful functor from the objects of a monoidal category `V` with an action of
  a monoid `G` to `V`, each `g : G` acts by a morphism of tensor functors, `X ↦ ρ_X(g)`; for
  `G`-sets it is the identity transformation only for `g = 1`;
* on the identity functor of the category of `ℚ`-vector spaces, multiplication by a scalar `c`
  is a morphism of tensor functors exactly when `c = 1`; in particular multiplication by `2` is
  a natural transformation that is not one, and it violates each of the two conditions.
-/

namespace CategoryTheory.NatTrans.IsTensorFunctorMorphism

universe v₁ v₂ v₃ u₁ u₂ u₃

open MonoidalCategory Functor.LaxMonoidal

open scoped TensorProduct

section Conditions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Property. For tensor functors `G`, `H` with structure maps `μ` and unit maps `ε`, a natural
transformation `h : G ⟶ H` is a morphism of tensor functors exactly when the two composites
`G X ⊗ G Y ⟶ H (X ⊗ Y)` agree for all `X`, `Y`, and `ε G ≫ h (𝟙_ C) = ε H`. -/
theorem iff_tensor_and_unit {G H : C ⥤ D} [G.Monoidal] [H.Monoidal] (h : G ⟶ H) :
    IsTensorFunctorMorphism h ↔
      (∀ X Y : C, μ G X Y ≫ h.app (X ⊗ Y) = (h.app X ⊗ₘ h.app Y) ≫ μ H X Y) ∧
        ε G ≫ h.app (𝟙_ C) = ε H :=
  ⟨fun hh => ⟨fun X Y => hh.tensor X Y, hh.unit⟩, fun hh => ⟨hh.2, hh.1⟩⟩

/-- Property. The component at the unit object of a morphism of tensor functors between strong
monoidal functors is an isomorphism. -/
theorem isIso_app_unit {G H : C ⥤ D} [G.Monoidal] [H.Monoidal] (h : G ⟶ H)
    (hh : IsTensorFunctorMorphism h) : IsIso (h.app (𝟙_ C)) := by
  have e : h.app (𝟙_ C) = Functor.OplaxMonoidal.η G ≫ ε H := by
    rw [← hh.unit, Functor.Monoidal.η_ε_assoc]
  rw [e]
  infer_instance

/-- Property. The identity transformation of a tensor functor is a morphism of tensor
functors. -/
theorem id (G : C ⥤ D) [G.LaxMonoidal] : IsTensorFunctorMorphism (𝟙 G) :=
  NatTrans.IsMonoidal.id

/-- Property. Morphisms of tensor functors compose. -/
theorem comp {G H K : C ⥤ D} [G.LaxMonoidal] [H.LaxMonoidal] [K.LaxMonoidal] (h : G ⟶ H)
    (k : H ⟶ K) (hh : IsTensorFunctorMorphism h) (hk : IsTensorFunctorMorphism k) :
    IsTensorFunctorMorphism (h ≫ k) :=
  have : NatTrans.IsMonoidal h := hh
  have : NatTrans.IsMonoidal k := hk
  NatTrans.IsMonoidal.comp h k

/-- Property. A morphism of tensor functors all of whose components are invertible is
invertible, and its inverse is a morphism of tensor functors. -/
theorem inv_of_isIso_app {G H : C ⥤ D} [G.LaxMonoidal] [H.LaxMonoidal] (h : G ⟶ H)
    [∀ X, IsIso (h.app X)] (hh : IsTensorFunctorMorphism h) :
    ∃ k : H ⟶ G, h ≫ k = 𝟙 G ∧ k ≫ h = 𝟙 H ∧ IsTensorFunctorMorphism k := by
  have : IsIso h := NatIso.isIso_of_isIso_app h
  have : NatTrans.IsMonoidal (asIso h).hom := hh
  exact ⟨(asIso h).inv, (asIso h).hom_inv_id, (asIso h).inv_hom_id, inferInstance⟩

/-- Example. For a tensor functor `G`, the unitor `𝟭 C ⋙ G ⟶ G` is a morphism of tensor
functors. -/
theorem leftUnitor_hom (G : C ⥤ D) [G.LaxMonoidal] :
    IsTensorFunctorMorphism G.leftUnitor.hom :=
  inferInstanceAs (NatTrans.IsMonoidal G.leftUnitor.hom)

/-- Property. Whiskering a morphism of tensor functors `h : G ⟶ H` with a tensor functor `K`
gives a morphism of tensor functors `G ⋙ K ⟶ H ⋙ K`. -/
theorem whiskerRight {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] {G H : C ⥤ D}
    [G.LaxMonoidal] [H.LaxMonoidal] (h : G ⟶ H) (hh : IsTensorFunctorMorphism h) (K : D ⥤ E)
    [K.LaxMonoidal] : IsTensorFunctorMorphism (Functor.whiskerRight h K) :=
  have : NatTrans.IsMonoidal h := hh
  NatTrans.IsMonoidal.whiskerRight h

end Conditions

section FibreFunctor

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] (G : Type u₂) [Monoid G]

/-- The action of the element `g` on the object underlying each object of `V` with an action of
`G`, as a natural transformation of the forgetful functor to `V`. -/
def actionOf (g : G) : Action.forget V G ⟶ Action.forget V G where
  app X := X.ρ g
  naturality _ _ f := (f.comm g).symm

/-- Example. Each element `g` of `G` acts on the forgetful functor from the objects of `V` with
an action of `G` by a morphism of tensor functors: `g` acts on `X ⊗ Y` by `ρ_X(g) ⊗ ρ_Y(g)` and
on the unit object by the identity. -/
theorem actionOf_isTensorFunctorMorphism (g : G) : IsTensorFunctorMorphism (actionOf V G g) where
  unit := by
    simp only [actionOf, Action.forget_ε]
    exact Category.id_comp _
  tensor X Y := by
    simp only [actionOf, Action.forget_μ]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Value. For `G`-sets, the action of `g` is the identity transformation of the forgetful
functor exactly when `g = 1`: already on `G` itself, with `G` acting by left multiplication, it
moves `1` to `g`. -/
theorem actionOf_eq_id_iff (G : Type u₁) [Monoid G] (g : G) :
    actionOf (Type u₁) G g = 𝟙 _ ↔ g = 1 := by
  constructor
  · intro h
    have h1 : g * 1 = 1 := congrFun (congrArg (fun η => η.app (Action.leftRegular G)) h) (1 : G)
    exact (mul_one g).symm.trans h1
  · rintro rfl
    ext X x
    simp only [actionOf, map_one]
    rfl

end FibreFunctor

section Scalar

/-- Multiplication by the scalar `c` on every `ℚ`-vector space, as a natural transformation of
the identity functor. -/
def scalar (c : ℚ) : 𝟭 (ModuleCat.{0} ℚ) ⟶ 𝟭 (ModuleCat.{0} ℚ) where
  app X := c • 𝟙 X
  naturality := by intros; simp

/-- Value. Multiplication by `c` is a morphism of tensor functors from the identity functor of
`ℚ`-vector spaces to itself exactly when `c = 1`. -/
theorem scalar_iff (c : ℚ) : IsTensorFunctorMorphism (scalar c) ↔ c = 1 := by
  constructor
  · intro h
    have h1 := h.unit
    simp only [scalar, Functor.id_obj, id_ε, Category.id_comp] at h1
    have h2 := congrArg (fun f => f.hom (1 : ℚ)) h1
    simpa using h2
  · rintro rfl
    have : scalar 1 = 𝟙 _ := by ext X; simp [scalar]
    rw [this]
    exact NatTrans.IsMonoidal.id

/-- Non-example. Multiplication by `2` is a natural transformation of the identity functor of
`ℚ`-vector spaces that is not a morphism of tensor functors. -/
theorem not_scalar_two : ¬ IsTensorFunctorMorphism (scalar 2) := fun h => by
  have := (scalar_iff 2).1 h
  norm_num at this

/-- Non-example. Multiplication by `2` violates the compatibility with the unit maps. -/
theorem scalar_two_unit_ne :
    ε (𝟭 (ModuleCat.{0} ℚ)) ≫ (scalar 2).app (𝟙_ (ModuleCat.{0} ℚ)) ≠ ε (𝟭 (ModuleCat.{0} ℚ)) := by
  intro h1
  simp only [scalar, Functor.id_obj, id_ε, Category.id_comp] at h1
  have h2 : (2 : ℚ) • (1 : ℚ) = 1 := congrArg (fun f => f.hom (1 : ℚ)) h1
  norm_num at h2

/-- Non-example. Multiplication by `2` violates the compatibility with the tensor structure
maps, at the pair of objects `(ℚ, ℚ)`. -/
theorem scalar_two_tensor_ne :
    μ (𝟭 (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _) ≫ (scalar 2).app (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ _) ≠
      ((scalar 2).app (𝟙_ _) ⊗ₘ (scalar 2).app (𝟙_ _)) ≫ μ (𝟭 (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _) := by
  intro h1
  simp only [scalar, Functor.id_obj, id_μ, Category.id_comp, Category.comp_id] at h1
  have h2 := congrArg (fun f => (TensorProduct.lid ℚ ℚ) (f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h1
  simp at h2

end Scalar

end CategoryTheory.NatTrans.IsTensorFunctorMorphism
