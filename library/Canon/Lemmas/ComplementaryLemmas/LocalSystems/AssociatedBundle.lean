/-
The vector bundles associated with a principal bundle with discrete structure group.
-/
import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Associated bundles of a locally constant principal bundle

Let `X` be a groupoid, or any category, read as a space through its points and paths.  A principal
`G`-bundle on `X` with locally constant transition functions is a functor `π` from `X` to the
one-object groupoid of `G`.  It turns every representation `V` of `G` into the local system `V_π` on
`X` whose fibres are `V` and whose transport along a path `f` is the action of `π f`.

## Main results

* `ComplementaryLemmas.associatedBundle`: the functor `V ↦ V_π`.  It is a symmetric tensor functor, additive,
  linear and exact, and faithful as soon as `X` has a point.
* `ComplementaryLemmas.associatedTorsor`: so it is a torsor in the sense of Tannakian categories.
-/

universe u v w v₁ u₁

open CategoryTheory MonoidalCategory Limits

namespace ComplementaryLemmas

variable {C : Type u₁} [Category.{v₁} C] {G : Type u} [Group G] {X : Type v} [Category.{w} X]

variable (C) in
/-- The local system `V_π` on `X` associated with the representation `V` of `G` and the principal
`G`-bundle `π : X ⥤ SingleObj G`, as a functor of `V`: all its fibres are `V`, and the transport
along `f` is the action of `π f`. -/
def associatedBundle (π : X ⥤ SingleObj G) : Action C G ⥤ X ⥤ C :=
  (Action.functorCategoryEquivalence C G).functor ⋙ (Functor.whiskeringLeft _ _ _).obj π

variable (π : X ⥤ SingleObj G)

@[simp]
theorem associatedBundle_obj_obj (V : Action C G) (x : X) :
    ((associatedBundle C π).obj V).obj x = V.V :=
  rfl

@[simp]
theorem associatedBundle_obj_map (V : Action C G) {x y : X} (f : x ⟶ y) :
    ((associatedBundle C π).obj V).map f = V.ρ (π.map f) :=
  rfl

@[simp]
theorem associatedBundle_map_app {V W : Action C G} (f : V ⟶ W) (x : X) :
    ((associatedBundle C π).map f).app x = f.hom :=
  rfl

/-- `V_π ⊗ W_π = (V ⊗ W)_π`, and the unit representation gives the constant local system. -/
instance [MonoidalCategory C] : (associatedBundle C π).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents (fun _ => Iso.refl (𝟙_ C)) fun _ => rfl
      μIso := fun V W => NatIso.ofComponents (fun _ => Iso.refl (V.V ⊗ W.V)) fun f =>
        (Category.comp_id (V.ρ (π.map f) ⊗ₘ W.ρ (π.map f))).trans (Category.id_comp _).symm
      μIso_hom_natural_left := fun f _ => by
        ext
        exact (Category.comp_id (f.hom ▷ _)).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ f => by
        ext
        exact (Category.comp_id (_ ◁ f.hom)).trans (Category.id_comp _).symm
      associativity := fun U V W => by
        ext
        change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ U V W).hom.hom = (α_ U.V V.V W.V).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        rw [Action.associator_hom_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.id_comp, Category.id_comp, Category.comp_id]
      left_unitality := fun V => by
        ext
        change (λ_ V.V).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ V).hom.hom
        rw [Action.leftUnitor_hom_hom, id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun V => by
        ext
        change (ρ_ V.V).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ V).hom.hom
        rw [Action.rightUnitor_hom_hom, whiskerLeft_id, Category.id_comp, Category.id_comp] }

/-- `V ↦ V_π` respects the swap of tensor factors. -/
instance [MonoidalCategory C] [BraidedCategory C] : (associatedBundle C π).Braided where
  braided V W := by
    ext
    exact (Category.id_comp (β_ V.V W.V).hom).trans (Category.comp_id _).symm

/-- `V ↦ V_π` is additive. -/
instance [Preadditive C] : (associatedBundle C π).Additive where

/-- `V ↦ V_π` is linear. -/
instance {k : Type*} [Semiring k] [Preadditive C] [Linear k C] :
    (associatedBundle C π).Linear k where

/-- `V ↦ V_π` is left exact. -/
instance [HasFiniteLimits C] : PreservesFiniteLimits (associatedBundle C π) :=
  comp_preservesFiniteLimits _ _

/-- `V ↦ V_π` is right exact. -/
instance [HasFiniteColimits C] : PreservesFiniteColimits (associatedBundle C π) :=
  comp_preservesFiniteColimits _ _

/-- `V ↦ V_π` is faithful if `X` has a point. -/
instance [Nonempty X] : (associatedBundle C π).Faithful where
  map_injective {_ _ _ _} h := by
    ext
    exact congrArg (fun α => α.app (Classical.arbitrary X)) h

variable (k : Type u) [Field k]

/-- The principal bundle `π` as a torsor in Tannakian form: the exact, faithful, linear, symmetric
tensor functor `V ↦ V_π` from the representations of `G` to the local systems on `X`. -/
def associatedTorsor [Nonempty X] :
    TannakianTorsor k (Action (ModuleCat.{u} k) G) (X ⥤ ModuleCat.{u} k) where
  toFunctor := associatedBundle (ModuleCat.{u} k) π

end ComplementaryLemmas
