/-
The endofunctor of a centralizer.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer

/-!
# The functor of a centralizer

* `CategoryTheory.Centralizer.functor`: the endofunctor `V ↦ Z(V)`, which on morphisms is
  determined by the universal dinatural transformations.
-/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z : Centralizer C)

/-- Two morphisms out of a coend that agree on every leg are equal. -/
theorem hom_ext {V W : C} {f g : (Z.cowedge V).pt ⟶ W}
    (h : ∀ X, Z.ι V X ≫ f = Z.ι V X ≫ g) : f = g :=
  Cowedge.IsColimit.hom_ext (Z.isColimit V) h

/-- The functorial action on a morphism. -/
noncomputable def map {V W : C} (f : V ⟶ W) : (Z.cowedge V).pt ⟶ (Z.cowedge W).pt :=
  Cowedge.IsColimit.desc (Z.isColimit V) (fun X => (Xᘁ ◁ f) ▷ X ≫ Z.ι W X) fun X Y g => by
    have h := Cowedge.condition (Z.cowedge W) g
    dsimp at h ⊢
    rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc, h,
      whisker_exchange_assoc]

/-- The action on a morphism, on the legs. -/
@[reassoc]
theorem ι_map {V W : C} (f : V ⟶ W) (X : C) :
    Z.ι V X ≫ Z.map f = (Xᘁ ◁ f) ▷ X ≫ Z.ι W X :=
  Cowedge.IsColimit.π_desc _ _ _ _

/-- The action on an identity morphism. -/
@[simp]
theorem map_id (V : C) : Z.map (𝟙 V) = 𝟙 _ :=
  Z.hom_ext fun X => by simp [ι_map]

/-- The endofunctor `V ↦ Z(V)` of a centralizer, with
`Z(f) i^V_X = i^W_X (∨X ⊗ f ⊗ X)`.

See more: bruguieres-virelizier-quantum-double-hopf p.32 -/
@[simps, reducible]
noncomputable def functor : C ⥤ C where
  obj V := (Z.cowedge V).pt
  map f := Z.map f
  map_id V := Z.map_id V
  map_comp f g := Z.hom_ext fun X => by simp [ι_map, ι_map_assoc]

end CategoryTheory.Centralizer
