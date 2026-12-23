/-
The centralizer of a rigid monoidal category and the structure maps of its central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.CenterAction
import Canon.CategoryTheory.Monad.CentralHopfMonad.Functor
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The central Hopf monad

Let `C` be a monoidal category in which every object `X` has a left dual `∨X` in the sense of
Bruguières and Virelizier (evaluation `∨X ⊗ X ⟶ 𝟙`), which is Mathlib's right dual `Xᘁ`.

Centralizers themselves are in `Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer`, and
their endofunctors `V ↦ Z(V)` in `Canon.CategoryTheory.Monad.CentralHopfMonad.Functor`.

## Main definitions

* `CategoryTheory.Centralizer.Structure`: the maps `μ`, `η`, `Z₂`, `Z₀` of the central Hopf monad,
  with the equations that characterise them through the universal dinatural transformations.

The canonical R-matrix is in `Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix`, and the
action `Z(M) ⟶ M` of a half-braiding on `M` in
`Canon.CategoryTheory.Monad.CentralHopfMonad.CenterAction`.

The monad and the opmonoidal structure that these maps form are `Centralizer.Structure.toMonad`
and `Centralizer.Structure.oplaxMonoidal` of `Canon.CategoryTheory.Monad.CentralHopfMonad.Monad`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Limits Opposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Centralizer

variable (Z : Centralizer C)

/-- The structure maps `(μ, η, Z₂, Z₀)` of the **central Hopf monad** (the double of the identity
Hopf monad) on the endofunctor `Z` of a centralizer: they are characterised on the legs by
`μ_V i^{ZV}_Y (∨Y ⊗ i^V_X ⊗ Y) = i^V_{X⊗Y} (φ_{X,Y} ⊗ V ⊗ X ⊗ Y)`, `η_V = i^V_𝟙`,
`Z₂(V,W) i^{V⊗W}_X = (i^V_X ⊗ i^W_X)(∨X ⊗ V ⊗ coev_X ⊗ W ⊗ X)` and `Z₀ i^𝟙_X = ev_X`.

See more: shimizu-non-degeneracy-conditions p.8
See more: bruguieres-virelizier-quantum-double-hopf p.28
Convention: the four maps are fixed by their equations on the legs, for any left duals and any coends, `φ_{X,Y}`, `∨𝟙 ≅ 𝟙` being the canonical comparisons of duals; exactly one exists (`Centralizer.uniqueStructure`), and the laws of a monad and of an opmonoidal functor follow, so they are not fields. -/
structure Structure where
  /-- The multiplication. -/
  μ : Z.functor ⋙ Z.functor ⟶ Z.functor
  /-- The unit. -/
  η : 𝟭 C ⟶ Z.functor
  /-- The comultiplication `Z₂`. -/
  δ : ∀ V W : C, Z.functor.obj (V ⊗ W) ⟶ Z.functor.obj V ⊗ Z.functor.obj W
  /-- The counit `Z₀`. -/
  ε : Z.functor.obj (𝟙_ C) ⟶ 𝟙_ C
  /-- Naturality of `Z₂`. -/
  δ_natural : ∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
    Z.functor.map (f ⊗ₘ g) ≫ δ V' W' = δ V W ≫ (Z.functor.map f ⊗ₘ Z.functor.map g)
  /-- The multiplication on the legs. -/
  ι_μ : ∀ V X Y : C,
    (Yᘁ ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.functor.obj V) Y ≫ μ.app V =
      𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ Z.ι V (X ⊗ Y)
  /-- The unit is the leg at the unit object. -/
  η_eq : ∀ V : C,
    η.app V = (ρ_ V).inv ≫ ((λ_ V).inv ≫ (rightDualUnitIso C).inv ▷ V) ▷ 𝟙_ C ≫ Z.ι V (𝟙_ C)
  /-- The comultiplication on the legs. -/
  ι_δ : ∀ V W X : C,
    Z.ι (V ⊗ W) X ≫ δ V W =
      𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ V) ◁ η_ X Xᘁ ▷ (W ⊗ X) ⊗≫ (Z.ι V X ⊗ₘ Z.ι W X)
  /-- The counit on the legs is the evaluation. -/
  ι_ε : ∀ X : C, Z.ι (𝟙_ C) X ≫ ε = (ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X Xᘁ

end Centralizer

namespace Monad

/-- The lift to modules of a functor `U : D ⥤ C` along the forgetful functor, given by actions
`T(U d) ⟶ U d` natural in `d`.

See more: standard textbooks -/
@[simps]
def liftToAlgebra {C : Type u} [Category.{v} C] {D : Type*} [Category D] (T : Monad C) (U : D ⥤ C)
    (r : U ⋙ T.toFunctor ⟶ U) (hu : ∀ d, T.η.app (U.obj d) ≫ r.app d = 𝟙 _)
    (ha : ∀ d, T.μ.app (U.obj d) ≫ r.app d = T.map (r.app d) ≫ r.app d) : D ⥤ T.Algebra where
  obj d := ⟨U.obj d, r.app d, hu d, ha d⟩
  map f := { f := U.map f, h := r.naturality f }
  map_id d := by ext; simp
  map_comp f g := by ext; simp

end Monad

namespace MonoidalOpposite

/-- The lift of a functor `U : D ⥤ C` to the centre formed by right half-braidings
`Y ⊗ U d ⟶ U d ⊗ Y`, which is `(Center Cᴹᵒᵖ)ᴹᵒᵖ`, given by such half-braidings with which the
morphisms `U f` commute.

See more: bruguieres-virelizier-quantum-double-hopf p.7 -/
def liftToRightCenter {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type*} [Category D]
    (U : D ⥤ C) (β : ∀ d, HalfBraiding ((U ⋙ mopFunctor C).obj d))
    (hβ : ∀ {d d' : D} (f : d ⟶ d') (Y : Cᴹᵒᵖ),
      (U ⋙ mopFunctor C).map f ▷ Y ≫ ((β d').β Y).hom =
        ((β d).β Y).hom ≫ Y ◁ (U ⋙ mopFunctor C).map f) :
    D ⥤ (Center Cᴹᵒᵖ)ᴹᵒᵖ where
  obj d := mop ⟨(U ⋙ mopFunctor C).obj d, β d⟩
  map f := Quiver.Hom.mop { f := (U ⋙ mopFunctor C).map f, comm := hβ f }
  map_id d := Quiver.Hom.unmop_inj (Center.ext _ _ ((U ⋙ mopFunctor C).map_id d))
  map_comp f g := Quiver.Hom.unmop_inj (Center.ext _ _ ((U ⋙ mopFunctor C).map_comp f g))

end MonoidalOpposite

end CategoryTheory
