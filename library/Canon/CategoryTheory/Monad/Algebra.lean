import Canon.CategoryTheory.Basic
import Mathlib.CategoryTheory.Monad.Algebra

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Monad

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A `T`-functor (May's C-functor) with values in `D`: a functor `F : C ⥤ D` with a right action
`act : F ∘ T ⟶ F` of the monad `T`, unital (`act ∘ F η = 𝟙`) and associative
(`act ∘ F μ = act ∘ act T`).
See more: May, The Geometry of Iterated Loop Spaces, §9, Definition 9.4.
Catalogue: ht-def-c-functor. -/
structure RightModule (T : Monad C) (D : Type u₂) [Category.{v₂} D] where
  /-- The underlying functor. -/
  F : C ⥤ D
  /-- The right action of the monad on the functor. -/
  act : (T : C ⥤ C) ⋙ F ⟶ F
  /-- The unit law of the action. -/
  unit : ∀ X : C, F.map (T.η.app X) ≫ act.app X = 𝟙 (F.obj X) := by cat_disch
  /-- The associativity law of the action. -/
  assoc : ∀ X : C, F.map (T.μ.app X) ≫ act.app X =
    act.app ((T : C ⥤ C).obj X) ≫ act.app X := by cat_disch

attribute [reassoc (attr := simp)] RightModule.unit
attribute [reassoc] RightModule.assoc

namespace RightModule

variable {T : Monad C}

/-- A morphism of `T`-functors: a natural transformation `τ : F ⟶ F'` commuting with the actions,
`τ ∘ act = act' ∘ τ T`.
See more: May, The Geometry of Iterated Loop Spaces, §9, Definition 9.4.
Catalogue: ht-def-morphism-of-c-functors. -/
@[ext]
structure Hom (M N : RightModule T D) where
  /-- The underlying natural transformation. -/
  τ : M.F ⟶ N.F
  /-- Compatibility with the actions. -/
  comm : ∀ X : C, M.act.app X ≫ τ.app X = τ.app ((T : C ⥤ C).obj X) ≫ N.act.app X := by
    cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- The category of `T`-functors with values in `D` and their morphisms.
See more: May, The Geometry of Iterated Loop Spaces, §9, Definition 9.4.
Catalogue: ht-def-morphism-of-c-functors. -/
instance category : Category (RightModule T D) where
  Hom := Hom
  id M := { τ := 𝟙 M.F }
  comp f g := { τ := f.τ ≫ g.τ }
  id_comp f := Hom.ext (Category.id_comp f.τ)
  comp_id f := Hom.ext (Category.comp_id f.τ)
  assoc f g h := Hom.ext (Category.assoc f.τ g.τ h.τ)

/-- The identity morphism of a `T`-functor has the identity natural transformation underneath.
See more: May, The Geometry of Iterated Loop Spaces, §9, Definition 9.4.
Catalogue: ht-def-morphism-of-c-functors. -/
@[simp] lemma id_τ (M : RightModule T D) : Hom.τ (𝟙 M) = 𝟙 M.F := rfl

/-- Composition of morphisms of `T`-functors is vertical composition underneath.
See more: May, The Geometry of Iterated Loop Spaces, §9, Definition 9.4.
Catalogue: ht-def-morphism-of-c-functors. -/
@[simp] lemma comp_τ {M N P : RightModule T D} (f : M ⟶ N) (g : N ⟶ P) :
    Hom.τ (f ≫ g) = f.τ ≫ g.τ := rfl

/-- Restriction along a morphism of monads `α : T ⟶ T'`: a `T'`-functor `(F, λ)` becomes the
`T`-functor `α^*(F, λ) = (F, λ ∘ F α)`.
See more: May, The Geometry of Iterated Loop Spaces, §9, Examples 9.5(ii).
Catalogue: ht-con-restriction-of-algebras-and-functors-along-a-morphism-of-mon. -/
@[simps]
def restrict {T T' : Monad C} (α : T ⟶ T') (M : RightModule T' D) : RightModule T D where
  F := M.F
  act := Functor.whiskerRight α.toNatTrans M.F ≫ M.act
  unit X := by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app]
    rw [← M.F.map_comp_assoc, α.app_η, M.unit]
  assoc X := by
    have hn := M.act.naturality (α.app X)
    have hα := α.naturality (α.app X)
    simp only [Functor.comp_map] at hn hα
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc]
    rw [← M.F.map_comp_assoc, α.app_μ, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, M.assoc, ← reassoc_of% hn, ← M.F.map_comp_assoc, ← M.F.map_comp_assoc, hα]

/-- Restriction along `α : T ⟶ T'` as a functor from `T'`-functors to `T`-functors, the identity on
underlying natural transformations.
See more: May, The Geometry of Iterated Loop Spaces, §9, Examples 9.5(ii).
Catalogue: ht-con-restriction-of-algebras-and-functors-along-a-morphism-of-mon. -/
@[simps]
def restrictFunctor {T T' : Monad C} (α : T ⟶ T') : RightModule T' D ⥤ RightModule T D where
  obj := restrict α
  map {M N} f :=
    { τ := f.τ
      comm X := by
        have hn := f.τ.naturality (α.app X)
        change (M.F.map (α.app X) ≫ M.act.app X) ≫ f.τ.app X =
          f.τ.app ((T : C ⥤ C).obj X) ≫ N.F.map (α.app X) ≫ N.act.app X
        rw [Category.assoc, f.comm, reassoc_of% hn] }

end RightModule

/-- A left `T`-functor (MacLane's symmetric C-functor) from `M`: a functor `E : M ⥤ C` with
`ξ : T E ⟶ E`, unital (`ξ ∘ η_E = 1`) and associative (`ξ ∘ μ_E = ξ ∘ T ξ`); equivalently a lift of
`E` through the forgetful functor from `T`-algebras.
See more: May, The geometry of iterated loop spaces, §9, Remark 9.12.
Catalogue: ht-def-left-c-functor-maclane-s-symmetric-reformulation. -/
structure LeftModule (T : Monad C) (M : Type u₂) [Category.{v₂} M] where
  /-- The underlying functor. -/
  E : M ⥤ C
  /-- The left action `ξ : T E ⟶ E`. -/
  act : E ⋙ (T : C ⥤ C) ⟶ E
  /-- The unit law `ξ ∘ η_E = 1`. -/
  unit : ∀ Y : M, T.η.app (E.obj Y) ≫ act.app Y = 𝟙 (E.obj Y)
  /-- The associativity law `ξ ∘ μ_E = ξ ∘ T ξ`. -/
  assoc : ∀ Y : M, T.μ.app (E.obj Y) ≫ act.app Y = T.map (act.app Y) ≫ act.app Y

/-- A monad `(T, μ)` is a `T`-functor with values in `C`, acting on itself by its multiplication.
See more: May, The Geometry of Iterated Loop Spaces, §9, Examples 9.5(i).
Catalogue: ht-ex-a-monad-is-itself-a-c-functor-over-itself. -/
@[simps]
def toRightModule (T : Monad C) : RightModule T C where
  F := T
  act := T.μ
  unit := T.right_unit
  assoc := T.assoc

end Monad

end CategoryTheory
