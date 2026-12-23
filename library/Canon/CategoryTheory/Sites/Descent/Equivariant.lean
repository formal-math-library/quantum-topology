import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

open Opposite MonoidalCategory CartesianMonoidalCategory LocallyDiscreteOpToCat
open scoped MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) (K : C) [GrpObj K] (X : C) [ModObj K X]

/-- A `K`-equivariant object of the prestack `F` on `X`, for a group object `K` acting on `X`: an
object `obj` over `X` and, for every test object `Y`, every `g : Y ⟶ K` and `x₁, x₂ : Y ⟶ X` with
`g • x₁ = x₂`, a lifting `x₁^* obj ⟶ x₂^* obj` of the action of `g`; compatible with pullback,
trivial at `g = 1` and multiplicative (hence invertible). With `Y = Spec A × X` this is the rule
`g ∈ K(A) ↦ (O_{Spec A} ⊠ F ≅ g^*(O_{Spec A} ⊠ F))` (not proved here).
See more: beilinson-drinfeld-hitchin, §7.11.12.
Catalogue: rt-def-group-action-complex. -/
structure EquivariantObject where
  /-- The underlying object over `X`. -/
  obj : F.obj (.mk (op X))
  /-- The lifting of the action of `g`. -/
  hom ⦃Y : C⦄ (g : Y ⟶ K) (x₁ x₂ : Y ⟶ X) (h : g • x₁ = x₂) :
    (F.map x₁.op.toLoc).toFunctor.obj obj ⟶ (F.map x₂.op.toLoc).toFunctor.obj obj
  pullHom_hom ⦃Y' Y : C⦄ (u : Y' ⟶ Y) (g : Y ⟶ K) (x₁ x₂ : Y ⟶ X) (h : g • x₁ = x₂)
    (g' : Y' ⟶ K) (y₁ y₂ : Y' ⟶ X) (hg : u ≫ g = g') (h₁ : u ≫ x₁ = y₁) (h₂ : u ≫ x₂ = y₂)
    (h' : g' • y₁ = y₂) : pullHom (hom g x₁ x₂ h) u y₁ y₂ h₁ h₂ = hom g' y₁ y₂ h'
  hom_one ⦃Y : C⦄ (x : Y ⟶ X) (h : (1 : Y ⟶ K) • x = x) : hom 1 x x h = 𝟙 _
  hom_comp ⦃Y : C⦄ (g g' : Y ⟶ K) (x₁ x₂ x₃ : Y ⟶ X) (h₁₂ : g • x₁ = x₂) (h₂₃ : g' • x₂ = x₃)
    (h₁₃ : (g' * g) • x₁ = x₃) : hom g x₁ x₂ h₁₂ ≫ hom g' x₂ x₃ h₂₃ = hom (g' * g) x₁ x₃ h₁₃

variable {F K X}

/-- A morphism of `K`-equivariant objects: a morphism of underlying objects commuting with the
liftings of the action.
See more: beilinson-drinfeld-hitchin, §7.11.12.
Catalogue: rt-def-group-action-complex. -/
@[ext]
structure EquivariantObject.Hom (D₁ D₂ : F.EquivariantObject K X) where
  /-- The underlying morphism. -/
  hom : D₁.obj ⟶ D₂.obj
  comm ⦃Y : C⦄ (g : Y ⟶ K) (x₁ x₂ : Y ⟶ X) (h : g • x₁ = x₂) :
    (F.map x₁.op.toLoc).toFunctor.map hom ≫ D₂.hom g x₁ x₂ h =
      D₁.hom g x₁ x₂ h ≫ (F.map x₂.op.toLoc).toFunctor.map hom

attribute [reassoc] EquivariantObject.Hom.comm

/-- The category `C(K\X, Ω)` of `K`-equivariant objects.
See more: beilinson-drinfeld-hitchin, §7.11.12.
Catalogue: rt-def-group-action-complex. -/
instance : Category (F.EquivariantObject K X) where
  Hom := EquivariantObject.Hom
  id D := { hom := 𝟙 _
            comm := by intros; simp only [Functor.map_id, Category.id_comp, Category.comp_id] }
  comp φ ψ := { hom := φ.hom ≫ ψ.hom
                comm := by
                  intros
                  simp only [Functor.map_comp, Category.assoc, ψ.comm, φ.comm_assoc] }
  id_comp f := EquivariantObject.Hom.ext (Category.id_comp (EquivariantObject.Hom.hom f))
  comp_id f := EquivariantObject.Hom.ext (Category.comp_id (EquivariantObject.Hom.hom f))
  assoc f g h := EquivariantObject.Hom.ext (Category.assoc (EquivariantObject.Hom.hom f)
    (EquivariantObject.Hom.hom g) (EquivariantObject.Hom.hom h))

end CategoryTheory.Pseudofunctor
