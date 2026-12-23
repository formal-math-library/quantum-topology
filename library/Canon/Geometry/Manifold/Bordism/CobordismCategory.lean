import Canon.Geometry.Manifold.Bordism.Cobordism

open Set Topology CategoryTheory Module Manifold
open scoped Manifold ContDiff

noncomputable section

universe u w

structure BordismInterface where
  Obj : Type w
  Rep : Obj → Obj → Type w
  setoid : ∀ Y₀ Y₁, Setoid (Rep Y₀ Y₁)
  IsGluing : ∀ {Y₀ Y₁ Y₂ : Obj}, Rep Y₀ Y₁ → Rep Y₁ Y₂ → Rep Y₀ Y₂ → Prop

namespace BordismInterface

variable (I : BordismInterface.{w})

abbrev Hom (Y₀ Y₁ : I.Obj) : Type w := Quotient (I.setoid Y₀ Y₁)

variable {I}

abbrev cls {Y₀ Y₁ : I.Obj} (W : I.Rep Y₀ Y₁) : I.Hom Y₀ Y₁ := Quotient.mk _ W

end BordismInterface

structure BordismCategory (I : BordismInterface.{w}) where
  id : ∀ Y : I.Obj, I.Hom Y Y
  comp : ∀ {Y₀ Y₁ Y₂ : I.Obj}, I.Hom Y₀ Y₁ → I.Hom Y₁ Y₂ → I.Hom Y₀ Y₂
  exists_isGluing : ∀ {Y₀ Y₁ Y₂ : I.Obj} (W₁ : I.Rep Y₀ Y₁) (W₂ : I.Rep Y₁ Y₂),
    ∃ W, I.IsGluing W₁ W₂ W ∧ comp (I.cls W₁) (I.cls W₂) = I.cls W
  id_comp : ∀ {Y₀ Y₁ : I.Obj} (f : I.Hom Y₀ Y₁), comp (id Y₀) f = f
  comp_id : ∀ {Y₀ Y₁ : I.Obj} (f : I.Hom Y₀ Y₁), comp f (id Y₁) = f
  assoc : ∀ {Y₀ Y₁ Y₂ Y₃ : I.Obj} (f : I.Hom Y₀ Y₁) (g : I.Hom Y₁ Y₂) (h : I.Hom Y₂ Y₃),
    comp (comp f g) h = comp f (comp g h)

namespace BordismCategory

variable {I : BordismInterface.{w}}

abbrev Obj (_ : BordismCategory I) : Type w := I.Obj

@[instance_reducible]
def toCategory (C : BordismCategory I) : Category I.Obj where
  Hom := I.Hom
  id := C.id
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

end BordismCategory

open ClosedOrientedManifold in
abbrev BordismInterface.smooth (n : ℕ) : BordismInterface.{u + 1} where
  Obj := ClosedOrientedManifold.{u} n
  Rep := Cobordism
  setoid _ _ := ⟨Cobordism.Diffeomorphic, Cobordism.diffeomorphic_equivalence⟩
  IsGluing := Cobordism.IsGluing

open ClosedOrientedManifold in
abbrev OrientedBordismCategory (n : ℕ) := BordismCategory (BordismInterface.smooth.{u} n)

@[instance_reducible]
def OrientedBordismCategory.toCategory {n : ℕ} (C : OrientedBordismCategory.{u} n) :
    Category (ClosedOrientedManifold.{u} n) :=
  BordismCategory.toCategory C
