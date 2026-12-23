import Canon.CategoryTheory.Bicategory.Modification
import Mathlib.CategoryTheory.Bicategory.Yoneda
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Tests for modifications

The compatibility of a modification, read with the structure 2-morphisms of the two
transformations in the direction from `σ.app a ≫ G.map f` to `F.map f ≫ σ.app b`; a family of
2-morphisms with that compatibility is a modification, and a modification is determined by its
components. The identity and vertical composites are modifications, and modifications are the
2-morphisms of the bicategory of homomorphisms.

Example: a 2-morphism `η : f ⟶ g` of a bicategory gives, by composition, a modification between
the transformations "compose with `f`" and "compose with `g`" of representable homomorphisms to
categories, and by the compatibility these are all the modifications between the two, each for
one 2-morphism. So for the two constant functors from the one-point category to the ordered set
of truth values there is such a modification from `false` to `true` and none from `true` to
`false`.
-/

namespace CategoryTheory.Bicategory.Modification

open Category Pseudofunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {F G : Pseudofunctor A B} {σ θ ι : StrongTrans F G}

/-- The compatibility with the structure 2-morphisms read from `σ.app a ≫ G.map f` to
`F.map f ≫ σ.app b`: the 2-morphism of `σ` followed by the component at `b` is the component at
`a` followed by the 2-morphism of `θ`. -/
theorem naturality_inv (Γ : Modification σ θ) {a b : A} (f : a ⟶ b) :
    (σ.naturality f).inv ≫ F.map f ◁ Γ.app b = Γ.app a ▷ G.map f ≫ (θ.naturality f).inv := by
  rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv]
  exact Γ.naturality f

/-- A family of 2-morphisms between the components that is compatible with the structure
2-morphisms, read from `σ.app a ≫ G.map f` to `F.map f ≫ σ.app b`, is a modification. -/
def ofInv (app : ∀ a, σ.app a ⟶ θ.app a)
    (h : ∀ {a b : A} (f : a ⟶ b),
      (σ.naturality f).inv ≫ F.map f ◁ app b = app a ▷ G.map f ≫ (θ.naturality f).inv) :
    Modification σ θ where
  app := app
  naturality f := by
    have := h f
    rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv] at this
    exact this

/-- The components of the modification that a compatible family gives are the family. -/
theorem ofInv_app (app : ∀ a, σ.app a ⟶ θ.app a)
    (h : ∀ {a b : A} (f : a ⟶ b),
      (σ.naturality f).inv ≫ F.map f ◁ app b = app a ▷ G.map f ≫ (θ.naturality f).inv)
    (a : A) : (ofInv app h).app a = app a :=
  rfl

/-- A modification is determined by its components. -/
theorem eq_of_app_eq (Γ Δ : Modification σ θ) (h : ∀ a, Γ.app a = Δ.app a) : Γ = Δ :=
  StrongTrans.Modification.ext (funext h)

/-- The identity modification has identity components. -/
theorem id_app (σ : StrongTrans F G) (a : A) :
    (StrongTrans.Modification.id σ : Modification σ σ).app a = 𝟙 (σ.app a) :=
  rfl

/-- The vertical composite of two modifications has the composites as components. -/
theorem vcomp_app (Γ : Modification σ θ) (Δ : Modification θ ι) (a : A) :
    (StrongTrans.Modification.vcomp Γ Δ : Modification σ ι).app a = Γ.app a ≫ Δ.app a :=
  rfl

open scoped Pseudofunctor.StrongTrans in
/-- Modifications are the 2-morphisms of the bicategory of homomorphisms from `A` to `B`. -/
def homEquiv (σ θ : F ⟶ G) : (σ ⟶ θ) ≃ Modification σ θ where
  toFun m := m.as
  invFun Γ := ⟨Γ⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Pseudofunctor.StrongTrans in
/-- A 2-morphism `η : f ⟶ g` between 1-morphisms `a ⟶ b` of a bicategory gives a modification
between the transformations "compose with `f`" and "compose with `g`" of the homomorphisms to
categories represented by `a` and `b`. -/
def postcomp {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    Modification (Bicategory.postcomp₂ f) (Bicategory.postcomp₂ g) :=
  ((Bicategory.postcomposing₂ a b).map η).as

/-- The component of the modification of `η` at an object `x` is, at a 1-morphism `h : x ⟶ a`,
the 2-morphism `h ◁ η`. -/
theorem postcomp_app {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (x : Bᵒᵖ) (h : x.unop ⟶ a) :
    ((postcomp η).app x).toNatTrans.app h = h ◁ η :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The compatibility with the 1-morphism `h : x ⟶ a` determines the component at `x` of a
modification between "compose with `f`" and "compose with `g`" from its component at `a`, at the
identity 1-morphism of `a`. -/
theorem app_eq_whiskerLeft {a b : B} {f g : a ⟶ b}
    (Γ : Modification (Bicategory.postcomp₂ f) (Bicategory.postcomp₂ g)) (x : Bᵒᵖ)
    (h : x.unop ⟶ a) :
    (Γ.app x).toNatTrans.app h =
      h ◁ ((λ_ f).inv ≫ (Γ.app (Opposite.op a)).toNatTrans.app (𝟙 a) ≫ (λ_ g).hom) := by
  have h1 := congrArg (fun t => t.toNatTrans.app (𝟙 a))
    (Γ.naturality (Quiver.Hom.op h : Opposite.op a ⟶ x))
  have h2 := (Γ.app x).toNatTrans.naturality (ρ_ h).hom
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h1
  simp at h1 h2
  change (Γ.app x).toNatTrans.app (h ≫ 𝟙 a) ≫ _ = _ at h1
  have h3 : (Γ.app x).toNatTrans.app (h ≫ 𝟙 a) =
      (α_ h (𝟙 a) f).hom ≫ h ◁ (Γ.app (Opposite.op a)).toNatTrans.app (𝟙 a) ≫
        (α_ h (𝟙 a) g).inv := by
    rw [← assoc, ← h1, assoc, Iso.hom_inv_id, comp_id]
  have h4 : (Γ.app x).toNatTrans.app h =
      (ρ_ h).inv ▷ f ≫ (Γ.app x).toNatTrans.app (h ≫ 𝟙 a) ≫ (ρ_ h).hom ▷ g := by
    rw [← h2, ← assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
      Bicategory.id_whiskerRight, id_comp]
  rw [h4, h3]
  simp

/-- The modifications between "compose with `f`" and "compose with `g`" are exactly those of the
2-morphisms `f ⟶ g`, each for one 2-morphism. -/
theorem postcomp_bijective {a b : B} (f g : a ⟶ b) :
    Function.Bijective
      (postcomp : (f ⟶ g) → Modification (Bicategory.postcomp₂ f) (Bicategory.postcomp₂ g)) := by
  refine ⟨fun η η' h => ?_, fun Γ => ⟨(λ_ f).inv ≫
    (Γ.app (Opposite.op a)).toNatTrans.app (𝟙 a) ≫ (λ_ g).hom, ?_⟩⟩
  · have h1 : 𝟙 a ◁ η = 𝟙 a ◁ η' :=
      congrArg (fun Γ : Modification (Bicategory.postcomp₂ f) (Bicategory.postcomp₂ g) =>
        (Γ.app (Opposite.op a)).toNatTrans.app (𝟙 a)) h
    exact (Bicategory.whiskerLeft_iff η η').1 h1
  · exact StrongTrans.Modification.ext (funext fun x => Cat.Hom₂.ext (NatTrans.ext (funext
      fun h => (app_eq_whiskerLeft Γ x h).symm)))

/-- For the constant functors from the one-point category to the ordered set of truth values,
there is a modification from "compose with the constant functor at `false`" to "compose with the
constant functor at `true`". -/
theorem nonempty_postcomp_false_true :
    Nonempty (Modification
      (Bicategory.postcomp₂ (a := Cat.of (Discrete PUnit.{1})) (b := Cat.of Bool)
        ((Functor.const (Discrete PUnit.{1})).obj false).toCatHom)
      (Bicategory.postcomp₂ (a := Cat.of (Discrete PUnit.{1})) (b := Cat.of Bool)
        ((Functor.const (Discrete PUnit.{1})).obj true).toCatHom)) :=
  ⟨postcomp (NatTrans.toCatHom₂ ((Functor.const (Discrete PUnit.{1})).map
    (homOfLE (by decide : false ≤ true))))⟩

/-- There is no modification from "compose with the constant functor at `true`" to "compose with
the constant functor at `false`". -/
theorem isEmpty_postcomp_true_false :
    IsEmpty (Modification
      (Bicategory.postcomp₂ (a := Cat.of (Discrete PUnit.{1})) (b := Cat.of Bool)
        ((Functor.const (Discrete PUnit.{1})).obj true).toCatHom)
      (Bicategory.postcomp₂ (a := Cat.of (Discrete PUnit.{1})) (b := Cat.of Bool)
        ((Functor.const (Discrete PUnit.{1})).obj false).toCatHom)) := by
  refine ⟨fun Γ => ?_⟩
  obtain ⟨η, -⟩ := (postcomp_bijective _ _).2 Γ
  exact absurd (leOfHom (show (true : Bool) ⟶ false from η.toNatTrans.app ⟨PUnit.unit⟩)) (by decide)

end CategoryTheory.Bicategory.Modification
