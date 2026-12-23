/-
The operations of linear Gray categories.
-/
import Canon.CategoryTheory.Tricategory.Gray

/-!
# Operations of linear Gray categories

A construction of a linear Gray category from a topological field theory produces objects, cells
of three kinds, compositions and a tensorator, before anything is known about them.

## Main definitions

* `DefectTQFT.GrayOperations k`: a `k`-linear Gray category, with its cells and operations written
  out; `GrayOperations k False`: such data whose laws are still to be proved.
* `DefectTQFT.GrayOperations.Realisation`: a linear Gray category with the same cells, whose
  compositions, identities and tensorator are the given ones.
* `DefectTQFT.GrayOperations.IsLinearGrayCategory`: there is a realisation.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace DefectTQFT

set_option linter.checkUnivs false in
/-- A `k`-linear Gray category, with its cells and operations written out: the objects, 1-morphisms,
2-morphisms and vector spaces of 3-morphisms, their identities, the composition of 1-morphisms, two
compositions of 2-morphisms, three bilinear compositions of 3-morphisms and a tensorator for each
pair of 2-morphisms in different places, which correspond to those of a `GrayCategory`. A
construction such as that of `T'_Z` yields the cells and operations first, and the laws are a
theorem; data of which they are not known yet have the type `GrayOperations k False`, and
`O.IsLinearGrayCategory` says that such data `O` obey the laws.

The source constructs the product `□` of 2-morphisms by a picture of its own, and that of
3-morphisms by stacking, so both are data; by the laws the first is the composite of the two
whiskerings. Composites are written in the order in which the cells are traversed, so `comp₁ f g` is
`g □ f` in the source's notation and `comp₂ X Y` is `Y ⊗ X`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.36

Convention: for `laws = True`, the default, this is Definition 3.4, its laws asked as an isomorphism with a `GrayCategory`; `laws = False`, data without laws, serves pp.33–37 before Theorem 3.12 (`IsLinearGrayCategory` adds the laws); the tensorator goes from `X` (their `Y`) acting first to `X` acting last. -/
structure GrayOperations (k : Type uk) [Field k] (laws : Prop := True) where
  /-- The objects. -/
  Obj : Type u₀
  /-- The 1-morphisms. -/
  Hom₁ : Obj → Obj → Type u
  /-- The 2-morphisms between parallel 1-morphisms. -/
  Hom₂ : ∀ {a b : Obj}, Hom₁ a b → Hom₁ a b → Type v
  /-- The 3-morphisms between parallel 2-morphisms. -/
  Hom₃ : ∀ {a b : Obj} {f g : Hom₁ a b}, Hom₂ f g → Hom₂ f g → Type w
  /-- The 3-morphisms between two 2-morphisms form an abelian group. -/
  [addCommGroup : ∀ {a b : Obj} {f g : Hom₁ a b} (X X' : Hom₂ f g), AddCommGroup (Hom₃ X X')]
  /-- They form a `k`-vector space. -/
  [module : ∀ {a b : Obj} {f g : Hom₁ a b} (X X' : Hom₂ f g), Module k (Hom₃ X X')]
  /-- The identity 1-morphism of an object. -/
  id₁ : ∀ a, Hom₁ a a
  /-- The composite of 1-morphisms, the first one traversed first. -/
  comp₁ : ∀ {a b c : Obj}, Hom₁ a b → Hom₁ b c → Hom₁ a c
  /-- The identity 2-morphism of a 1-morphism. -/
  id₂ : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ f f
  /-- The horizontal composite of 2-morphisms. -/
  comp₂ : ∀ {a b : Obj} {f g h : Hom₁ a b}, Hom₂ f g → Hom₂ g h → Hom₂ f h
  /-- The Gray product of 2-morphisms. -/
  box₂ : ∀ {a b c : Obj} {f f' : Hom₁ a b} {g g' : Hom₁ b c},
    Hom₂ f f' → Hom₂ g g' → Hom₂ (comp₁ f g) (comp₁ f' g')
  /-- The identity 3-morphism of a 2-morphism. -/
  id₃ : ∀ {a b : Obj} {f g : Hom₁ a b} (X : Hom₂ f g), Hom₃ X X
  /-- The vertical composite of 3-morphisms. -/
  comp₃ : ∀ {a b : Obj} {f g : Hom₁ a b} {X Y W : Hom₂ f g},
    Hom₃ X Y →ₗ[k] Hom₃ Y W →ₗ[k] Hom₃ X W
  /-- The horizontal composite of 3-morphisms. -/
  hcomp₃ : ∀ {a b : Obj} {f g h : Hom₁ a b} {X X' : Hom₂ f g} {Y Y' : Hom₂ g h},
    Hom₃ X X' →ₗ[k] Hom₃ Y Y' →ₗ[k] Hom₃ (comp₂ X Y) (comp₂ X' Y')
  /-- The Gray product of 3-morphisms. -/
  box₃ : ∀ {a b c : Obj} {f f' : Hom₁ a b} {g g' : Hom₁ b c} {X X' : Hom₂ f f'}
    {Y Y' : Hom₂ g g'}, Hom₃ X X' →ₗ[k] Hom₃ Y Y' →ₗ[k] Hom₃ (box₂ X Y) (box₂ X' Y')
  /-- The tensorator of `X` in front and `Y` behind: from the order `X`, then `Y` to the order
  `Y`, then `X`. -/
  tensorator : ∀ {a b c : Obj} {f f' : Hom₁ a b} {g g' : Hom₁ b c} (X : Hom₂ f f')
    (Y : Hom₂ g g'), Hom₃ (comp₂ (box₂ X (id₂ g)) (box₂ (id₂ f') Y))
      (comp₂ (box₂ (id₂ f) Y) (box₂ X (id₂ g')))
  /-- There is a Gray category whose 3-morphisms form `k`-vector spaces, with bijections of cells
  that carry the operations to its identities, compositions and tensorators. -/
  exists_equiv : laws → ∃ (T : GrayCategory.{w, v, u, u₀})
    (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
    (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)) (e₀ : Obj ≃ T.Obj)
    (e₁ : ∀ {a b}, Hom₁ a b ≃ T.Hom (e₀ a) (e₀ b))
    (e₂ : ∀ {a b} {f g : Hom₁ a b}, Hom₂ f g ≃ (e₁ f ⟶ e₁ g))
    (e₃ : ∀ {a b} {f g : Hom₁ a b} {X X' : Hom₂ f g}, Hom₃ X X' ≃ₗ[k] (e₂ X ⟶ e₂ X')),
    (∀ a, e₁ (id₁ a) = T.id (e₀ a)) ∧
    (∀ {a b c} (f : Hom₁ a b) (g : Hom₁ b c),
      e₁ (comp₁ f g) = (T.comp _ _ _).obj (e₁ f, e₁ g)) ∧
    (∀ {a b} (f : Hom₁ a b), e₂ (id₂ f) = 𝟙 (e₁ f)) ∧
    (∀ {a b} {f g h : Hom₁ a b} (X : Hom₂ f g) (Y : Hom₂ g h), e₂ (comp₂ X Y) = e₂ X ≫ e₂ Y) ∧
    (∀ {a b c} {f f' : Hom₁ a b} {g g' : Hom₁ b c} (X : Hom₂ f f') (Y : Hom₂ g g'),
      HEq (e₂ (box₂ X Y)) (T.grayProduct (e₂ X) (e₂ Y))) ∧
    (∀ {a b} {f g : Hom₁ a b} (X : Hom₂ f g), e₃ (id₃ X) = 𝟙 (e₂ X)) ∧
    (∀ {a b} {f g : Hom₁ a b} {X Y W : Hom₂ f g} (φ : Hom₃ X Y) (ψ : Hom₃ Y W),
      e₃ (comp₃ φ ψ) = e₃ φ ≫ e₃ ψ) ∧
    (∀ {a b} {f g h : Hom₁ a b} {X X' : Hom₂ f g} {Y Y' : Hom₂ g h} (φ : Hom₃ X X')
      (ψ : Hom₃ Y Y'), HEq (e₃ (hcomp₃ φ ψ)) (e₃ φ ▷ e₂ Y ≫ e₂ X' ◁ e₃ ψ)) ∧
    (∀ {a b c} {f f' : Hom₁ a b} {g g' : Hom₁ b c} {X X' : Hom₂ f f'} {Y Y' : Hom₂ g g'}
      (φ : Hom₃ X X') (ψ : Hom₃ Y Y'),
      HEq (e₃ (box₃ φ ψ)) (T.grayProduct₂ (e₃ φ) (e₃ ψ))) ∧
    ∀ {a b c} {f f' : Hom₁ a b} {g g' : Hom₁ b c} (X : Hom₂ f f') (Y : Hom₂ g g'),
      HEq (e₃ (tensorator X Y)) (T.tensorator (e₂ X) (e₂ Y)).hom := by
    exact False.elim

namespace GrayOperations

variable {k : Type uk} [Field k] (O : GrayOperations.{w, v, u, u₀} k False)

instance {a b : O.Obj} {f g : O.Hom₁ a b} (X X' : O.Hom₂ f g) : AddCommGroup (O.Hom₃ X X') :=
  O.addCommGroup X X'

instance {a b : O.Obj} {f g : O.Hom₁ a b} (X X' : O.Hom₂ f g) : Module k (O.Hom₃ X X') :=
  O.module X X'

/-- A realisation of the operations: a Gray category whose sets of 3-morphisms are `k`-vector
spaces with bilinear vertical composition, and bijections on objects, 1- and 2-morphisms and
linear bijections on 3-morphisms, under which every identity, composite and tensorator of the
operations is that of the Gray category. As the operations are bilinear, all its compositions of
3-morphisms are then linear. -/
structure Realisation where
  /-- The Gray category. -/
  G : GrayCategory.{w, v, u, u₀}
  /-- The 3-morphisms of the Gray category form abelian groups. -/
  [preadditive : ∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)]
  /-- Its 3-morphisms form `k`-vector spaces with bilinear composition. -/
  [linear : ∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]
  /-- The bijection on objects. -/
  e₀ : O.Obj ≃ G.Obj
  /-- The bijection on 1-morphisms. -/
  e₁ : ∀ {a b : O.Obj}, O.Hom₁ a b ≃ G.Hom (e₀ a) (e₀ b)
  /-- The bijection on 2-morphisms. -/
  e₂ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b}, O.Hom₂ f g ≃ (e₁ f ⟶ e₁ g)
  /-- The linear bijection on 3-morphisms. -/
  e₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X X' : O.Hom₂ f g},
    O.Hom₃ X X' ≃ₗ[k] (e₂ X ⟶ e₂ X')
  map_id₁ : ∀ a : O.Obj, e₁ (O.id₁ a) = G.id (e₀ a)
  map_comp₁ : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c),
    e₁ (O.comp₁ f g) = (G.comp _ _ _).obj (e₁ f, e₁ g)
  map_id₂ : ∀ {a b : O.Obj} (f : O.Hom₁ a b), e₂ (O.id₂ f) = 𝟙 (e₁ f)
  map_comp₂ : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h),
    e₂ (O.comp₂ X Y) = e₂ X ≫ e₂ Y
  map_box₂ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g'), HEq (e₂ (O.box₂ X Y)) (G.grayProduct (e₂ X) (e₂ Y))
  map_id₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), e₃ (O.id₃ X) = 𝟙 (e₂ X)
  map_comp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W : O.Hom₂ f g} (φ : O.Hom₃ X Y)
    (ψ : O.Hom₃ Y W), e₃ (O.comp₃ φ ψ) = e₃ φ ≫ e₃ ψ
  map_hcomp₃ : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h}
    (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'),
    HEq (e₃ (O.hcomp₃ φ ψ)) (e₃ φ ▷ e₂ Y ≫ e₂ X' ◁ e₃ ψ)
  map_box₃ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'),
    HEq (e₃ (O.box₃ φ ψ)) (G.grayProduct₂ (e₃ φ) (e₃ ψ))
  map_tensorator : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    (X : O.Hom₂ f f') (Y : O.Hom₂ g g'),
    HEq (e₃ (O.tensorator X Y)) (G.tensorator (e₂ X) (e₂ Y)).hom

instance (R : O.Realisation) (a b : R.G.Obj) (f g : R.G.Hom a b) : Preadditive (f ⟶ g) :=
  R.preadditive a b f g

instance (R : O.Realisation) (a b : R.G.Obj) (f g : R.G.Hom a b) : Linear k (f ⟶ g) :=
  R.linear a b f g

/-- The operations form a `k`-linear Gray category: they are, cell by cell, those of one. In
particular they are associative and unital, the tensorator is invertible, natural and satisfies
the axioms of a Gray category, and every composition of 3-morphisms is linear.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20 -/
def IsLinearGrayCategory : Prop := Nonempty O.Realisation

end GrayOperations

end DefectTQFT
