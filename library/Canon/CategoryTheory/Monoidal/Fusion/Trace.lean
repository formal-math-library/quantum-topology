import Canon.CategoryTheory.Monoidal.Fusion.Dualizable

universe w v u

namespace CategoryTheory

open Limits MonoidalCategory

namespace RexCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A *balanced functor* out of the regular `C`-`C`-bimodule `C` into `E` in `Rex`: a right exact
`k`-linear functor `F : C ⥤ E` with a balancing `F(m ⊗ c) ≅ F(c ⊗ m)`, natural in `m` and `c`,
compatible with `⊗` (move `y`, then `x`, across `m`, through the associators) and with the unit.
Right exact functors out of `C ⊠_{C⊠C^mp} C` correspond to these (see the module docstring).
It is the library's `MonoidalCategory.BimoduleAction.BalancedFunctor C C E` for the regular
bimodule action (`selfLeftAction`, `selRightfAction`, middle associator `α_`), with the additive,
`k`-linear and right exact conditions added; the two agree on the same functor and balancing.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 3.1.4.
Catalogue: qt-def-trace-of-a-tensor-category. -/
structure RegularBalancedFunctor (E : RexCat.{w, v, u} k) where
  /-- The underlying functor `F : C ⥤ E`. -/
  functor : C ⥤ E
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [preservesFiniteColimits : PreservesFiniteColimits functor]
  /-- The balancing `F(m ⊗ c) ≅ F(c ⊗ m)`. -/
  balancing (m c : C) : functor.obj (m ⊗ c) ≅ functor.obj (c ⊗ m)
  naturality_left {m m' : C} (f : m ⟶ m') (c : C) :
    functor.map (f ▷ c) ≫ (balancing m' c).hom = (balancing m c).hom ≫ functor.map (c ◁ f)
  naturality_right (m : C) {c c' : C} (g : c ⟶ c') :
    functor.map (m ◁ g) ≫ (balancing m c').hom = (balancing m c).hom ≫ functor.map (g ▷ m)
  balancing_tensor (m x y : C) :
    (balancing m (x ⊗ y)).hom ≫ functor.map (α_ x y m).hom =
      functor.map (α_ m x y).inv ≫ (balancing (m ⊗ x) y).hom ≫ functor.map (α_ y m x).inv ≫
        (balancing (y ⊗ m) x).hom
  balancing_unit (m : C) :
    (balancing m (𝟙_ C)).hom ≫ functor.map (λ_ m).hom = functor.map (ρ_ m).hom

attribute [instance] RegularBalancedFunctor.additive RegularBalancedFunctor.linear
  RegularBalancedFunctor.preservesFiniteColimits

/-- The *trace* `T(C) := C ⊠_{C⊠C^mp} C` of a finite tensor category `C`: `pt` in `Rex` with a
universal balanced functor `ι : C → T(C)`, i.e. for every `E` precomposition with `ι` is an
equivalence from `Rex[T(C), E]` onto balanced functors and transformations commuting with the
balancings: full and faithful (`existsUnique_hom`) and essentially surjective (`exists_iso`).
It is not monoidal in general, and need not be equivalent to the Drinfeld center.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 3.1.4.
Catalogue: qt-def-trace-of-a-tensor-category. -/
structure TensorCategoryTrace [IsFiniteTensorCategory k C] where
  /-- The trace `T(C)`. -/
  pt : RexCat.{w, v, u} k
  /-- The universal balanced functor `ι : C → T(C)`. -/
  ι : RegularBalancedFunctor k C pt
  existsUnique_hom (E : RexCat.{w, v, u} k) (F F' : pt ⟶ E)
      (η : ι.functor ⋙ F.functor ⟶ ι.functor ⋙ F'.functor)
      (_ : ∀ m c, F.functor.map (ι.balancing m c).hom ≫ η.app (c ⊗ m) =
        η.app (m ⊗ c) ≫ F'.functor.map (ι.balancing m c).hom) :
    ∃! θ : F ⟶ F', Functor.whiskerLeft ι.functor θ = η
  exists_iso (E : RexCat.{w, v, u} k) (G : RegularBalancedFunctor k C E) :
    ∃ (F : pt ⟶ E) (e : ι.functor ⋙ F.functor ≅ G.functor), ∀ m c,
      F.functor.map (ι.balancing m c).hom ≫ e.hom.app (c ⊗ m) =
        e.hom.app (m ⊗ c) ≫ (G.balancing m c).hom

end RexCat

section TwistedCenters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A *twisted half-braiding* on an object `x`: a natural isomorphism `x ⊗ c ≅ c** ⊗ x` between
the endofunctors `c ↦ x ⊗ c` and `c ↦ c** ⊗ x` (`c** = (cᘁ)ᘁ`, DSPS's right double dual),
compatible with `⊗` through the monoidal structure of `(−)**`, being the right `C`-module structure
of `− ⊗ x : C^⟨rr⟩ → C`. Pairs `(x, β)` are the objects of `DrinfeldCocenter C`, the functor model
of the trace.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Corollary 3.1.5, unnumbered
(p. 61, prose).
Catalogue: qt-def-twisted-half-braiding. -/
abbrev DoubleDualHalfBraiding (X : C) := TwistedHalfBraiding (rightDoubleDual C) X

variable (C) in
/-- The *cocenter* `Z̄(C) := Fun_{C-mod-C}(C^⟨rr⟩, C^⟨ll⟩)` of `C`, in its twisted-centre form:
objects `x` with isomorphisms `x ⊗ c ≅ c**** ⊗ x`, natural and monoidal in `c`, and the maps of `C`
commuting with them, i.e. `TwistedCenter` of the square of the double dual `(−)**`. The cocenter is
comonoidal, not monoidal. It is canonically equivalent to the center `Z(C)` through the Radford
equivalence, an object `D` of `Cocenter C`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Table 3, and Remark 3.2.5
continued.
Catalogue: qt-def-cocenter-of-a-finite-tensor-category-via-the-field-theory. -/
abbrev Cocenter : Type (max u v) := TwistedCenter ((rightDoubleDual C).monoidalPow 2)

end TwistedCenters

end CategoryTheory
