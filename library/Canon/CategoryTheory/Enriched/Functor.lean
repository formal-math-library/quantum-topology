import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

universe w v u u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

section VNatTrans

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- A *`V`-natural transformation* `α : F ⇒ G` between `V`-functors `F G : C → D`: a family of
morphisms `α_x : 𝟙 ⟶ D(Fx, Gx)` in `V` (`app`) such that for all `x, y` the composites
`C(x,y) → D(Fx,Fy) ⊗ D(Fy,Gy) → D(Fx,Gy)` (post-composition with `α_y`) and
`C(x,y) → D(Fx,Gx) ⊗ D(Gx,Gy) → D(Fx,Gy)` (pre-composition with `α_x`) agree (`naturality`,
after the unitors). It is Mathlib's `GradedNatTrans` graded by the monoidal unit, with the unit's
half-braiding `λ ≫ ρ⁻¹` (`Center.tensorUnit_β`).

Regime: `V` is any monoidal category; no symmetry, closedness or (co)completeness is assumed or
used. The sources assume more (Riehl: symmetric monoidal, complete and cocomplete;
Hill–Hopkins–Ravenel: symmetric monoidal; May–Ponto: bicomplete closed symmetric monoidal;
Riehl–Verity: complete and cocomplete cartesian closed), so this is wider than every source.

Universes: `V : Type u` with morphisms in `Type w`, `C : Type u₁` and `D : Type u₂`, all
independent; `VNatTrans F G : Type (max u₁ w)`.

Not claimed:
* This is not Mathlib's `EnrichedNatTrans F G` (a natural transformation `F.forget ⟶ G.forget` of
  underlying functors), and it is not the morphism type `F ⟶ G` of Mathlib's category structure
  on `EnrichedFunctor V C D`, which is `EnrichedNatTrans`. No comparison of the two is stated
  here.
* Vertical and horizontal composition and whiskering of `V`-natural transformations
  (Riehl–Verity A.3.5) are not declared here.
* The `V`-object of `V`-natural transformations (Hill–Hopkins–Ravenel's equalizer (A.8), for `V`
  closed with products) is not defined; `VNatTrans F G` is a type, not an object of `V`.
* `α.app x` has source `(𝟙_ (Center V)).1`, which is `𝟙_ V` by `rfl` but not by
  `with_reducible rfl`; a lemma stated with `𝟙_ V` may need `change` before `rw` or `simp`.

Original citation: Riehl, Categorical Homotopy Theory, Definition 3.5.8.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.6.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.3.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.6(1).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §A.1,
unnumbered (diagram A.7, equation A.8).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition A.3.2.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.6.
Catalogue: ht-def-enriched-natural-transformation. -/
abbrev VNatTrans (F G : EnrichedFunctor V C D) : Type (max u₁ w) :=
  GradedNatTrans (𝟙_ (Center V)) F G

/-- A *`V`-adjunction* `F ⊣ G` between `V`-functors `F : C → D` and `G : D → C`, in unit–counit
form: `V`-natural transformations `η : 1 ⇒ GF` (`unit`) and `ε : FG ⇒ 1` (`counit`) satisfying
the triangle identities `εF · Fη = 1_F` (`left_triangle`: for each `c`, the composite of
`F(η_c) : Fc → FGFc` and `ε_{Fc}` in `D` is `eId`) and `Gε · ηG = 1_G` (`right_triangle`: for
each `d`, the composite of `η_{Gd}` and `G(ε_d) : GFGd → Gd` in `C` is `eId`). This is form (b)
of Riehl's Definition 3.5.14.

Regime: `V` is any monoidal category (Riehl: symmetric monoidal, complete and cocomplete;
Riehl–Verity: complete and cocomplete cartesian closed), so this is wider than both sources.

Universes: `V : Type u` with morphisms in `Type w`, `C : Type u₁` and `D : Type u₂`, all
independent; `EnrichedAdjunction F G : Type (max u₁ u₂ w)`.

Not claimed:
* The hom-object form, `V`-natural isomorphisms `D(Fc, d) ≅ C(c, Gd)` in `V`, is not stated
  here. It is form (a) of Riehl's Definition 3.5.14 and the only form of Riehl–Verity's
  Definition A.3.16, and it needs `V` closed to make `V` a `V`-category.
* The triangle identities are equations between components in `V`. They are not stated as
  equations between composite `V`-natural transformations: whiskering and vertical composition
  are not declared in this module.

Original citation: Riehl, Categorical Homotopy Theory, Definition 3.5.14.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.10.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition A.3.16.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.10.
Catalogue: ht-def-enriched-adjunction. -/
structure EnrichedAdjunction (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) where
  /-- The unit `η : 1 ⇒ GF`. -/
  unit : VNatTrans (EnrichedFunctor.id V C) (F.comp V G)
  /-- The counit `ε : FG ⇒ 1`. -/
  counit : VNatTrans (G.comp V F) (EnrichedFunctor.id V D)
  /-- The triangle identity `ε_{Fc} ∘ F(η_c) = 1_{Fc}`. -/
  left_triangle (c : C) :
    (λ_ (𝟙_ V)).inv ≫ ((unit.app c ≫ F.map c (G.obj (F.obj c))) ⊗ₘ counit.app (F.obj c)) ≫
      eComp V (F.obj c) (F.obj (G.obj (F.obj c))) (F.obj c) = eId V (F.obj c)
  /-- The triangle identity `G(ε_d) ∘ η_{Gd} = 1_{Gd}`. -/
  right_triangle (d : D) :
    (λ_ (𝟙_ V)).inv ≫ (unit.app (G.obj d) ⊗ₘ (counit.app d ≫ G.map (F.obj (G.obj d)) d)) ≫
      eComp V (G.obj d) (G.obj (F.obj (G.obj d))) (G.obj d) = eId V (G.obj d)

end VNatTrans

/-- A *2-functor* between 2-categories (`Cat`-enriched categories) `C` and `D`: a function on
0-cells and, for all `x, y`, a functor `C(x,y) → D(Fx,Fy)` on hom-categories (acting on 1-cells
and 2-cells, functorially for vertical composition), strictly preserving identity 1-cells and
horizontal composition. It is a `V`-functor for `V = Cat`.

Regime: a 2-category is a type with an instance `EnrichedCategory Cat.{v, w}`, for the cartesian
monoidal structure of `Cat` (Riehl–Verity B.1.1, B.2.1).

Universes: the hom-categories of `C` and of `D` have their objects (the 1-cells) in `Type w` and
their morphisms (the 2-cells) in `Type v`, the same pair `(v, w)` for both; the 0-cells are
`C : Type u₁` and `D : Type u₂`, independent; `TwoFunctor C D : Type (max u₁ u₂ v w)`.

Not claimed:
* 2-functors between 2-categories whose hom-categories lie in different universe pairs are not
  expressed by this abbreviation.
* The equivalence with Mathlib's `StrictPseudofunctor` between the strict bicategories
  `CatEnriched C` and `CatEnriched D` is not stated here.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition B.2.1.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Example 4.1.15;
Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040.
Original citation: Riehl, Categorical Homotopy Theory, §3.5.
See more: Johnson and Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.5, Example
4.1.15 (2-functors), Example 1.3.4(2) (Top-categories); Barwick and Schommer-Pries, On the unicity
of the theory of higher categories, arXiv:1112.0040.
Catalogue: ht-def-2-functor. -/
abbrev TwoFunctor (C : Type u₁) [EnrichedCategory Cat.{v, w} C] (D : Type u₂)
    [EnrichedCategory Cat.{v, w} D] :=
  EnrichedFunctor Cat.{v, w} C D

/-- A *continuous functor* (*`Top`-functor*) between topologically enriched categories `C` and
`D`: a function on objects and a continuous map `C(x,y) → D(Fx,Fy)` of hom-spaces for all `x, y`,
compatible with composition and identities. It is a `V`-functor for `V = TopCat`, the category of
all topological spaces with its cartesian monoidal structure (the product `X × Y` with the
product topology).

Regime: `C` and `D` are enriched in `TopCat`: every topological space may occur as a hom-space,
and composition is continuous on `C(x,y) × C(y,z)` with the product topology. This is not the
usual regime: Riehl's `Top` is a convenient category of spaces (Example 3.3.13, §6.1),
cartesian closed, where the product is the k-ified one. Neither regime contains the
other. Mathlib has no monoidal structure on a convenient category of spaces, so the usual
regime cannot be stated at present.

Universes: the hom-spaces of `C` and of `D` are in `Type v`; the objects are `C : Type u₁` and
`D : Type u₂`, independent; `TopEnrichedFunctor C D : Type (max u₁ u₂ v)`.

Not claimed:
* That a `Top`-category in the usual sense (enriched in a convenient category) carries an instance
  `EnrichedCategory TopCat C`, or conversely. This abbreviation is the usual notion only for
  categories on which the two enrichments agree.
* `TopCat` is not cartesian closed and is not a `TopCat`-category here, so functors into `Top`
  are not instances of this abbreviation; they are `TopEnrichedDiagram`.

Original citation: Riehl, Categorical Homotopy Theory, §3.5.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.5; Miller, Lectures
on Algebraic Topology, Definition 59.1.
Catalogue: ht-def-continuous-functor-topologically-enriched-functor. -/
abbrev TopEnrichedFunctor (C : Type u₁) [EnrichedCategory TopCat.{v} C] (D : Type u₂)
    [EnrichedCategory TopCat.{v} D] :=
  EnrichedFunctor TopCat.{v} C D

end CategoryTheory
