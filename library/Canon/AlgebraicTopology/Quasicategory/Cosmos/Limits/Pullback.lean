import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension

/-!
# Pullbacks and pushouts in a 2-category

A pullback in an ∞-category is a limit of a cospan, and a pushout a colimit of a span.  Here they
are defined in any 2-category, such as the homotopy 2-category of an ∞-cosmos: a family of cospans
of `a` is a functor to the object of cospans of `a`, and its pullback is an absolute right lifting
through the functor of constant cospans.

In an ∞-cosmos the objects of arrows, cospans and spans of `a` are cotensors.  Here they are known
by their universal properties in the 2-category, which are weak: 2-cells into them exist but are not
unique.

## Main definitions

* `ComplementaryLemmas.IsGenericArrow`, `ComplementaryLemmas.IsCospanObject`, `ComplementaryLemmas.IsSpanObject`: the
  objects of arrows, cospans and spans;
* `CategoryTheory.Bicategory.IsPullbackOfDiagram`, `IsPushoutOfDiagram`: pullbacks of cospans and
  pushouts of spans.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a arr : B} {dom cod : arr ⟶ a} (κ : dom ⟶ cod)

/-- `κ : dom ⟶ cod` is the generic arrow of `a`: with its domain and codomain functors `arr` has the
weak universal property of the object `a^𝟚` of arrows of `a`, which is that of the comma object of
two identities. -/
def IsGenericArrow : Prop :=
  IsWeakCommaSquare (p := dom) (f := 𝟙 a) (q := cod) (g := 𝟙 a) ((ρ_ dom).hom ≫ κ ≫ (ρ_ cod).inv)

/-- `csp` is the object of cospans of `a`: its arms `l` and `r` are arrows of `a` with the same
codomain, and it has the weak universal property of the pullback `a^𝟚 ×_a a^𝟚` of two codomain
functors.  This is that of the comma object of `𝟙 a` and `cod`: to an arrow `l` one adds an arrow
`r` into its codomain. -/
structure IsCospanObject {csp : B} (l r : csp ⟶ arr) : Prop where
  isGenericArrow : IsGenericArrow κ
  comp_cod : l ≫ cod = r ≫ cod
  isWeakCommaSquare : IsWeakCommaSquare (p := r ≫ dom) (f := 𝟙 a) (q := l) (g := cod)
    ((ρ_ (r ≫ dom)).hom ≫ r ◁ κ ≫ eqToHom comp_cod.symm)

/-- `spn` is the object of spans of `a`: its arms `l` and `r` are arrows of `a` with the same
domain, and it has the weak universal property of the pullback `a^𝟚 ×_a a^𝟚` of two domain functors.
This is that of the comma object of `dom` and `𝟙 a`: to an arrow `l` one adds an arrow `r` out of
its domain. -/
structure IsSpanObject {spn : B} (l r : spn ⟶ arr) : Prop where
  isGenericArrow : IsGenericArrow κ
  comp_dom : l ≫ dom = r ≫ dom
  isWeakCommaSquare : IsWeakCommaSquare (p := l) (f := dom) (q := r ≫ cod) (g := 𝟙 a)
    (eqToHom comp_dom ≫ r ◁ κ ≫ (ρ_ (r ≫ cod)).inv)

/-- `δ` sends an element of `a` to the constant cospan or span, whose arms `l` and `r` are both its
identity arrow. -/
def IsConstantPair {e : B} (l r : e ⟶ arr) (δ : a ⟶ e) : Prop :=
  ∃ (i : a ⟶ arr) (h₀ : i ≫ dom = 𝟙 a) (h₁ : i ≫ cod = 𝟙 a),
    i ◁ κ = eqToHom (h₀.trans h₁.symm) ∧ δ ≫ l = i ∧ δ ≫ r = i

end ComplementaryLemmas

namespace CategoryTheory.Bicategory

open ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {x a arr : B} {dom cod : arr ⟶ a} (κ : dom ⟶ cod)

/-- `t` is a **pullback** of the family `d` of cospans of `a`: a limit of it, that is, an absolute
right lifting of `d` through the functor `δ` of constant cospans.  Here `csp` is the object of
cospans of `a`, with arms `l` and `r`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions
5.2.23 and 5.2.9; Perrone, Notes on Category Theory with examples from basic mathematics,
arXiv:1912.10642, 3.2.5. -/
def IsPullbackOfDiagram {csp : B} (l r : csp ⟶ arr) (δ : a ⟶ csp) {d : x ⟶ csp}
    (t : RightLift δ d) : Prop :=
  IsCospanObject κ l r ∧ IsConstantPair κ l r δ ∧ Nonempty t.IsAbsKan

/-- `t` is a **pushout** of the family `d` of spans of `a`: a colimit of it, that is, an absolute
left lifting of `d` through the functor `δ` of constant spans.  Here `spn` is the object of spans of
`a`, with arms `l` and `r`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.3.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definitions
5.2.23 and 5.2.9; Perrone, Notes on Category Theory with examples from basic mathematics,
arXiv:1912.10642, 3.2.5. -/
def IsPushoutOfDiagram {spn : B} (l r : spn ⟶ arr) (δ : a ⟶ spn) {d : x ⟶ spn}
    (t : LeftLift δ d) : Prop :=
  IsSpanObject κ l r ∧ IsConstantPair κ l r δ ∧ Nonempty t.IsAbsKan

end CategoryTheory.Bicategory
