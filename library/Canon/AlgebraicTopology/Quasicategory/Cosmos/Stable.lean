import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.Pullback

/-!
# Loops, suspensions, fibres and cofibres

An object `a` of a 2-category, such as the homotopy 2-category of an ∞-cosmos, is pointed if it has
a zero element `∗`.  Its loops functor is a limit of the family of cospans `∗ ⟶ x ⟵ ∗` and its
suspension functor a colimit of the family of spans `∗ ⟵ x ⟶ ∗`.  The fibre of an arrow `x ⟶ y` is
the pullback of `∗ ⟶ y ⟵ x` and its cofibre the pushout of `∗ ⟵ x ⟶ y`.

The families are functors to the objects of arrows, cospans and spans of `a`.  In an ∞-cosmos these
are cotensors; here they are known by their universal properties in the 2-category, which are weak:
2-cells into them exist but are not unique.

## Main definitions

* `CategoryTheory.Bicategory.ZeroElement`: a zero element;
* `CategoryTheory.Bicategory.ZeroElement.IsLoopsFunctor`, `IsSuspensionFunctor`, `IsFiberSequence`,
  `IsCofiberSequence`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

open ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B]

/-- `one` is a terminal object of the 2-category: from every object there is one 1-cell to it, and
between two such 1-cells at most one 2-cell. -/
structure TwoTerminal (one : B) where
  /-- The 1-cell from an object. -/
  hom (x : B) : x ⟶ one
  hom_ext {x : B} (f : x ⟶ one) : f = hom x
  cell_ext {x : B} {f g : x ⟶ one} (η θ : f ⟶ g) : η = θ

/-- A **zero element** of `a`: an element that is both initial and terminal.  An object with a zero
element is *pointed*.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.1.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 5.2.21;
Adámek–Herrlich–Strecker, Abstract and Concrete Categories, 7.7; Sharifi, Homological Algebra. -/
structure ZeroElement {one : B} (T : TwoTerminal one) (a : B) where
  /-- The element. -/
  pt : one ⟶ a
  /-- It is initial. -/
  initial : pt ⊣ T.hom a
  /-- It is terminal. -/
  terminal : T.hom a ⊣ pt

namespace ZeroElement

variable {one a : B} {T : TwoTerminal one} (Z : ZeroElement T a)

/-- The zero map between two functors to a pointed object: it passes through the zero element. -/
def zeroMap {x : B} (f g : x ⟶ a) : f ⟶ g :=
  (ρ_ f).inv ≫ f ◁ Z.terminal.unit ≫ (α_ f (T.hom a) Z.pt).inv ≫
    eqToHom (congrArg (· ≫ Z.pt) ((T.hom_ext _).trans (T.hom_ext _).symm)) ≫
    (α_ g (T.hom a) Z.pt).hom ≫ g ◁ Z.initial.counit ≫ (ρ_ g).hom

variable {arr : B} {dom cod : arr ⟶ a} (κ : dom ⟶ cod)

/-- `p` is the **family of points** `x ↦ (∗ ⟶ x)` of `a`, with values in the object `arr` of arrows:
it represents the counit of the adjunction that makes `∗` initial.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.1.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 5.2.21,
Observation 5.2.24. -/
def IsFamilyOfPoints (p : a ⟶ arr) : Prop :=
  ∃ (h₀ : p ≫ dom = T.hom a ≫ Z.pt) (h₁ : p ≫ cod = 𝟙 a),
    p ◁ κ = eqToHom h₀ ≫ Z.initial.counit ≫ eqToHom h₁.symm

/-- `q` is the **family of copoints** `x ↦ (x ⟶ ∗)` of `a`, with values in the object `arr` of
arrows: it represents the unit of the adjunction that makes `∗` terminal.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.1.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 5.2.21,
Observation 5.2.24. -/
def IsFamilyOfCopoints (q : a ⟶ arr) : Prop :=
  ∃ (h₀ : q ≫ dom = 𝟙 a) (h₁ : q ≫ cod = T.hom a ≫ Z.pt),
    q ◁ κ = eqToHom h₀ ≫ Z.terminal.unit ≫ eqToHom h₁.symm

/-- `c` is the **family of cospans** `x ↦ (∗ ⟶ x ⟵ ∗)` of `a`, with values in the object `csp` of
cospans: two copies of the family of points, glued along their codomains.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.3.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Observation
5.2.24. -/
def IsFamilyOfCospans {csp : B} (l r : csp ⟶ arr) (c : a ⟶ csp) : Prop :=
  IsCospanObject κ l r ∧ ∃ p, Z.IsFamilyOfPoints κ p ∧ c ≫ l = p ∧ c ≫ r = p

/-- `c` is the **family of spans** `x ↦ (∗ ⟵ x ⟶ ∗)` of `a`, with values in the object `spn` of
spans: two copies of the family of copoints, glued along their domains.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.3.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Observation
5.2.24. -/
def IsFamilyOfSpans {spn : B} (l r : spn ⟶ arr) (c : a ⟶ spn) : Prop :=
  IsSpanObject κ l r ∧ ∃ q, Z.IsFamilyOfCopoints κ q ∧ c ≫ l = q ∧ c ≫ r = q

/-- `t` is a **loops functor** of `a`: a limit of the family of cospans `∗ ⟶ x ⟵ ∗`, that is, an
absolute right lifting of it through the functor `δ` of constant cospans.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.3.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 5.2.25;
Lurie, Higher Algebra; Barnes–Roitzheim, Stable left and right Bousfield localisations,
arXiv:1204.5384. -/
def IsLoopsFunctor {csp : B} (l r : csp ⟶ arr) (δ : a ⟶ csp) {c : a ⟶ csp}
    (t : RightLift δ c) : Prop :=
  Z.IsFamilyOfCospans κ l r c ∧ IsPullbackOfDiagram κ l r δ t

/-- `t` is a **suspension functor** of `a`: a colimit of the family of spans `∗ ⟵ x ⟶ ∗`, that is,
an absolute left lifting of it through the functor `δ` of constant spans.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.3.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 5.2.25;
Lurie, Higher Algebra; Barnes–Roitzheim, Stable left and right Bousfield localisations,
arXiv:1204.5384. -/
def IsSuspensionFunctor {spn : B} (l r : spn ⟶ arr) (δ : a ⟶ spn) {c : a ⟶ spn}
    (t : LeftLift δ c) : Prop :=
  Z.IsFamilyOfSpans κ l r c ∧ IsPushoutOfDiagram κ l r δ t

/-- `t` is a **fibre sequence** of an arrow `f : x ⟶ y` of `a`: a pullback of the cospan
`∗ ⟶ y ⟵ x` that `f` forms with the point at `y`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.5.
See more: Lurie, Higher Algebra, Definitions 1.1.1.4 and 1.1.1.6; May, A Concise Course in Algebraic
Topology; Redden, String structures and canonical 3-forms, arXiv:0912.2086. -/
def IsFiberSequence {csp : B} (l r : csp ⟶ arr) (δ : a ⟶ csp) (f : one ⟶ arr)
    {c : one ⟶ csp} (t : RightLift δ c) : Prop :=
  (∃ p, Z.IsFamilyOfPoints κ p ∧ c ≫ l = f ≫ cod ≫ p) ∧ c ≫ r = f ∧
    IsPullbackOfDiagram κ l r δ t

/-- `t` is a **cofibre sequence** of an arrow `f : x ⟶ y` of `a`: a pushout of the span
`∗ ⟵ x ⟶ y` that `f` forms with the copoint at `x`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 4.4.5.
See more: Lurie, Higher Algebra, Definitions 1.1.1.4 and 1.1.1.6; May, A Concise Course in Algebraic
Topology; Redden, String structures and canonical 3-forms, arXiv:0912.2086. -/
def IsCofiberSequence {spn : B} (l r : spn ⟶ arr) (δ : a ⟶ spn) (f : one ⟶ arr)
    {c : one ⟶ spn} (t : LeftLift δ c) : Prop :=
  (∃ q, Z.IsFamilyOfCopoints κ q ∧ c ≫ l = f ≫ dom ≫ q) ∧ c ≫ r = f ∧
    IsPushoutOfDiagram κ l r δ t

end ZeroElement

end CategoryTheory.Bicategory
