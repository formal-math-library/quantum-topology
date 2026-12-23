import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Maps

/-- Two functors `a, a' : X ⟶ E` into a span `A ←q– E –p→ B` are fibered isomorphic: there is an
invertible 2-cell `γ : a ≅ a'` of `h Fun(X, E)` with `qγ` and `pγ` identity 2-cells.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.1.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.1; Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500.
Catalogue: ht-def-map-of-profunctors-bimodules. -/
def IsTwoSidedFiberedIso {X E A B : C} (q : E ⟶ A) (p : E ⟶ B) (a a' : X ⟶ E) : Prop :=
  ∃ γ : hoHom a ≅ hoHom a', IsFiberedTwoCell q γ.hom ∧ IsFiberedTwoCell p γ.hom

/-- A fibered map from the two-sided isofibration `A ←q– E –p→ B` to `A ←s– F –r→ B`: a fibered
isomorphism class of functors `a : E ⟶ F` with `a s = q` and `a r = p` on the nose.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.1.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.1; §3.2 opening; Riehl, Verity, Fibrations and Yoneda's lemma in an
∞-cosmos, arXiv:1506.05500, Definition 3.4.3.
Catalogue: ht-def-map-of-profunctors-bimodules. -/
def TwoSidedFiberedMap {A B E F : C} (q : E ⟶ A) (p : E ⟶ B) (s : F ⟶ A) (r : F ⟶ B) : Type v :=
  Quot fun a a' : {a : E ⟶ F // a ≫ s = q ∧ a ≫ r = p} => IsTwoSidedFiberedIso s r a.1 a'.1

/-- A cell (map of modules) from `q' : E' ⟶ A'`, `p' : E' ⟶ B'` to `q : E ⟶ A`, `p : E ⟶ B`
over `f : A' ⟶ A` and `g : B' ⟶ B`: a fibered isomorphism class of functors `a : E' ⟶ E` with
`a q = q' f` and `a p = p' g` on the nose; `γ : a ≅ a'` is fibered when `qγ` and `pγ` are
identities.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.4.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definitions 3.2.7 and 4.1.1.
Catalogue: ht-def-cell-2-cell-in-a-double-category-of-profunctors-modules. -/
def TwoSidedCell {A' B' E' A B E : C} (q' : E' ⟶ A') (p' : E' ⟶ B') (q : E ⟶ A) (p : E ⟶ B)
    (f : A' ⟶ A) (g : B' ⟶ B) : Type v :=
  Quot fun a a' : {a : E' ⟶ E // a ≫ q = q' ≫ f ∧ a ≫ p = p' ≫ g} =>
    IsTwoSidedFiberedIso q p a.1 a'.1

/-- `Fun_{f×g}(E', E)`, the functor space of maps from `E'` to `E` over `f × g`: the fibre of
`(q, p)_* : Fun(E', E) ⟶ Fun(E', A × B)` over the vertex `(fq', gp')`, the simplices sent to
degeneracies of that vertex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.1.5.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.4.
Catalogue: ht-def-functor-space-of-module-isofibration-maps-over-f-g. -/
def twoSidedCellFunSpace {A' B' E' A B E : C} {c : BinaryFan A B} (hc : IsLimit c)
    (q' : E' ⟶ A') (p' : E' ⟶ B') (q : E ⟶ A) (p : E ⟶ B) (f : A' ⟶ A) (g : B' ⟶ B) :
    (sHom E' E).Subcomplex :=
  (SSet.Subcomplex.ofSimplex
    (homEquiv' E' c.pt (hc.lift (BinaryFan.mk (q' ≫ f) (p' ≫ g))))).preimage
      (eHomWhiskerLeft SSet E' (hc.lift (BinaryFan.mk q p)))

/-- Fibered isomorphism of maps over `A × B`: two maps `a, b : E ⟶ F` over `A × B` are identified
when their underlying functors are fibered isomorphic over the legs of `F`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.1.2.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 3.2.5; Definition 4.1.1.
Catalogue: ht-def-1-category-of-two-sided-isofibrations-or-modules-from-a-to-b. -/
def twoSidedFiberedIsoRel {A B : C} {c : BinaryFan A B} (_hc : IsLimit c) : HomRel (Over c.pt) :=
  fun _ F a b => IsTwoSidedFiberedIso (F.hom ≫ c.fst) (F.hom ≫ c.snd) a.left b.left

end Maps

variable [CategoryWithFibrations C]

/-- A module from `A` to `B`: a two-sided fibration `A ←q– E –p→ B` that is a discrete object of
`𝒦/(A × B)` (equivalently of `A\Fib(𝒦)/B`): for every isofibration `X ↠ A × B` the functor space
`Fun_{A×B}(X, E)` is a Kan complex. Also called a profunctor, distributor or correspondence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.4.1.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Definition 4.1.2; Loregian, Riehl, Categorical notions of fibration, arXiv:1806.06129; Riehl,
Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 216.
See more: Loregian, Riehl, Categorical notions of fibration, arXiv:1806.06129; Riehl, Verity, On the
construction of limits and colimits in ∞-categories, arXiv:1808.09835, §3.
Catalogue: ht-def-module-between-categories, ht-def-module. -/
def IsModule {A B E : C} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A) (p : E ⟶ B) : Prop :=
  IsTwoSidedFibration hc q p ∧ ∀ X : Over c.pt, Fibration X.hom →
    SSet.KanComplex (twoSidedIsofibFunSpace hc X (Over.mk (hc.lift (BinaryFan.mk q p))) : SSet.{v})

/-- The module `A ←q– E –p→ B` is covariantly (right) represented by `f : A ⟶ B`: it is fibered
equivalent over `A × B` to the right representation `A ← Hom_B(B, f) → B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.4.7.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 3.1.8; Riehl, Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835, Definition 3.1.15.
Catalogue: ht-def-representable-module-profunctor. -/
def IsCovariantlyRepresented {A B E : C} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A)
    (p : E ⟶ B) (f : A ⟶ B) : Prop :=
  IsModule hc q p ∧ ∃ (P : ArrowObject B) (H : C) (φ : H ⟶ P.obj) (q₁ : H ⟶ A) (q₀ : H ⟶ B)
    (e : E ⟶ H), IsRightRepresentation P f φ q₁ q₀ ∧
      IsFiberedEquivalence (hc.lift (BinaryFan.mk q p)) (hc.lift (BinaryFan.mk q₁ q₀)) e

/-- The module `B ←q– E –p→ A` is contravariantly (left) represented by `f : A ⟶ B`: it is fibered
equivalent over `B × A` to the left representation `B ← Hom_B(f, B) → A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.4.7.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 3.1.8; Riehl, Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835, Definition 3.1.15.
Catalogue: ht-def-representable-module-profunctor. -/
def IsContravariantlyRepresented {A B E : C} {c : BinaryFan B A} (hc : IsLimit c) (q : E ⟶ B)
    (p : E ⟶ A) (f : A ⟶ B) : Prop :=
  IsModule hc q p ∧ ∃ (P : ArrowObject B) (H : C) (φ : H ⟶ P.obj) (q₁ : H ⟶ B) (q₀ : H ⟶ A)
    (e : E ⟶ H), IsLeftRepresentation P f φ q₁ q₀ ∧
      IsFiberedEquivalence (hc.lift (BinaryFan.mk q p)) (hc.lift (BinaryFan.mk q₁ q₀)) e

/-- The 1-category of two-sided isofibrations from `A` to `B`: the quotient of the full
subcategory of `Over (A × B)` on the isofibrations, two maps over `A × B` identified when
fibered isomorphic (`twoSidedFiberedIsoRel`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.1.2.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 3.2.5; Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500, Definition 3.4.3.
Catalogue: ht-def-1-category-of-two-sided-isofibrations-or-modules-from-a-to-b. -/
abbrev TwoSidedIsofibHoCat {A B : C} {c : BinaryFan A B} (hc : IsLimit c) :=
  Quotient (C := ObjectProperty.FullSubcategory fun E : Over c.pt => Fibration E.hom)
    fun _ _ a b => twoSidedFiberedIsoRel hc (InducedCategory.Hom.hom a) (InducedCategory.Hom.hom b)

/-- The category structure of `TwoSidedIsofibHoCat`: composition of fibered isomorphism classes of
maps over `A × B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.1.2.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 3.2.5; Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500, Definition 3.4.3.
Catalogue: ht-def-1-category-of-two-sided-isofibrations-or-modules-from-a-to-b. -/
instance {A B : C} {c : BinaryFan A B} (hc : IsLimit c) : Category.{v} (TwoSidedIsofibHoCat hc) :=
  Quotient.category _

/-- The 1-category of modules from `A` to `B`: the full subcategory of `TwoSidedIsofibHoCat`
on the modules.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.1.2.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 3.2.5; Definition 4.1.1.
Catalogue: ht-def-1-category-of-two-sided-isofibrations-or-modules-from-a-to-b. -/
abbrev ModuleHoCat {A B : C} {c : BinaryFan A B} (hc : IsLimit c) :=
  ObjectProperty.FullSubcategory fun X : TwoSidedIsofibHoCat hc =>
    IsModule hc (X.as.obj.hom ≫ c.fst) (X.as.obj.hom ≫ c.snd)

end CategoryTheory.InfinityCosmos
