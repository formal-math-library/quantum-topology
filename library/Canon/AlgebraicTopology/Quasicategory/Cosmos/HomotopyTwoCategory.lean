import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Bicategory.Kan.IsKan

universe w v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory HomotopicalAlgebra

namespace CategoryTheory

namespace SimplicialCategory

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The homotopy 2-category `hK`: the objects of `C`, the 0-arrows `A ⟶ B` as 1-cells, and as
hom-category `h Fun(A, B)`, the homotopy category of the functor space, whose morphisms are
homotopy classes of 1-simplices (∞-natural transformations).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 1.3.1; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-homotopy-2-category. -/
def HomotopyTwoCategory : Type u := C

namespace HomotopyTwoCategory

/-- The underlying category of `hK` is that of `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 1.3.1; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-homotopy-2-category. -/
instance : Category.{v} (HomotopyTwoCategory C) := inferInstanceAs (Category C)

/-- The `Cat`-enrichment of `hK`: `hoFunctor` applied to the functor spaces `Fun(A, B)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 1.3.1; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-homotopy-2-category. -/
noncomputable instance : EnrichedOrdinaryCategory Cat.{v, v} (HomotopyTwoCategory C) :=
  TransportEnrichment.enrichedOrdinaryCategory C SSet.hoFunctor.{v}
    (SSet.hoFunctor.unitHomEquiv · |>.trans <| Functor.equivCatHom _ _)
    (congrArg (Functor.toCatHom) <| SSet.hoFunctor.unitHomEquiv_eq · ·)

/-- The (strict) bicategory structure of `hK`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 1.3.1; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-homotopy-2-category. -/
noncomputable instance bicategory : Bicategory (HomotopyTwoCategory C) :=
  CatEnrichedOrdinary.instBicategory (C := HomotopyTwoCategory C)

/-- `hK` is a strict 2-category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 1.3.1; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-homotopy-2-category. -/
noncomputable instance strict : Bicategory.Strict (HomotopyTwoCategory C) :=
  CatEnrichedOrdinary.instStrict (C := HomotopyTwoCategory C)

/-- The hom-category `hK(A, B) = h Fun(A, B)`: its morphisms are the 2-cells.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 1.3.1; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-homotopy-2-category. -/
noncomputable instance homCategory (a b : HomotopyTwoCategory C) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C}

/-- A 1-cell `f` of `hK` is called an isofibration only when it is an isofibration of the ambient
∞-cosmos (not merely when it has the 2-categorical lifting property of Proposition 1.4.9).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 1.4.10.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Convention 1.6.11.
Catalogue: ht-def-convention-on-isofibrations-in-the-homotopy-2-category. -/
def IsIsofibration [CategoryWithFibrations C] {a b : HomotopyTwoCategory C} (f : a ⟶ b) : Prop :=
  Fibration (C := C) (X := a) (Y := b) f

end HomotopyTwoCategory

variable {C}

/-- The homotopy category `hA := h Fun(1, A)` of an ∞-category `A`: the homotopy category of its
underlying quasi-category, for a terminal ∞-category `one`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.4.11.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.0.1; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Definition 7.1.4.
Catalogue: ht-def-homotopy-category-of-an-category-2. -/
noncomputable def homotopyCategory {one : C} (_ : IsTerminal one) (A : C) : Cat.{v, v} :=
  SSet.hoFunctor.obj (sHom one A)

/-- An element of an ∞-category `A`: a 0-arrow `a : 1 ⟶ A` out of the terminal ∞-category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.2.
See more: Riehl–Verity, Infinity category theory from scratch, Lecture 2, prose before Definition
2.0.1.
Catalogue: ht-def-global-element. -/
def Element {one : C} (_ : IsTerminal one) (A : C) : Type v := one ⟶ A

/-- A diagram of shape `J` in `A`: an element `d : 1 ⟶ A^J` of the diagram ∞-category, the
cotensor `A^J` of `A` by the simplicial set `J`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definitions 2.2.1 and 2.2.9;
Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6.
Catalogue: ht-def-diagram-category-functor-category. -/
def Diagram {one : C} (h : IsTerminal one) {J : SSet.{v}} {A : C} (T : Cotensor J A) : Type v :=
  Element h T.obj

end SimplicialCategory

namespace EnrichedFunctor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- The underlying functor `C ⥤ D` of a simplicial functor: `f` goes to the 0-arrow whose vertex
is the image under `F_{A,B} : Fun(A, B) ⟶ Fun(FA, FB)` of the vertex `f`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.3.1.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.11; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
Definition 2.2.5; Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 2.1.9.
Catalogue: ht-def-cosmological-functor. -/
noncomputable abbrev toFunctor (F : EnrichedFunctor SSet.{v} C D) : C ⥤ D :=
  ForgetEnrichment.equivInverse SSet C ⋙ F.forget ⋙ ForgetEnrichment.equivFunctor SSet D

/-- A cosmological functor: a simplicial functor preserving isofibrations and the cosmological
limits (the simplicially enriched products and the other limits listed in the fields below,
among them those built from isofibrations, and cotensors).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.3.1.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.11; Riehl–Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835; Riehl–Verity, Infinity category theory from scratch.
Catalogue: ht-def-cosmological-functor. -/
structure IsCosmological [CategoryWithFibrations C] [CategoryWithFibrations D]
    (F : EnrichedFunctor SSet.{v} C D) : Prop where
  /-- isofibrations are preserved -/
  map_fibration {A B : C} (p : A ⟶ B) : Fibration p → Fibration (F.toFunctor.map p)
  /-- enriched products are preserved -/
  preserves_product (ι : Type v) (K : Discrete ι ⥤ C) (c : Cone K) :
    IsEnrichedLimit c → IsEnrichedLimit (F.toFunctor.mapCone c)
  /-- enriched pullbacks of isofibrations are preserved -/
  preserves_pullback (K : WalkingCospan ⥤ C) (_ : Fibration (K.map WalkingCospan.Hom.inl))
    (c : Cone K) : IsEnrichedLimit c → IsEnrichedLimit (F.toFunctor.mapCone c)
  /-- enriched limits of towers of isofibrations are preserved -/
  preserves_tower (K : ℕᵒᵖ ⥤ C) (_ : ∀ n : ℕ, Fibration (K.map (homOfLE n.le_succ).op))
    (c : Cone K) : IsEnrichedLimit c → IsEnrichedLimit (F.toFunctor.mapCone c)
  /-- cotensors are preserved: `F(A^U)` with counit `U ⟶ Fun(A^U, A) ⟶ Fun(F(A^U), FA)` -/
  preserves_cotensor (U : SSet.{v}) (A : C) (T : Cotensor U A) (X : D) :
    IsIso (cotensorComparison SSet (T.counit ≫ F.map T.obj A) X)

/-- A cosmological biequivalence `F : K ⥲ L`: a cosmological functor that is essentially
surjective on objects up to equivalence and a local equivalence, each
`Fun(A, B) ⟶ Fun(FA, FB)` an equivalence of quasi-categories.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.3.8.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 3.6.2; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886; Riehl–Verity, Kan
extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-cosmological-biequivalence. -/
def IsCosmologicalBiequivalence [CategoryWithFibrations C] [CategoryWithFibrations D]
    (F : EnrichedFunctor SSet.{v} C D) : Prop :=
  F.IsCosmological ∧ (QuasiPseudofunctor.ofEnrichedFunctor F).IsBiequivalence

end EnrichedFunctor

end CategoryTheory
