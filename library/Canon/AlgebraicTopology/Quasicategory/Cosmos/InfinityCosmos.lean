import Canon.AlgebraicTopology.Quasicategory.NGroupoid
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic
import Canon.CategoryTheory.Enriched.CartesianClosed
import Canon.CategoryTheory.Limits.Weighted.Basic
/-!
# ∞-cosmoi

Enriched limits and cotensors in a simplicial category, equivalences, trivial fibrations and
discrete objects of a simplicial category with isofibrations, cartesian closed ∞-cosmoi and the dual
of an ∞-cosmos.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
  HomotopicalAlgebra

namespace CategoryTheory

namespace SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A cone over a diagram in the underlying category of a simplicial category is a simplicially
enriched limit: it is a limit cone and every comparison `C(X, lim Aⱼ) ⟶ lim C(X, Aⱼ)` is an
isomorphism of simplicial sets, i.e. every `C(X, −)` carries it to a limit cone.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §1.2.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.11; Bourke–Lack, Accessible
∞-cosmoi, arXiv:2111.00147.
Catalogue: ht-def-simplicially-enriched-limit. -/
abbrev IsEnrichedLimit {J : Type*} [Category J] {F : J ⥤ C} (c : Cone F) : Prop :=
  c.IsConicalLimit SSet.{v}

/-- The cotensor `A^U` of an object `A` by a simplicial set `U`: an object with a counit
`U ⟶ C(A^U, A)` inducing isomorphisms `C(X, A^U) ≅ C(X, A)^U` for all `X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-cotensor-power-object-simplicially-enriched-limit. -/
abbrev Cotensor (U : SSet.{v}) (A : C) := EnrichedCotensor SSet.{v} U A

end SimplicialCategory

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

namespace InfinityCosmos

variable {C}

/-- `f : A ⟶ B` is an equivalence: every `f_* : Fun(X, A) ⟶ Fun(X, B)` is an equivalence of
quasi-categories.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.2.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definitions 1.4.2 and 1.4.3; Riehl–Verity,
Infinity category theory from scratch.
Catalogue: ht-def-equivalence-of-categories-in-an-cosmos. -/
def IsEquivalence {A B : C} (f : A ⟶ B) : Prop :=
  ∀ X : C, IsHoEquivalence (C := SSet.{v}) (eHomWhiskerLeft SSet X f)

/-- `f` is a trivial fibration: both an isofibration and an equivalence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.2.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definitions 1.4.2 and 1.4.3; Riehl–Verity,
Infinity category theory from scratch.
Catalogue: ht-def-trivial-fibration-in-an-cosmos. -/
def IsTrivialFibration [CategoryWithFibrations C] {A B : C} (f : A ⟶ B) : Prop :=
  Fibration f ∧ IsEquivalence f

/-- `E` is discrete: every functor space `Fun(X, E)` is a Kan complex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.26.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 3.2.2(iii); Riehl–Verity,
∞-Cosmoi for Lean (blueprint), 7.2.
Catalogue: ht-def-discrete-category. -/
def IsDiscrete (E : C) : Prop :=
  ∀ X : C, SSet.KanComplex (sHom X E)

variable (C) in
/-- `K≃`: the full simplicial subcategory of discrete ∞-categories, with the isofibrations of `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 27.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Proposition 2.2.3; Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, 7.2.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
abbrev DiscreteObject : Type u := ObjectProperty.FullSubcategory (IsDiscrete (C := C))

/-- The isofibrations of `K≃` are the maps that are isofibrations in `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 27.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Proposition 2.2.3; Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, 7.2.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
instance [CategoryWithFibrations C] : CategoryWithFibrations (DiscreteObject C) :=
  ⟨(fibrations C).inverseImage (ObjectProperty.ι _)⟩

open CartesianMonoidalCategory in
/-- `A × −` on functor spaces, `Fun(X, Z) ⟶ Fun(A × X, A × Z)`, `g ↦ A × g`: the map into the
enriched product `Fun(A × X, A × Z) ≅ Fun(A × X, A) × Fun(A × X, Z)` (given as the limit cone
`h`) whose components are the constant vertex `fst : A × X ⟶ A` and precomposition with
`snd : A × X ⟶ X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.23.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.4.10 (the simplicially enriched
product bifunctor).
Catalogue: ht-def-cartesian-closed-cosmos. -/
noncomputable def tensorLeftSHom [CartesianMonoidalCategory C] (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    sHom X Z ⟶ sHom (A ⊗ X) (A ⊗ Z) :=
  h.lift
    ⟨sHom X Z, mapPair (toUnit _ ≫ eHomEquiv SSet (fst A X)) (eHomWhiskerRight SSet (snd A X) Z)⟩

variable (C) in
/-- The condition of Definition 1.2.23, as a mixin over any simplicial category with fibrations,
chosen products and exponentials; wider than the standard definition (see Mixin below). The condition: the chosen products are simplicially enriched, the exponential
adjunction `A × − ⊣ (−)^A` is simplicially enriched (the canonical map
`Fun(X, Y^A) ⟶ Fun(A × X, Y)`, `A × −` on functor spaces followed by `ev : A × Y^A ⟶ Y`, is an
isomorphism for all `X`, `Y`, computed through the limit cone `Fun(A × X, A × Y^A)` that the first
clause provides), and each `(−)^A` preserves isofibrations.
Mixin: the presupposition of Definition 1.2.23 that 𝒦 is an ∞-cosmos is dropped, as throughout
this module; the standard notion is this class together with `[InfinityCosmos C]`, that is
`[InfinityCosmos C] [IsCartesianClosed C]`, which every user must carry;
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.23.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.4.10.
Catalogue: ht-def-cartesian-closed-cosmos. -/
class IsCartesianClosed [CategoryWithFibrations C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] : Prop where
  /-- the chosen binary products are simplicially enriched -/
  isEnrichedLimit_prod (A B : C) : IsEnrichedLimit
    (BinaryFan.mk (CartesianMonoidalCategory.fst A B) (CartesianMonoidalCategory.snd A B))
  /-- the enriched two-variable adjunction: `Fun(X, Y^A) ⟶ Fun(A × X, Y)` is an isomorphism -/
  isIso_uncurry (A X Y : C) (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone
      (BinaryFan.mk (CartesianMonoidalCategory.fst A ((ihom A).obj Y))
        (CartesianMonoidalCategory.snd A ((ihom A).obj Y))))) :
    IsIso (tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) ((ihom.ev A).app Y))
  /-- `(−)^A` preserves isofibrations -/
  fibration_ihom (A : C) {Y Z : C} (p : Y ⟶ Z) (hp : Fibration p) : Fibration ((ihom A).map p)

variable (C) in
/-- The dual ∞-cosmos `K^co`: the same objects and underlying category, with functor spaces
`Fun(A, B)^op`, transported along the monoidal involution `SSet.opFunctor`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.25.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.14; Riehl–Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
2.0.3.
Catalogue: ht-def-dual-opposite-cosmos. -/
abbrev Co : Type u := TransportEnrichment SSet.opFunctor.{v} C

/-- The simplicial structure of `K^co`: a vertex `f` of `Fun(A, B)` is the vertex `f` of
`Fun(A, B)^op`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.25.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.14; Riehl–Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
2.0.3.
Catalogue: ht-def-dual-opposite-cosmos. -/
noncomputable instance : SimplicialCategory (Co C) :=
  TransportEnrichment.enrichedOrdinaryCategory (V := SSet.{v}) (F := SSet.opFunctor.{v})
    (C := C) (e := fun v ↦
      (SSet.opEquivalence.fullyFaithfulFunctor.homEquiv (X := 𝟙_ SSet) (Y := v)).trans
      { toFun g := (Functor.Monoidal.εIso SSet.opFunctor).hom ≫ g
        invFun g := (Functor.Monoidal.εIso SSet.opFunctor).inv ≫ g
        left_inv _ := Iso.inv_hom_id_assoc _ _
        right_inv _ := Iso.hom_inv_id_assoc _ _ })
    (h := fun _ _ ↦ rfl)

/-- The isofibrations of `K^co` are those of `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.25.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.14; Riehl–Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
2.0.3.
Catalogue: ht-def-dual-opposite-cosmos. -/
instance [CategoryWithFibrations C] : CategoryWithFibrations (Co C) :=
  ⟨fibrations C⟩

end InfinityCosmos

end CategoryTheory
