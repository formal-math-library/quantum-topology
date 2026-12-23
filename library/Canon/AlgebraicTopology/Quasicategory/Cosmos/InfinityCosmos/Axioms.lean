import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
  HomotopicalAlgebra

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- An ∞-cosmos: a quasi-categorically enriched category with a class of isofibrations (the
fibrations) such that (i) it has simplicially enriched products (the terminal object being the
empty one), the further simplicially enriched limits listed in the fields below (among them
pullbacks of isofibrations), and cotensors, and (ii) the isofibrations contain the isomorphisms
and the maps to a terminal object, are closed under composition, products, pullback, and limits
of towers, and `Fun(X, p)` is an isofibration of quasi-categories for every object `X` and
every isofibration `p`.

Readings. The cotensors are those of the parent `EnrichedCategory.Cotensored SSet C`: a cotensor
`A^U` comes with an isomorphism of simplicial sets `Fun(X, A^U) ≅ Fun(X, A)^U`
(`EnrichedCotensor.homIso`, induced by the counit, so natural in `X`): the source's (1.2.7), not
a bijection on vertices alone. Closure under inverse limits of towers is read as: the leg
`lim A ⟶ A₀` of a limit of a tower of isofibrations is an isofibration. The condition on
`Fun(X, p)` is read in another form: a fibration of the Joyal model
structure (`SSet.joyalFibrations`: right lifting against the monomorphisms that are
`IsWeakCategoricalEquivalence`, a ∀ over `SSet.Rigidification`s). Not claimed: that every
simplicial set has an `SSet.Rigidification` (where none exists the test is vacuous); that between
quasi-categories these are the isofibrations of
Definition 1.1.17 (lifting against the inner horn inclusions and `𝟙 ↪ 𝕀`); that is Joyal's
theorem, not proved here.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.1.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.4.1; Riehl, Verity, On the
construction of limits and colimits in ∞-categories, arXiv:1808.09835, Definition 2.1.1.
Catalogue: ht-def-cosmos-2. -/
class InfinityCosmos [CategoryWithFibrations C] : Prop
    extends IsQuasicategoricallyEnriched C, EnrichedCategory.Cotensored SSet.{v} C where
  /-- small simplicially enriched products exist -/
  exists_product (ι : Type v) (F : Discrete ι ⥤ C) : ∃ c : Cone F, IsEnrichedLimit c
  /-- enriched pullbacks of isofibrations exist -/
  exists_pullback (F : WalkingCospan ⥤ C) (h : Fibration (F.map WalkingCospan.Hom.inl)) :
    ∃ c : Cone F, IsEnrichedLimit c
  /-- enriched limits of towers of isofibrations exist -/
  exists_tower (F : ℕᵒᵖ ⥤ C) (h : ∀ n : ℕ, Fibration (F.map (homOfLE n.le_succ).op)) :
    ∃ c : Cone F, IsEnrichedLimit c
  /-- isomorphisms are isofibrations -/
  fibration_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] : Fibration f
  /-- maps to a terminal object are isofibrations -/
  fibration_of_isTerminal {A T : C} (f : A ⟶ T) (hT : IsTerminal T) : Fibration f
  /-- closure under composition -/
  comp : (fibrations C).IsStableUnderComposition
  /-- closure under products -/
  product (ι : Type v) : (fibrations C).IsStableUnderLimitsOfShape (Discrete ι)
  /-- closure under pullback -/
  baseChange : (fibrations C).IsStableUnderBaseChange
  /-- closure under inverse limits of towers -/
  tower (F : ℕᵒᵖ ⥤ C) (h : ∀ n : ℕ, Fibration (F.map (homOfLE n.le_succ).op)) (c : Cone F)
    (hc : IsLimit c) : Fibration (c.π.app (op 0))
  /-- closure under Leibniz cotensors with monomorphisms -/
  leibniz {U W : SSet.{v}} (i : U ⟶ W) (hi : Mono i) {E B : C} (p : E ⟶ B) (hp : Fibration p)
    (EW : Cotensor W E) (EU : Cotensor U E) (BW : Cotensor W B) (BU : Cotensor U B)
    (r : EW.obj ⟶ EU.obj) (s : BW.obj ⟶ BU.obj) (q : EU.obj ⟶ BU.obj) (t : EW.obj ⟶ BW.obj)
    (hr : i ≫ EW.counit = EU.counit ≫ eHomWhiskerRight SSet r E)
    (hs : i ≫ BW.counit = BU.counit ≫ eHomWhiskerRight SSet s B)
    (hq : EU.counit ≫ eHomWhiskerLeft SSet EU.obj p = BU.counit ≫ eHomWhiskerRight SSet q B)
    (ht : EW.counit ≫ eHomWhiskerLeft SSet EW.obj p = BW.counit ≫ eHomWhiskerRight SSet t B)
    {P : C} (a : P ⟶ EU.obj) (b : P ⟶ BW.obj) (hP : IsPullback a b q s) (ℓ : EW.obj ⟶ P)
    (ha : ℓ ≫ a = r) (hb : ℓ ≫ b = t) : Fibration ℓ
  /-- `Fun(X, p)` is an isofibration of quasi-categories -/
  fun_fibration (X : C) {A B : C} (p : A ⟶ B) (hp : Fibration p) :
    SSet.joyalFibrations (eHomWhiskerLeft SSet X p)

end CategoryTheory
