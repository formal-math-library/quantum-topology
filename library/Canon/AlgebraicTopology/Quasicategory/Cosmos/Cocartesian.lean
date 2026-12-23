import Canon.AlgebraicTopology.Quasicategory.Cosmos.Cartesian

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

/-- A choice of the Leibniz cotensor `ℓ : E^{Δ²} ⟶ E^{Λ²₀} ×_{B^{Λ²₀}} B^{Δ²}` of the horn
`Λ[2, 0] ↪ Δ[2]` (the span `1 ← 0 → 2`) with `p`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.4.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 4.4.4; Riehl, Inductive
presentations of generalized Reedy categories, Definition 2.1.
Catalogue: ht-def-cocartesian-morphism-2. -/
structure LeftHornLeibniz {E B : C} (p : E ⟶ B) (P : ArrowObject E) where
  /-- the cotensors `E^{Δ²}`, `E^{Λ²₀}`, `B^{Δ²}`, `B^{Λ²₀}` -/
  E₂ : Cotensor (Δ[2] : SSet.{v}) E
  EΛ : Cotensor (Λ[2, 0] : SSet.{v}) E
  B₂ : Cotensor (Δ[2] : SSet.{v}) B
  BΛ : Cotensor (Λ[2, 0] : SSet.{v}) B
  /-- restrictions along the horn, the maps induced by `p`, restriction to the edge `0 → 1` -/
  r : E₂.obj ⟶ EΛ.obj
  s : B₂.obj ⟶ BΛ.obj
  q : EΛ.obj ⟶ BΛ.obj
  t : E₂.obj ⟶ B₂.obj
  e : EΛ.obj ⟶ P.obj
  hr : IsRestriction Λ[2, 0].ι E₂ EΛ r
  hs : IsRestriction Λ[2, 0].ι B₂ BΛ s
  hq : IsCotensorMap p EΛ BΛ q
  ht : IsCotensorMap p E₂ B₂ t
  he : IsRestriction (SSet.horn.ι (n := 1) 0 2 (by decide)) EΛ P e
  /-- the pullback `E^{Λ²₀} ×_{B^{Λ²₀}} B^{Δ²}` and the Leibniz map into it -/
  L : C
  a : L ⟶ EΛ.obj
  b : L ⟶ B₂.obj
  isPullback : IsPullback a b q s
  ℓ : E₂.obj ⟶ L
  ℓ_a : ℓ ≫ a = r
  ℓ_b : ℓ ≫ b = t

/-- An X-shaped arrow `ψ : X ⟶ E^𝟚` is `p`-cocartesian for an isofibration `p : E ↠ B`: for every
choice of the Leibniz cotensor of `Λ[2, 0] ↪ Δ[2]`, the map
`X ×_{E^𝟚} E^{Δ²} ⟶ X ×_{E^𝟚} (E^{Λ²₀} ×_{B^{Λ²₀}} B^{Δ²})` induced by `ℓ` is a trivial
fibration. The pullbacks are taken along the restrictions to the edge `0 → 1`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.4.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 4.4.4; Riehl, Inductive
presentations of generalized Reedy categories, Definition 2.1.
Catalogue: ht-def-cocartesian-morphism-2. -/
def IsCocartesianArrow {E B X : C} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) : Prop :=
  Fibration p ∧ ∀ (D : LeftHornLeibniz p P) (Q₁ Q₂ : C) (u₁ : Q₁ ⟶ X) (v₁ : Q₁ ⟶ D.E₂.obj)
    (u₂ : Q₂ ⟶ X) (v₂ : Q₂ ⟶ D.L) (m : Q₁ ⟶ Q₂), IsPullback u₁ v₁ ψ (D.r ≫ D.e) →
      IsPullback u₂ v₂ ψ (D.a ≫ D.e) → m ≫ u₂ = u₁ → m ≫ v₂ = v₁ ≫ D.ℓ → IsTrivialFibration m

/-- A choice of the data against which cocartesian lifts along `p : E ⟶ B` are tested: arrow
objects `E^𝟚`, `B^𝟚`, the induced `p^𝟚` (over `p` at both ends), and the left comma
`Hom_B(p, B)`, whose `φ : Hom_B(p, B) ⟶ B^𝟚` runs from `p q₀` to `q₁`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.4.2.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Corollary 3.2.9;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-cocartesian-fibration-2. -/
structure LeftComma {E B : C} (p : E ⟶ B) where
  /-- the arrow objects and `p^𝟚` -/
  arrE : ArrowObject E
  arrB : ArrowObject B
  arrMap : arrE.obj ⟶ arrB.obj
  isCotensorMap : IsCotensorMap p arrE arrB arrMap
  dom_comm : arrE.dom ≫ p = arrMap ≫ arrB.dom
  cod_comm : arrE.cod ≫ p = arrMap ≫ arrB.cod
  /-- the left comma `Hom_B(p, B)` -/
  obj : C
  φ : obj ⟶ arrB.obj
  q₁ : obj ⟶ B
  q₀ : obj ⟶ E
  isLeftRepresentation : IsLeftRepresentation arrB p φ q₁ q₀

/-- `ψ : X ⟶ E^𝟚` lifts `⌜β⌝ : X ⟶ Hom_B(p, B)`: `pψ = β` and `ψ` has domain the `E`-leg `e` of
`β : pe ⇒ b`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.4.2.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Corollary 3.2.9;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-cocartesian-fibration-2. -/
def LeftComma.IsLift {E B X : C} {p : E ⟶ B} (L : LeftComma p) (ψ : X ⟶ L.arrE.obj)
    (β : X ⟶ L.obj) : Prop :=
  ψ ≫ L.arrMap = β ≫ L.φ ∧ ψ ≫ L.arrE.dom = β ≫ L.q₀

/-- `p : E ↠ B` is a cocartesian fibration: an isofibration such that, for every choice of the
lifting data, every `⌜β⌝ : X ⟶ Hom_B(p, B)` (a 2-cell `β : pe ⇒ b`) has a `p`-cocartesian lift
`χ_β : e ⇒ β_* e`.
The 2-cell `β` is given by its representing map `⌜β⌝` into the left comma `Hom_B(p, B)`, whose
`⌜φ⌝` runs from `p q₀` to `q₁`, and the lift is strict: `ψ ≫ p^𝟚 = ⌜β⌝ ≫ φ` and
`ψ ≫ p₀ = ⌜β⌝ ≫ q₀`, i.e. `ψ` followed by the induced `i₀ ⋔ p : E^𝟚 ⟶ Hom_B(p, B)` is `⌜β⌝`, the
usual lifting triangle. Every model of `E^𝟚`, `B^𝟚` and the comma is quantified over,
as is every model of the Leibniz cotensor in `IsCocartesianArrow`. Where `C` has no such model (no
`Δ[1]`-cotensors or commas, off the usual domain) the second conjunct is vacuous and the
predicate is `Fibration p`. Not claimed: independence of the model `L` in an ∞-cosmos.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.4.2.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Corollary 3.2.9;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460.
Catalogue: ht-def-cocartesian-fibration-2. -/
def IsCocartesianFibration {E B : C} (p : E ⟶ B) : Prop :=
  Fibration p ∧ ∀ (L : LeftComma p) (X : C) (β : X ⟶ L.obj),
    ∃ ψ : X ⟶ L.arrE.obj, IsCocartesianArrow p L.arrE ψ ∧ L.IsLift ψ β

/-- `p : E ↠ B` is a bifibration: both a cartesian and a cocartesian fibration.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.4.5.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Example
4.1.19, end (before Proposition 4.1.20); Surlykke, Beck-Chevalley Fibrations, arXiv:2603.06776,
Definition 2.3.
Catalogue: ht-def-bifibration. -/
def IsBifibration {E B : C} (p : E ⟶ B) : Prop :=
  IsCartesianFibration p ∧ IsCocartesianFibration p

/-- `p : E ↠ B` is a discrete isofibration: an isofibration that is discrete as an object of the
sliced ∞-cosmos `𝒦/B`. For every isofibration `q : X ↠ B` the sliced functor space `Fun_B(X, E)`,
the simplices of `Fun(X, E)` that `p_*` sends to degeneracies of the vertex `q`, is a Kan complex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 162.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, 7.2; Riehl–Verity, Kan extensions and
the calculus of modules for ∞-categories, arXiv:1507.01460, Corollary 2.2.3(iv); Riehl–Verity,
Infinity category theory from scratch, Definition 4.1.1.
Catalogue: ht-def-discrete-fibration. -/
def IsDiscreteFibration {E B : C} (p : E ⟶ B) : Prop :=
  Fibration p ∧ ∀ (X : C) (q : X ⟶ B), Fibration q →
    SSet.KanComplex ((SSet.Subcomplex.ofSimplex (homEquiv' X B q)).preimage
      (eHomWhiskerLeft SSet X p) : SSet.{v})

/-- `p : E ↠ B` is a discrete cartesian fibration: a cartesian fibration that is a discrete
isofibration.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.5.3.
See more: Riehl–Verity, Infinity category theory from scratch, §4.2, prose before Theorem 4.2.4.
Catalogue: ht-def-discrete-cartesian-fibration. -/
def IsDiscreteCartesianFibration {E B : C} (p : E ⟶ B) : Prop :=
  IsCartesianFibration p ∧ IsDiscreteFibration p

/-- `p : E ↠ B` is a discrete cocartesian fibration: a cocartesian fibration that is a discrete
isofibration.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.5.3.
See more: Riehl–Verity, Infinity category theory from scratch, §4.2, prose before Theorem 4.2.4.
Catalogue: ht-def-discrete-cocartesian-fibration. -/
def IsDiscreteCocartesianFibration {E B : C} (p : E ⟶ B) : Prop :=
  IsCocartesianFibration p ∧ IsDiscreteFibration p

end CategoryTheory.InfinityCosmos
