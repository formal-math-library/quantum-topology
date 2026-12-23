import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.DirectCategory
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic
import Canon.CategoryTheory.Reedy.Inverse
/-!
# Reedy fibrations of presheaves with values in a quasi-category

Reedy fibrant presheaves on a direct category and Reedy fibrations between them, the fibrewise weak
equivalences and fibrations, and the structure that these give on the quasi-category of presheaves.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace SSet

variable {C : SSet.{u}}

/-- The endpoint `k` of an edge `φ : F ⟶ G` of `Hom(X, C)`, as a map `X ⟶ C`: the source
`F` for `k = 0`, the target `G` for `k = 1`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-reedy-fibration. -/
noncomputable def edgeEndpoint {X : SSet.{u}} (φ : ((ihom X).obj C) _⦋1⦌) (k : Fin 2) : X ⟶ C :=
  lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm k)) ≫ uncurry (yonedaEquiv.symm φ)

/-- The functor `(I × [1])ᵒᵖ ⥤ [1]`, `(j, ε) ↦ 1 - ε`, reading a presheaf on `I × [1]` as
an edge of presheaves on `I` from its values at `ε = 1` to its values at `ε = 0`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-reedy-fibration. -/
def arrowIndexFlip (I : Type u) [SmallCategory I] :
    (I × ULift.{u} (Fin 2))ᵒᵖ ⥤ ULift.{u} (Fin 2) where
  obj x := ULift.up x.unop.2.down.rev
  map f := homOfLE (by have h := leOfHom f.unop.2; exact Fin.rev_le_rev.mpr h)

/-- The presheaf `Φ : N((I × [1])ᵒᵖ) ⟶ C` of an edge `φ : F ⟶ G` of `Hom(N(Iᵒᵖ), C)`, with
`Φ(j, 1) = F(j)`, `Φ(j, 0) = G(j)` and `Φ((j, 0) ⟶ (j, 1)) = φ_j`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-reedy-fibration. -/
noncomputable def arrowPresheaf {I : Type u} [SmallCategory I]
    (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) : nerve (I × ULift.{u} (Fin 2))ᵒᵖ ⟶ C :=
  lift (nerveMap (CategoryTheory.Prod.fst I (ULift.{u} (Fin 2))).op)
    (nerveMap (arrowIndexFlip I) ≫ (stdSimplex.isoNerve.{u} 1).inv) ≫
      uncurry (yonedaEquiv.symm φ)

namespace FibrationData

variable (S : FibrationData C)

/-- A presheaf `F : N(I)ᵒᵖ ⟶ C` is *Reedy fibrant* (with respect to `Fib`): at each `i` the limit
`∂F(i)` exists, and the comparison edge `F(i) ⟶ ∂F(i)` lies in `Fib`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-reedy-fibrant-diagram. -/
def IsReedyFibrant [C.Quasicategory] {I : Type u} [SmallCategory I] (F : nerve Iᵒᵖ ⟶ C) : Prop :=
  ∀ i : I, ∃ h : IsRepresentableAtBoundary F i, (toBoundaryValue F i h).edge ∈ S.fibrations

/-- An edge `φ : F ⟶ G` of `Hom(N(I)ᵒᵖ, C)` is a *Reedy fibration* (with respect to `Fib`): `F` and
`G` are Reedy fibrant and, for every `i`, `∂F(i) ×_{∂G(i)} G(i)` exists and the canonical map
`F(i) ⟶ ∂F(i) ×_{∂G(i)} G(i)` is a fibration; these are the boundary limit and the canonical map of
`SSet.arrowPresheaf φ` at `(i, 1)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-reedy-fibration. -/
def IsReedyFibration [C.Quasicategory] {I : Type u} [SmallCategory I]
    (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) : Prop :=
  S.IsReedyFibrant (edgeEndpoint φ 0) ∧ S.IsReedyFibrant (edgeEndpoint φ 1) ∧
    ∀ i : I, ∃ h : IsRepresentableAtBoundary (arrowPresheaf φ) (i, ULift.up 1),
      (toBoundaryValue (arrowPresheaf φ) (i, ULift.up 1) h).edge ∈ S.fibrations

/-- A *fibration* (with respect to `Fib`): an edge `x ⟶ y` between fibrant objects that lies in
`Fib`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-fibration. -/
def IsFibration {x y : C _⦋0⦌} (f : Edge x y) : Prop :=
  S.IsFibrant x ∧ S.IsFibrant y ∧ f.edge ∈ S.fibrations

/-- The *fibrewise weak equivalences* `W(X, C)` of presheaves `X ⟶ C`: the edges `F ⟶ G` of
`Hom(X, C)` whose value `F(x) ⟶ G(x)` at each vertex `x` of `X` lies in `W`, i.e. the pull-back of
`∏_{x ∈ X₀} W` along evaluation `Hom(X, C) ⟶ ∏_{x ∈ X₀} C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.17.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Theorem 2.3.
Catalogue: ht-con-fibrewise-weak-equivalences-of-c-valued-presheaves-on-a-simp. -/
def fibrewiseWeakEquivalences (X : SSet.{u}) : Set (((ihom X).obj C) _⦋1⦌) :=
  {φ | ∀ x : X _⦋0⦌, (evalAt C x).app _ φ ∈ S.weakEquivalences}

/-- The *fibrewise fibrations* of presheaves `X ⟶ C`: the edges `F ⟶ G` of `Hom(X, C)` such that
`F(x) ⟶ G(x)` is a fibration for every vertex `x` of `X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.21.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Theorem 2.3.
Catalogue: ht-def-fibrewise-fibrations-of-presheaves-on-a-simplicial-set. -/
def fibrewiseFibrations (X : SSet.{u}) : Set (((ihom X).obj C) _⦋1⦌) :=
  {φ | ∀ x : X _⦋0⦌, (evalAt C x).app _ φ ∈ S.fibrations}

/-- The structure on `Hom(N(I)ᵒᵖ, C)`: final object the constant presheaf at `e`, weak
equivalences the fibrewise weak equivalences, fibrations the Reedy fibrations and the edges homotopic
to an identity.

A standard treatment names the Reedy fibrations alone. These run between Reedy fibrant presheaves, while its
classes of fibrations contain the identity of every object and all composites, so
the edges homotopic to the identity of some presheaf are added here. A standard treatment takes `I` finite and
direct; the definition makes sense for every small category `I`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.17.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Theorem 2.3.
Catalogue: ht-con-fibrewise-weak-equivalences-of-c-valued-presheaves-on-a-simp. -/
noncomputable def reedyFibrationData [C.Quasicategory] (I : Type u) [SmallCategory I] :
    FibrationData ((ihom (nerve Iᵒᵖ)).obj C) where
  final := diagramVertex (const S.final : nerve Iᵒᵖ ⟶ C)
  weakEquivalences := S.fibrewiseWeakEquivalences (nerve Iᵒᵖ)
  fibrations := {φ | S.IsReedyFibration φ ∨
    ∃ (F : ((ihom (nerve Iᵒᵖ)).obj C) _⦋0⦌) (f : Edge F F), f.Homotopic (.id F) ∧ f.edge = φ}

end FibrationData

end SSet
