import Canon.CategoryTheory.Bicategory.FullyDualizable
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duality data in monoidal 2-categories

For 1-morphisms `f` and `g` in opposite directions, a candidate for a counit is compatible with a
given unit from below or from above if one of the two zigzag composites is an identity. A
symmetrically self-dual object has a symmetric pairing that makes it its own dual. The loopings of a
monoidal 2-category are the endomorphisms of the unit object and the endomorphisms of its identity.

## Main definitions

* `CategoryTheory.Bicategory.IsLowerCompatible`, `CategoryTheory.Bicategory.IsUpperCompatible`
* `CategoryTheory.SymmetricSelfDuality`
* `CategoryTheory.MonoidalCategory.Loop`, `CategoryTheory.Bicategory.GrayMonoid.Loop`,
  `CategoryTheory.Bicategory.GrayMonoid.Loop₂`
-/

namespace CategoryTheory

universe w v u

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- A 2-morphism `v : f ∘ g → id_Y` is *lower compatible* with `u : id_X → g ∘ f` if the composite
`g → g ∘ f ∘ g → g` of the maps induced by `u` and `v` is the identity of `g` (Mathlib's
`rightZigzag u v`, compared with the unitors).
See more: Lurie, On the classification of topological field theories, p.40, unnumbered.
See more: Lurie, On the classification of topological field theories, p. 40, prose before Lemma 2.3.8.
Catalogue: qt-def-lower-compatible-2-morphism. -/
def IsLowerCompatible (u : 𝟙 a ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 b) : Prop :=
  rightZigzag u v = (ρ_ g).hom ≫ (λ_ g).inv

/-- A 2-morphism `v : f ∘ g → id_Y` is *upper compatible* with `u : id_X → g ∘ f` if the composite
`f → f ∘ g ∘ f → f` of the maps induced by `u` and `v` is the identity of `f` (Mathlib's
`leftZigzag u v`, compared with the unitors).
See more: Lurie, On the classification of topological field theories, p.40, unnumbered.
See more: Lurie, On the classification of topological field theories, p. 40, prose before Lemma 2.3.8.
Catalogue: qt-def-lower-compatible-2-morphism. -/
def IsUpperCompatible (u : 𝟙 a ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 b) : Prop :=
  leftZigzag u v = (λ_ f).hom ≫ (ρ_ f).inv

end Bicategory

section Monoidal

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A *symmetrically self-dual* object `X` of a symmetric monoidal category: a pairing
`ε : X ⊗ X ⟶ 𝟙` exhibiting `X` as a dual of itself (with a coevaluation `η : 𝟙 ⟶ X ⊗ X` satisfying
the zigzag identities) which is symmetric, `ε ∘ β_{X,X} = ε`. In an (∞,1)-category the symmetry is a
homotopy-coherent datum; here it is the property in the 1-category.
See more: Lurie, On the classification of topological field theories, Example 2.4.28.
Catalogue: qt-def-symmetrically-self-dual-object. -/
structure SymmetricSelfDuality [SymmetricCategory C] (X : C) where
  /-- The duality data `η : 𝟙 ⟶ X ⊗ X`, `ε : X ⊗ X ⟶ 𝟙` with the zigzag identities. -/
  exactPairing : ExactPairing X X
  /-- The pairing is symmetric: `β_{X,X} ≫ ε = ε`. -/
  evaluation_symm : (β_ X X).hom ≫ @ExactPairing.evaluation C _ _ X X exactPairing =
    @ExactPairing.evaluation C _ _ X X exactPairing

variable (C) in
/-- The closed 1-morphisms `ΩC = Map_C(𝟙, 𝟙)` of a monoidal 1-category: the endomorphisms of the
unit object, a (commutative) monoid under composition.
See more: Lurie, On the classification of topological field theories, Notation 3.1.3.
Catalogue: qt-def-iterated-loop-category-k-c-and-closed-k-morphisms. -/
abbrev MonoidalCategory.Loop : Type v :=
  End (𝟙_ C)

end Monoidal

namespace Bicategory.GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- The looping `ΩC = Map_C(𝟙, 𝟙)` of a monoidal 2-category presented as a Gray monoid: the
monoidal category of endo-1-morphisms of the unit object (tensor product = composition). Its
objects are the closed 1-morphisms.
See more: Lurie, On the classification of topological field theories, Notation 3.1.3.
Catalogue: qt-def-iterated-loop-category-k-c-and-closed-k-morphisms. -/
abbrev Loop : Type v :=
  EndMonoidal M.tensorUnit

/-- The iterated looping `Ω²C = Ω(ΩC)` of a monoidal 2-category presented as a Gray monoid: the
endo-2-morphisms of the identity 1-morphism of the unit object, the closed 2-morphisms.
See more: Lurie, On the classification of topological field theories, Notation 3.1.3.
Catalogue: qt-def-iterated-loop-category-k-c-and-closed-k-morphisms. -/
abbrev Loop₂ : Type w :=
  MonoidalCategory.Loop M.Loop

end Bicategory.GrayMonoid

end CategoryTheory
