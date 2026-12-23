import Canon.CategoryTheory.Dagger.Basic
import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

namespace CategoryTheory

open MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]

/-- A *dagger monoidal category*: a monoidal category that is also a dagger category, such that
(a) `(f ⊗ g)† = f† ⊗ g†` for all morphisms `f`, `g`; and (b) the associator
`α_{A,B,C} : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` and the unitors `λ_A : I ⊗ A → A`, `ρ_A : A ⊗ I → A`
are unitary.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.1, unnumbered
(p. 50).
Catalogue: qt-def-dagger-monoidal-category. -/
class IsDaggerMonoidal : Prop where
  /-- Axiom (a): the dagger commutes with the tensor product of morphisms. -/
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), (f ⊗ₘ g)† = f† ⊗ₘ g†
  /-- Axiom (b): the associator is unitary. -/
  isUnitary_associator : ∀ X Y Z : C, IsUnitary (α_ X Y Z).hom
  /-- Axiom (b): the left unitor is unitary. -/
  isUnitary_leftUnitor : ∀ X : C, IsUnitary (λ_ X).hom
  /-- Axiom (b): the right unitor is unitary. -/
  isUnitary_rightUnitor : ∀ X : C, IsUnitary (ρ_ X).hom

attribute [instance] IsDaggerMonoidal.isUnitary_associator IsDaggerMonoidal.isUnitary_leftUnitor
  IsDaggerMonoidal.isUnitary_rightUnitor

/-- A *dagger braided monoidal category*: a dagger monoidal category whose braiding
`c_{A,B} : A ⊗ B → B ⊗ A` is unitary.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.2, unnumbered
(p. 50).
Catalogue: qt-def-dagger-braided-monoidal-category. -/
class IsDaggerBraided [BraidedCategory C] : Prop extends IsDaggerMonoidal C where
  /-- The braiding is unitary. -/
  isUnitary_braiding : ∀ X Y : C, IsUnitary (β_ X Y).hom

attribute [instance] IsDaggerBraided.isUnitary_braiding

/-- A *dagger balanced monoidal category*: a dagger braided monoidal category with a balanced
structure (`BalancedCategory`) whose twist `θ_A : A → A` is unitary.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.2, unnumbered
(p. 50).
Catalogue: qt-def-dagger-balanced-monoidal-category. -/
class IsDaggerBalanced [BraidedCategory C] [BalancedCategory C] : Prop
    extends IsDaggerBraided C where
  /-- The twist is unitary. -/
  isUnitary_twist : ∀ X : C, IsUnitary (BalancedCategory.twist X).hom

attribute [instance] IsDaggerBalanced.isUnitary_twist

/-- A *dagger symmetric monoidal category*: a dagger braided monoidal category in which the
(unitary) braiding is a symmetry, `c_{B,A} ∘ c_{A,B} = id_{A ⊗ B}`. The symmetry is the
`SymmetricCategory` instance. This class asks that, with that braiding, `C` is dagger braided.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.2, unnumbered
(p. 50).
Catalogue: qt-def-dagger-symmetric-monoidal-category. -/
class IsDaggerSymmetric [SymmetricCategory C] : Prop extends IsDaggerBraided C

/-- A *dagger spacial monoidal category*: a dagger monoidal category that is spacial when regarded
as a plain monoidal category, i.e. `ρ_A ∘ (id_A ⊗ h) ∘ ρ_A⁻¹ = λ_A ∘ (h ⊗ id_A) ∘ λ_A⁻¹` for
every scalar `h : I → I`.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.2, unnumbered
(p. 50).
Catalogue: qt-def-dagger-spacial-monoidal-category. -/
class IsDaggerSpacial : Prop extends IsDaggerMonoidal C, IsSpacial C

end CategoryTheory
