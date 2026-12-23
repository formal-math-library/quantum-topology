import Canon.CategoryTheory.Monoidal.Traced.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace CategoryTheory

open MonoidalCategory

universe v₁ u₁

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- A *spherical traced category* structure: a planar traced structure satisfying the spherical
axiom (5.3) `Tr^A_L f = Tr^A_R f` for every `f : A → A` (both sides are scalars `I → I`).
See more: Selinger, A survey of graphical languages for monoidal categories, §5.3, Definition,
unnumbered (p. 35).
Catalogue: qt-def-spherical-traced-category. -/
structure SphericalTrace extends PlanarTrace C where
  /-- The spherical axiom (5.3): left and right traces of an endomorphism agree. -/
  spherical {A : C} (f : A ⟶ A) :
    left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) = right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)

section Braided

variable [BraidedCategory C]

/-- A *braided traced category* structure on a braided monoidal category: a planar traced
structure satisfying (5.4) `(Tr^A_L c_{A,A}) ∘ (Tr^A_R c_{A,A}⁻¹) = id_A` for every object `A`.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.5, Definition,
unnumbered (p. 36).
Catalogue: qt-def-braided-traced-category. -/
structure BraidedTrace extends PlanarTrace C where
  /-- The braided traced axiom (5.4): a right curl of `c⁻¹` followed by a left curl of `c`. -/
  curl_cancel (A : C) : right.trace A (β_ A A).inv ≫ left.trace A (β_ A A).hom = 𝟙 A

/-- A *balanced traced category* structure on a braided monoidal category: a twist `θ` (a natural
family of automorphisms with `θ_I = id` and `θ_{A ⊗ B} = c_{B,A} ∘ (θ_B ⊗ θ_A) ∘ c_{A,B}`,
equation (3.3)) and a right trace satisfying the yanking axioms (5.6) `Tr^X(c_{X,X}) = θ_X` and
`Tr^X(c_{X,X}⁻¹) = θ_X⁻¹`.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.6, Definition
([24]), unnumbered (p. 39).
Catalogue: qt-def-balanced-traced-category. -/
structure BalancedTrace extends RightTrace C where
  /-- The twist `θ_X`. -/
  twist (X : C) : X ≅ X
  /-- Naturality of the twist. -/
  twist_naturality {X Y : C} (f : X ⟶ Y) : f ≫ (twist Y).hom = (twist X).hom ≫ f
  /-- `θ_I = id_I`. -/
  twist_unit : (twist (𝟙_ C)).hom = 𝟙 (𝟙_ C)
  /-- Equation (3.3): `θ_{X ⊗ Y} = c_{Y,X} ∘ (θ_Y ⊗ θ_X) ∘ c_{X,Y}`. -/
  twist_tensor (X Y : C) :
    (twist (X ⊗ Y)).hom = (β_ X Y).hom ≫ ((twist Y).hom ⊗ₘ (twist X).hom) ≫ (β_ Y X).hom
  /-- Yanking (5.6): `Tr^X(c_{X,X}) = θ_X`. -/
  yanking (X : C) : trace X (β_ X X).hom = (twist X).hom
  /-- Yanking (5.6): `Tr^X(c_{X,X}⁻¹) = θ_X⁻¹`. -/
  yanking_inv (X : C) : trace X (β_ X X).inv = (twist X).inv

variable {C}

namespace BraidedTrace

variable (T : BraidedTrace C) (A : C)

/-- The twist `θ_A = Tr^A_L c_{A,A}` induced by a braided traced structure. That it is a balanced
structure, with inverse `twistInv`, is Remark 5.9 (via Lemma 5.8), stated downstream.

The page of Remark 5.9 (p. 38) prints a first twist and inverse pair written with the inverse
braiding, and then a second pair. We read this as a likely misprint: the first printed pair is the
pair of (5.5) (p. 37), not of the (5.4) it cites (p. 36), and it is the remark's second twist
with twist and inverse exchanged. `twist` and `twistInv` are the pair of (5.4), the equation the
remark cites; `twist'` and `twistInv'` are the second pair as printed.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.5, Remark 5.9
(p. 38).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
def twist : A ⟶ A := T.left.trace A (β_ A A).hom

/-- The inverse `θ_A⁻¹ = Tr^A_R c_{A,A}⁻¹` of the induced twist (a left inverse by (5.4),
p. 36). The page of Remark 5.9 prints a different expression for this inverse, which we read
as a likely misprint: it is the factor of (5.5), not of (5.4); see `twist`.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.5, Remark 5.9
(p. 38).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
def twistInv : A ⟶ A := T.right.trace A (β_ A A).inv

/-- The second induced twist `θ'_A = Tr^A_R c_{A,A}`, in general different from `twist`; the two
agree exactly when the yanking equation (5.6) holds.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.5, Remark 5.9
(p. 38).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
def twist' : A ⟶ A := T.right.trace A (β_ A A).hom

/-- The inverse `θ'_A⁻¹ = Tr^A_L c_{A,A}⁻¹` of the second induced twist (by (5.5)).
See more: Selinger, A survey of graphical languages for monoidal categories, §5.5, Remark 5.9
(p. 38).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
def twistInv' : A ⟶ A := T.left.trace A (β_ A A).inv

end BraidedTrace

/-- The left trace of a balanced traced category, defined from the right trace and the braiding:
for `f : X ⊗ A → X ⊗ B`, `Tr^X_L f = Tr^X_R (c_{X,B} ∘ f ∘ c_{X,A}⁻¹)` (the loop passes in front
of the strands `A` and `B`). That it is a left trace (with interchange, pivoting, the spherical
axiom and (5.4)) is Remark 5.14, stated downstream.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.6, p. 39, prose,
unnumbered.
Catalogue: qt-con-left-trace-defined-from-the-right-trace-in-a-balanced-traced. -/
def BalancedTrace.leftTrace (T : BalancedTrace C) (X : C) {A B : C} (f : X ⊗ A ⟶ X ⊗ B) :
    A ⟶ B :=
  T.trace X ((β_ X A).inv ≫ f ≫ (β_ X B).hom)

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- A *symmetric traced category* structure on a symmetric monoidal category: a right trace
satisfying the symmetric yanking axiom `Tr^X(c_{X,X}) = id_X`.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.7, Definition
([11, 10, 24]), unnumbered (p. 40).
Catalogue: qt-def-symmetric-traced-category-symmetric-monoidal-category-with-t. -/
structure SymmetricTrace extends RightTrace C where
  /-- Symmetric yanking: `Tr^X(c_{X,X}) = id_X`. -/
  yanking (X : C) : trace X (β_ X X).hom = 𝟙 X

/-- A *strict symmetric traced category* (a *biflow*): a symmetric traced structure satisfying
(5.7) `Tr^X(id_{A ⊗ X}) = id_A` for all objects `A`, `X`.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.7, Remark 5.24,
equation (5.7) (p. 41).
Catalogue: qt-def-strict-symmetric-traced-category. -/
structure StrictSymmetricTrace extends SymmetricTrace C where
  /-- Equation (5.7): `Tr^X(id_{A ⊗ X}) = id_A`. -/
  trace_id (A X : C) : trace X (𝟙 (A ⊗ X)) = 𝟙 A

end Symmetric

end CategoryTheory
