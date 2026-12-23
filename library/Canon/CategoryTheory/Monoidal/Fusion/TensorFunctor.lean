import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.FPDimension
import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Mathlib.CategoryTheory.Retract

noncomputable section

universe w w₁ w₂ v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C]





variable (C) in
/-- A fusion category is trivial if `O(C)` has one element, the class of `𝟙`: `𝟙` is simple
and every simple object is isomorphic to `𝟙`. The predicate is typed for any preadditive
monoidal category, wider than the source, where it is defined only for fusion categories; users
must carry the fusion hypothesis themselves. The equivalence `C ≃ Vec` holds only when `C` is
a fusion category.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.1, unnumbered.
Catalogue: qt-def-trivial-fusion-category. -/
def IsTrivialFusionCategory [Preadditive C] [MonoidalCategory C] : Prop :=
  Simple (𝟙_ C) ∧ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)

namespace MonoidalCategory

variable [Preadditive C] [MonoidalCategory C]

/-- A grading of a fusion category `C` by a group `G`: a degree `deg : O(C) → G` with
`deg Z = deg X · deg Y` whenever the simple `Z` is a summand of `X ⊗ Y`.
The structure is typed wider than the source: `C` is only preadditive monoidal, not assumed
fusion. That `Z` occurs in `X ⊗ Y` is read as: `Z` is a retract (direct summand) of `X ⊗ Y`.
Off semisimple `C` a composition factor of `X ⊗ Y` need not be a summand, and the condition
constrains only summands. Users must carry the fusion hypothesis themselves.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.3, unnumbered.
Catalogue: qt-def-grading-of-a-fusion-category. -/
structure FusionGrading (G : Type w) [Group G] (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] where
  /-- The degree of a simple class. -/
  deg : SimpleClass C → G
  deg_mul (X Y Z : SimpleClass C) :
    Nonempty (Retract Z.1.out (X.1.out ⊗ Y.1.out)) → deg Z = deg X * deg Y

namespace FusionGrading

variable {G : Type w} [Group G] (γ : FusionGrading G C)

/-- Gradings `d₁ : O(C) → G₁` and `d₂ : O(C) → G₂` are equivalent if `d₂ = f ∘ d₁` for some
isomorphism of groups `f : G₁ ≃* G₂`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.3, unnumbered.
Catalogue: qt-def-equivalent-gradings. -/
def Equivalent {G₁ : Type w₁} {G₂ : Type w₂} [Group G₁] [Group G₂] (γ₁ : FusionGrading G₁ C)
    (γ₂ : FusionGrading G₂ C) : Prop :=
  ∃ f : G₁ ≃* G₂, ∀ Z : SimpleClass C, γ₂.deg Z = f (γ₁.deg Z)

end FusionGrading

end MonoidalCategory

namespace BraidedCategory

variable (k : Type w) [Field k] [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

open Classical in
/-- The scalar `s ∈ k×` with `c_{Y,X} ∘ c_{X,Y} = s · id_{X ⊗ Y}` (junk `1` if there is none).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, equation (47).
Catalogue: qt-def-canonical-pairing-between-invertible-objects-and-the-univers. -/
def doubleBraidingScalar (X Y : C) : kˣ :=
  if h : ∃ s : kˣ, (β_ X Y).hom ≫ (β_ Y X).hom = (s : k) • 𝟙 (X ⊗ Y) then h.choose else 1

end BraidedCategory

end CategoryTheory
