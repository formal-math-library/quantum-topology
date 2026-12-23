import Canon.AlgebraicTopology.Spectrum.Diagram.ContinuousOnHoms
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.DayConvolution

universe v₁ v₂ v u₁ u₂ u

open CategoryTheory MonoidalCategory Limits
open scoped ExternalProduct

namespace CategoryTheory

namespace Functor

variable {D : Type u₁} [Category.{v₁} D] {V : Type u₂} [Category.{v₂} V] [MonoidalCategory V]

section Function

variable [MonoidalClosed V]

/-- The functor `W ↦ ((e', e) ↦ [Y(e'), W(e)])` from `D`-spaces to the diagrams
`Dᵒᵖ × D → V` whose end is the function object `DT(Y, W) = ∫_e [Y(e), W(e)]`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 21.1.
Catalogue: ht-con-day-convolution-external-form. -/
@[simps!]
def functionDiagram (Y : D ⥤ V) : (D ⥤ V) ⥤ Dᵒᵖ ⥤ D ⥤ V :=
  (whiskeringLeft₂ V).obj Y.op ⋙ (evaluation _ _).obj MonoidalClosed.internalHom

variable [∀ F : Dᵒᵖ ⥤ D ⥤ V, HasEnd F]

/-- The external function `D`-space `F̄(Y, Z)` of a `D`-space `Y` and a `(D × D)`-space `Z`:
`F̄(Y, Z)(d) = DT(Y, Z⟨d⟩) = ∫_e [Y(e), Z(d, e)]`, with `Z⟨d⟩(e) = Z(d, e)`, functorial in `d`
through `Z`. The external smash product `X ⊠ Y` is Mathlib's `externalProduct`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 21.1.
Catalogue: ht-con-day-convolution-external-form. -/
noncomputable def externalIhom (Y : D ⥤ V) (Z : D × D ⥤ V) : D ⥤ V :=
  curry.obj Z ⋙ Y.functionDiagram ⋙ endFunctor D V

variable [MonoidalCategory D]

/-- The internal function `D`-space `F(Y, Z) = F̄(Y, Z ∘ □)`:
`F(Y, Z)(d) = ∫_e [Y(e), Z(d □ e)]`, right adjoint to `- ∧ Y` (21.7).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 21.6.
Catalogue: ht-con-internal-function-d-space-and-the-closed-symmetric-monoidal. -/
noncomputable def dayConvolutionIhom (Y Z : D ⥤ V) : D ⥤ V :=
  Y.externalIhom (tensor D ⋙ Z)

end Function

section Convolution

variable [MonoidalCategory D] (X Y : D ⥤ V) [(tensor D).HasPointwiseLeftKanExtension (X ⊠ Y)]

/-- The Day convolution of functors `X`, `Y` on a category `D` without topology: the pointwise left
Kan extension of the external smash product `X ⊠ Y` along `□ : D × D → D`, so
`(X ∧ Y)(d) = colim_{(e □ f → d) ∈ □/d} X(e) ⊗ Y(f)`.
If `D` has discrete sets of morphisms, as for symmetric spectra, this is the internal smash product
of `D`-spaces (`SmashProduct.ofDiscreteTopology`). The source allows spaces of morphisms, and its
`D`-spaces are continuous functors. There the product is `SmashProduct`, and the present one is
wrong: for inner product spaces and their isometries it need not be continuous.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 21.4.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Example 2.11.
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
noncomputable abbrev dayConvolution : D ⥤ V :=
  (tensor D).pointwiseLeftKanExtension (X ⊠ Y)

end Convolution

section SmashProduct

variable [MonoidalCategory D] [∀ d e : D, TopologicalSpace (d ⟶ e)]
  [∀ a b : V, TopologicalSpace (a ⟶ b)] (X Y : D ⥤ V)

/-- An internal smash product `X ∧ Y` of continuous functors `X`, `Y` on a category `D` whose sets
of morphisms are spaces (`D`-spaces): the topological left Kan extension of the external smash
product `X ⊠ Y` along `□ : D × D → D`. The source characterises it by its universal property (21.5),
which is the definition here: maps from `X ∧ Y` to a continuous functor `Z` are the maps
`X ⊠ Y ⟶ Z ∘ □`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 21.4.
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
structure SmashProduct where
  /-- The functor `X ∧ Y`. -/
  obj : D ⥤ V
  /-- It is continuous. -/
  continuousOnHoms : obj.ContinuousOnHoms
  /-- The universal map `X(e) ⊗ Y(f) → (X ∧ Y)(e □ f)`. -/
  unit : X ⊠ Y ⟶ tensor D ⋙ obj
  /-- Every map `X ⊠ Y ⟶ Z ∘ □` with `Z` continuous factors through exactly one map
  `X ∧ Y ⟶ Z`. -/
  existsUnique_desc : ∀ Z : D ⥤ V, Z.ContinuousOnHoms → ∀ α : X ⊠ Y ⟶ tensor D ⋙ Z,
    ∃! φ : obj ⟶ Z, unit ≫ whiskerLeft (tensor D) φ = α

/-- Over a category with discrete sets of morphisms the Day convolution is the internal smash
product.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 21.4.
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
noncomputable def SmashProduct.ofDiscreteTopology [∀ d e : D, DiscreteTopology (d ⟶ e)]
    [(tensor D).HasPointwiseLeftKanExtension (X ⊠ Y)] : SmashProduct X Y where
  obj := X.dayConvolution Y
  continuousOnHoms := continuousOnHoms_of_discreteTopology _
  unit := (tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y)
  existsUnique_desc Z _ α := by
    let e := homEquivOfIsLeftKanExtension (X.dayConvolution Y)
      ((tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y)) Z
    refine ⟨e.symm α, e.apply_symm_apply α, fun φ h => ?_⟩
    rw [← h]
    exact (e.symm_apply_apply φ).symm

end SmashProduct

end Functor

namespace CommMon

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [(CommMon.forget C).IsRightAdjoint]

/-- The commutative-algebra monad `C` (on `D`-spectra, `C = (DS, ∧_S)`): the monad of the free
commutative monoid adjunction `Sym ⊣ forget`, `CX = Sym(X) = ∐_{i ≥ 0} X^(i)/Σᵢ` with
`X^(0) = S`; its algebras (`Monad.Algebra`) are the commutative `S`-algebras.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §15, unnumbered (p. 42,
prose, before Theorem 15.1).
Catalogue: ht-def-the-commutative-algebra-monad-c-on-d-spectra-s-algebra-termi. -/
noncomputable def symmetricAlgebraMonad : Monad C :=
  (Adjunction.ofIsRightAdjoint (CommMon.forget C)).toMonad

end CommMon

end CategoryTheory
