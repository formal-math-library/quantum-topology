import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Monad.Adjunction

universe v u

open CategoryTheory

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- The `n`-skeleton comonad on simplicial objects: the comonad `skₙ = Lan_{iₙ} ∘ iₙ^*` induced by
the adjunction between left Kan extension along `iₙᵒᵖ : Δ≤nᵒᵖ ⥤ Δᵒᵖ` and `n`-truncation. Its
underlying endofunctor is Mathlib's `SimplicialObject.sk n`. Its counit `skₙ X ⟶ X` is the
inclusion of the `n`-skeleton, and its comultiplication `skₙ ⟶ skₙ skₙ` comes from the unit of
`Lan ⊣ iₙ^*`.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Recall 3.1,
Observation 3.9; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-con-n-skeleton. -/
noncomputable def skComonad (n : ℕ) [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension F] :
    Comonad (SimplicialObject C) :=
  (skAdj n).toComonad

/-- The `n`-coskeleton monad on simplicial objects: the monad `coskₙ = Ran_{iₙ} ∘ iₙ^*` induced by
the adjunction between `n`-truncation and right Kan extension along `iₙᵒᵖ : Δ≤nᵒᵖ ⥤ Δᵒᵖ`. Its
underlying endofunctor is Mathlib's `SimplicialObject.cosk n`. Its unit `X ⟶ coskₙ X` is the
canonical comparison map, and its multiplication `coskₙ coskₙ ⟶ coskₙ` comes from the counit of
`iₙ^* ⊣ Ran`.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Recall 3.1,
Observation 3.9; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-con-n-coskeleton. -/
noncomputable def coskMonad (n : ℕ) [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] :
    Monad (SimplicialObject C) :=
  (coskAdj n).toMonad

section

variable (n : ℕ)

/-- The underlying endofunctor of the `n`-skeleton comonad is Mathlib's `n`-skeleton `sk n`.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Recall 3.1,
Observation 3.9; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-con-n-skeleton. -/
@[simp]
lemma skComonad_toFunctor [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension F] :
    (skComonad (C := C) n).toFunctor = sk n :=
  rfl

/-- The counit of the `n`-skeleton comonad is the counit of Mathlib's adjunction `skAdj n`.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Recall 3.1,
Observation 3.9; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-con-n-skeleton. -/
@[simp]
lemma skComonad_ε [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension F] :
    (skComonad (C := C) n).ε = (skAdj n).counit :=
  rfl

/-- The underlying endofunctor of the `n`-coskeleton monad is Mathlib's `n`-coskeleton `cosk n`.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Recall 3.1,
Observation 3.9; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-con-n-coskeleton. -/
@[simp]
lemma coskMonad_toFunctor [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] :
    (coskMonad (C := C) n).toFunctor = cosk n :=
  rfl

/-- The unit of the `n`-coskeleton monad is the unit of Mathlib's adjunction `coskAdj n`.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Recall 3.1,
Observation 3.9; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-con-n-coskeleton. -/
@[simp]
lemma coskMonad_η [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] :
    (coskMonad (C := C) n).η = (coskAdj n).unit :=
  rfl

end

end CategoryTheory.SimplicialObject
