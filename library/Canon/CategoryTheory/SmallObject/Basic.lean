import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Comma.Over.Basic

namespace CategoryTheory

open Limits Opposite

universe w' w v u

variable {C : Type u} [Category.{v} C]

/-- An object `X` is `κ`-small, for a regular cardinal `κ`, if `Hom(X, -)` preserves
`μ`-composites for every regular cardinal `μ ≥ κ`. By a `μ`-composite we mean a colimit of a
chain `F : μ ⥤ C` that is continuous at limit ordinals.
Original citation: Riehl, Categorical Homotopy Theory, §12.2.
See more: Schwede and Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082;
Dugger, Combinatorial model categories have presentations, arXiv:math/0007068, Definition 2.2.
Catalogue: ht-def-small-object-relative-to-a-regular-cardinal. -/
def IsCardinalSmall (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop :=
  ∀ (μ : Cardinal.{w}) [Fact μ.IsRegular], κ ≤ μ → ∀ (F : μ.ord.ToType ⥤ C)
    [F.IsWellOrderContinuous], PreservesColimit F (coyoneda.obj (op X))

/-- An object `X` is compact (`ω`-small) if `Hom(X, -)` preserves the colimit of every
sequence `x₀ ⟶ x₁ ⟶ x₂ ⟶ ⋯` indexed by `ω = ℕ`. Then every map `X ⟶ colim xₙ` factors through
some stage. This is weaker than Mathlib's `IsFinitelyPresentable`, which asks for all filtered
colimits.
Original citation: Riehl, Categorical Homotopy Theory, §12.2.
See more: Schwede and Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082;
Dugger, Combinatorial model categories have presentations, arXiv:math/0007068, Definition 2.2.
Catalogue: ht-def-compact-object-omega-small. -/
def IsCompactObject (X : C) : Prop :=
  ∀ F : ℕ ⥤ C, PreservesColimit F (coyoneda.obj (op X))

namespace MorphismProperty

/-- A category `C` permits the small object argument for a class of maps `J` if `C` is
cocomplete, `J` is a set (`v`-small) and the domain of every map in `J` is compact.
Original citation: Riehl, Categorical Homotopy Theory, §12.2.
See more: Schwede and Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082;
Dugger, Combinatorial model categories have presentations, arXiv:math/0007068, Definition 2.2.
Catalogue: ht-def-k-permits-the-small-object-argument-for-j. -/
structure PermitsSmallObjectArgument (J : MorphismProperty C) : Prop where
  /-- The category is cocomplete. -/
  hasColimits : HasColimits C
  /-- `J` is a set of maps. -/
  isSmall : IsSmall.{v} J
  /-- The domain of every map of `J` is compact. -/
  isCompactObject_src ⦃A B : C⦄ (j : A ⟶ B) : J j → IsCompactObject A

/-- A pair of classes `(W₁, W₂)` is a cofibrantly generated weak factorization system if some
set `J` that permits the small object argument (with sets in universe `w`) has `W₂ = Jᴸ`, the
class of maps with the right lifting property against every map of `J`, and `W₁ = ᴸ(Jᴸ)`.
Original citation: Riehl, Categorical Homotopy Theory, Example 11.2.6.
See more: Ramero, ∞-Categories and Homotopical Algebra, 4.3.
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system. -/
@[pp_with_univ]
class IsCofibrantlyGenerated (W₁ W₂ : MorphismProperty C) : Prop where
  /-- A generating set `J` with `W₁ = ᴸ(Jᴸ)` and `W₂ = Jᴸ`. -/
  exists_generators : ∃ J : MorphismProperty C,
    HasSmallObjectArgument.{w} J ∧ J.rlp.llp = W₁ ∧ J.rlp = W₂

end MorphismProperty

namespace SmallObject

variable {I : Type w'} {A B : I → C} (j : ∀ a, A a ⟶ B a) [HasPushouts C]
  [HasCoproducts.{max w' v} C] {X Y : C} (f : X ⟶ Y)

/-- The `n`-th stage `Rⁿ f : xₙ ⟶ Y` of the small object argument for `f` against `j`, as an
object of `Over Y`. `R⁰ f` is defined as `f`, and `Rⁿ⁺¹ f` as the right factor of the step-one
factorization of `Rⁿ f`, formed by pushing out the coproduct of the maps `j a` over all squares
from some `j a` to `Rⁿ f`.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.2.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §4.1, (4.1) and following prose;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-con-small-object-argument-transfinite-construction. -/
noncomputable def omegaStage : ℕ → Over Y
  | 0 => Over.mk f
  | n + 1 => Over.mk (πFunctorObj j (omegaStage n).hom)

/-- The sequence `x₀ ⟶ x₁ ⟶ x₂ ⟶ ⋯` of the small object argument, with `x₀ = X`. The map
`xₙ ⟶ xₙ₊₁` is defined as the left factor `L(Rⁿ f)` of the step-one factorization of `Rⁿ f`.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.2.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §4.1, (4.1) and following prose;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-con-small-object-argument-transfinite-construction. -/
noncomputable def omegaChain : ℕ ⥤ C :=
  Functor.ofSequence (X := fun n ↦ (omegaStage j f n).left)
    fun n ↦ ιFunctorObj j (omegaStage j f n).hom

variable [HasColimitsOfShape ℕ C]

/-- The intermediate object `x_ω = colim xₙ` of the small object argument factorization.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.2.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §4.1, (4.1) and following prose;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-con-small-object-argument-transfinite-construction. -/
noncomputable def omegaObj : C := colimit (omegaChain j f)

/-- The left factor `X = x₀ ⟶ x_ω` of the small object argument factorization, the
`ω`-composite of the sequence `omegaChain j f`.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.2.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §4.1, (4.1) and following prose;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-con-small-object-argument-transfinite-construction. -/
noncomputable def ιOmegaObj : X ⟶ omegaObj j f := colimit.ι (omegaChain j f) 0

/-- The right factor `R^ω f : x_ω ⟶ Y` of the small object argument factorization. It is
induced by the maps `Rⁿ f : xₙ ⟶ Y`.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.2.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §4.1, (4.1) and following prose;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-con-small-object-argument-transfinite-construction. -/
noncomputable def πOmegaObj : omegaObj j f ⟶ Y :=
  colimit.desc (omegaChain j f)
    { pt := Y
      ι := NatTrans.ofSequence (fun n ↦ (omegaStage j f n).hom) fun n ↦
        ((congrArg (· ≫ (omegaStage j f (n + 1)).hom)
          (Functor.ofSequence_map_homOfLE_succ _ n)).trans
            (ιFunctorObj_πFunctorObj j (omegaStage j f n).hom)).trans (Category.comp_id _).symm }

end SmallObject

end CategoryTheory
