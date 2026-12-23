/-
Cofibrantly generated model categories, functorial fibrant replacement, and the Cofibration
Hypothesis for sets of maps.
-/
import Canon.CategoryTheory.SmallObject.RelativeSmall
import Canon.Topology.Homotopy.HCofibration
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Model structures with generators

* `HomotopicalAlgebra.ModelCategory.CofibrantGenerators`: small sets of maps which detect the
  fibrations and trivial fibrations by lifting, with small domains;
  `HomotopicalAlgebra.ModelCategory.IsCofibrantlyGenerated` asks for such sets in a bicomplete
  category.
* `HomotopicalAlgebra.FibrantReplacementFunctor`: a functorial fibrant replacement.
* `CategoryTheory.CofibrationHypothesis`: the hypothesis on a set of maps of a category over a
  category tensored over spaces which governs the cell objects built from it, with
  `CategoryTheory.IsCompactRelHCofibrations` for the objects mapping compactly into such cells.
-/

universe w w' v u v₁ u₁

namespace HomotopicalAlgebra

open CategoryTheory
open CategoryTheory.Limits CategoryTheory.MorphismProperty

/-- Generating cofibrations `I` and generating trivial cofibrations `J` of a model category:
small families whose right lifting classes are the trivial fibrations and the fibrations, and
whose domains are small relative to their cell complexes. -/
structure ModelCategory.CofibrantGenerators
    (C : Type u) [Category.{v} C] [ModelCategory C] where
  /-- the generating cofibrations -/
  I : MorphismProperty C
  /-- the generating trivial cofibrations -/
  J : MorphismProperty C
  isSmall_I : IsSmall.{w} I
  isSmall_J : IsSmall.{w} J
  rlp_J : MorphismProperty.rlp J = fibrations C
  rlp_I : MorphismProperty.rlp I = trivialFibrations C
  isSmallRelativeTo_I ⦃X Y : C⦄ (i : X ⟶ Y) (hi : I i) :
    IsSmallRelativeTo.{w} (transfiniteCompositions.{w} I.pushouts) X
  isSmallRelativeTo_J ⦃X Y : C⦄ (j : X ⟶ Y) (hj : J j) :
    IsSmallRelativeTo.{w} (transfiniteCompositions.{w} J.pushouts) X

/-- A model category is cofibrantly generated if it has all small limits and colimits and
admits generators `HomotopicalAlgebra.ModelCategory.CofibrantGenerators`. -/
class ModelCategory.IsCofibrantlyGenerated
    (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  hasLimits : HasLimitsOfSize.{w, w} C
  hasColimits : HasColimitsOfSize.{w, w} C
  nonempty_cofibrantGenerators :
    Nonempty (ModelCategory.CofibrantGenerators.{w} C)

/-- An endofunctor with fibrant values, equipped with a natural weak equivalence from the
identity. -/
structure FibrantReplacementFunctor (C : Type u) [Category.{v} C]
    [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C] where
  /-- the replacement -/
  functor : C ⥤ C
  /-- the comparison from an object to its replacement -/
  ι : 𝟭 C ⟶ functor
  isFibrant_obj : ∀ X : C, IsFibrant (functor.obj X)
  weakEquivalence_ι_app : ∀ X : C, WeakEquivalence (ι.app X)

end HomotopicalAlgebra

namespace CategoryTheory

open MonoidalCategory Limits
open scoped MonoidalLeftAction

variable {A : Type u} [Category.{v} A]
variable {C : Type u₁} [Category.{v₁} C] [MonoidalLeftAction TopCat.{w'} C]

/-- The Cofibration Hypothesis for a class `I` of maps of `A` over `U : A ⥤ C`: a cobase change
of a coproduct of maps of `I` becomes an h-cofibration under `U`, and `U` commutes with the
colimit of every sequence whose steps become h-cofibrations. -/
structure CofibrationHypothesis
    (U : A ⥤ C) (I : MorphismProperty A) : Prop where
  pushouts_coproducts_le :
    (MorphismProperty.coproducts.{w} I).pushouts ≤
      MorphismProperty.inverseImage (fun _ _ i ↦ IsHCofibration i) U
  preservesColimit : ∀ F : ℕ ⥤ A,
    (∀ n : ℕ, IsHCofibration (U.map (F.map (homOfLE n.le_succ)))) → PreservesColimit F U

/-- An object `Y` of a category tensored over spaces is weak Hausdorff if the spaces of maps to it
are: two families of maps `X ⟶ Y` over a compact Hausdorff space `K`, that is, maps `K ⊙ₗ X ⟶ Y`,
agree on a closed subset of `K`. -/
def _root_.ComplementaryLemmas.IsWeakHausdorff (Y : C) : Prop :=
  ∀ (X : C) (K : TopCat.{w'}) [CompactSpace K] [T2Space K] (f g : K ⊙ₗ X ⟶ Y),
    IsClosed {k : K | (TopCat.const k : 𝟙_ TopCat ⟶ K) ⊵ₗ X ≫ f = TopCat.const k ⊵ₗ X ≫ g}

/-- An object `X` of `A` is compact relative to the maps which become h-cofibrations if maps
out of `X` commute with the colimits of sequences of such maps between weak Hausdorff objects.
Mandell, May, Schwede and Shipley take a category enriched in compactly generated weak Hausdorff
spaces for `C`, so all their objects are weak Hausdorff. -/
def IsCompactRelHCofibrations
    (U : A ⥤ C) (X : A) : Prop :=
  ∀ F : ℕ ⥤ A,
    (∀ n : ℕ, IsHCofibration (U.map (F.map (homOfLE n.le_succ)))) →
      (∀ n : ℕ, ComplementaryLemmas.IsWeakHausdorff (U.obj (F.obj n))) →
        PreservesColimit F (coyoneda.obj (Opposite.op X))

end CategoryTheory
