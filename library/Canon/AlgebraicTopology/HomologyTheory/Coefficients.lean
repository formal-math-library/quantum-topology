import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.AlgebraicTopology.Spectrum.Sequential
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.CategoryTheory.Filtered.Final

universe u v w

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

namespace TopCat

variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]

/-- The augmentation map `ε : S_0(X; R) → R` of the singular chains of a space `X` with
coefficients in `R`, `ε(Σ rᵢσᵢ) = Σ rᵢ`: the map out of the coproduct `S_0(X; R) = ∐_σ R`, over
the singular `0`-simplices `σ` of `X`, that is the identity of `R` on every summand. It vanishes
on boundaries and so passes to `ε_* : H_0(X; R) → R` (Mathlib's `TopCat.singularHomology₀ε`),
an isomorphism when `X` is path connected.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 68.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §41.3 (Definition before Lemma 41.4); §57.2
(4), p. 1401; Boardman, The Cone Operator in Singular Homology; Friedman, Singular intersection
homology, Definition 4.3.18.
Catalogue: ht-def-augmentation-map. -/
def singularChainAugmentation (R : C) (X : TopCat.{u}) :
    (((singularChainComplexFunctor C).obj R).obj X).X 0 ⟶ R :=
  Sigma.desc fun _ ↦ 𝟙 R

end TopCat
