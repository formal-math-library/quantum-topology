/-
The shuffle map of singular chains.
-/
import Canon.Lemmas.ChainFactorization.EilenbergZilber.Combinatorics
import Canon.Lemmas.ChainFactorization.EilenbergZilber.ShuffleSum
import Canon.Lemmas.ChainFactorization.EilenbergZilber.Simplices

/-!
# The shuffle map

The signed sum over shuffles is a natural chain map from the tensor product of the singular chains
of two spaces to those of their product, the cross product of Eilenberg and Zilber.

## Main definitions

* `ChainFactorization.EilenbergZilber.shuffleMap`: the shuffle map of singular chains.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite
open scoped TensorProduct

universe u

noncomputable section

namespace ChainFactorization.EilenbergZilber

variable {R : Type u} [CommRing R]

variable (R) in
/-- The Eilenberg–Zilber shuffle map `S_*X ⊗ S_*Y → S_*(X × Y)` of singular chains,
`σ ⊗ τ ↦ ∑_{(μ, ν)} sgn(μ, ν) (s_ν σ, s_μ τ)` over the shuffles `(μ, ν)`. -/
def shuffleMap (X Y : TopCat.{u}) :
    HomologicalComplex.tensorObj ((TopCat.singularChainComplex R).obj X)
        ((TopCat.singularChainComplex R).obj Y) ⟶
      (TopCat.singularChainComplex R).obj (TopCat.of (X × Y)) :=
  ezHom R (K := TopCat.toSSet.obj X) (L := TopCat.toSSet.obj Y)
    (M := TopCat.toSSet.obj (TopCat.of (X × Y))) (fun _ σ τ => TopCat.prodSimplex σ τ)
    (fun _ _ _ => rfl)

end ChainFactorization.EilenbergZilber

end
