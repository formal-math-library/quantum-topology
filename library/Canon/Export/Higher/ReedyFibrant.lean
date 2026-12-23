import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace

/-!
# Reedy fibrant simplicial spaces
-/

universe u

open CategoryTheory

namespace Export

/-- A simplicial space is *Reedy fibrant* if each of its matching maps, from `X_n` to its limit
weighted by the boundary of `Δ[n]`, exists and is a Kan fibration.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.559.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2, paragraph before
Proposition 2.5 -/
def IsReedyFibrant (X : SimplicialObject SSet.{u}) : Prop :=
  X.IsReedyFibrantFor SSet.modelCategoryQuillen.J.{u}.rlp

end Export
