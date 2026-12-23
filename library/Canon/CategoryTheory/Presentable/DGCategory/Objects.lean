import Canon.CategoryTheory.Presentable.DGCategory

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

section

universe w' u'

/-- A *DG category to first order* over coefficients `(V, μ)` (in the source `V = Vect_e`): a
presentable stable ∞-category with a left `V`-action `V × C → C` preserving small colimits in each
variable, the action and the tensor product of `V` being truncated at the first homotopies.

The truncation: `μ` and the action carry componentwise invertible associativity and unit
homotopies, coherent as far as `SSet.MonoidalData` and `SSet.MonoidalData.LeftAction` ask.  Higher
coherence is missing, so this is weaker than a module over a monoidal ∞-category, and the DG
categories of the source are only some of these.  The coefficients are any such `(V, μ)`; they are
not asked to be chain complexes.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §0.9.4, unnumbered.
Catalogue: rt-def-dg-category.

Convention: `μ` and the action carry invertible associativity and unit homotopies only, with no pentagon, triangle or higher coherence, so the source's DG categories are only some of these; the coefficients are any such `(V, μ)`, not chain complexes over a field. The coherent notion is `SSet.DGCatContOver`. -/
structure DGCat (V : SSet.{u'}) (μ : MonoidalData V) where
  /-- The underlying ∞-category. -/
  carrier : SSet.{u'}
  isPresentable : IsPresentable.{w'} carrier
  isStable : IsStable carrier
  /-- The `V`-module structure. -/
  action : μ.LeftAction carrier
  cocontinuous_left (c : carrier _⦋0⦌) :
    PreservesSmallColimits.{w'} (lift (𝟙 V) (const c) ≫ action.act)
  cocontinuous_right (v : V _⦋0⦌) :
    PreservesSmallColimits.{w'} (lift (const v) (𝟙 carrier) ≫ action.act)

end

end SSet
