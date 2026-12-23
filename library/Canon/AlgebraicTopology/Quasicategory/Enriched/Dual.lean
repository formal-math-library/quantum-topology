import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Bimodule
import Canon.Export.Higher.RelativeNerve
import Canon.InfinityCat.EquivalenceOver

/-!
# The Cartesian fibration dual to a monoidal ∞-category

A monoidal ∞-category is a coCartesian fibration `V^⊗ → Δᵒᵖ`, so it corresponds to a functor from
`Δᵒᵖ` to ∞-categories. The same functor also corresponds to a Cartesian fibration `V^{∨⊗} → Δ`. Its
objects are the tuples `(V_1, …, V_n)` of objects of `V`, and the V-∞-categories embed into the
presheaves on it.

## Main definitions

* `SSet.DualCartesianFibration`: the Cartesian fibration `V^{∨⊗} → Δ`.
-/

universe u

open CategoryTheory Simplicial
open Export (relativeNerve)

noncomputable section

namespace SSet

variable {V : SSet.{u}}

/-- A Cartesian fibration `V^{∨⊗} → Δ` corresponding to the same functor `F : Δᵒᵖ → Cat∞` as the
coCartesian fibration `V^⊗ → Δᵒᵖ`. Its fibre over `[n]` is that of `V^⊗`, the ∞-category of tuples
`(V_1, …, V_n)` of objects of `V`, and only the direction over `Δ` is changed.

The functor `F` is a strict diagram of ∞-categories. The coCartesian fibration of `F` is its
relative nerve. The Cartesian fibration of `F` is the opposite of the relative nerve of the diagram
of the opposite ∞-categories, which lies over `N(Δᵒᵖ)ᵒᵖ = N(Δ)`. Equivalences over the base exist
only between inner fibrations, so these two conditions make the values of `F` ∞-categories,
`V^⊗ → Δᵒᵖ` a coCartesian fibration and `V^{∨⊗} → Δ` a Cartesian one.

See more: gepner-haugseng-enriched p.18 ; gepner-haugseng-enriched p.48
Convention: `V^⊗` is any coCartesian fibration over `Δᵒᵖ`; the source takes `V` monoidal. -/
structure DualCartesianFibration (q : V ⟶ deltaOpNerve.{u}) where
  /-- The total space `V^{∨⊗}`. -/
  {total : SSet.{u}}
  /-- The projection `V^{∨⊗} → Δ`. -/
  proj : total ⟶ (deltaOpNerve.{u}).op
  /-- The functor `F : Δᵒᵖ → Cat∞`. -/
  functor : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u}
  /-- The equivalence over `Δᵒᵖ` from `V^⊗` to the coCartesian fibration of `F`. -/
  toNerve : V ⟶ relativeNerve functor
  isEquivalenceOver_toNerve : InfinityCat.IsEquivalenceOver q
    (relativeNerve.proj functor ≫ deltaOpNerveOfAsSmall) toNerve
  /-- The equivalence over `Δ` from `V^{∨⊗}` to the Cartesian fibration of `F`. -/
  dualToNerve : total ⟶ (relativeNerve (functor ⋙ opFunctor)).op
  isEquivalenceOver_dualToNerve : InfinityCat.IsEquivalenceOver proj
    (opFunctor.map (relativeNerve.proj (functor ⋙ opFunctor) ≫ deltaOpNerveOfAsSmall)) dualToNerve

end SSet
