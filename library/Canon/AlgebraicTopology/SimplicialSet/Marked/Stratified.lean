import Canon.AlgebraicTopology.SimplicialSet.Marked
import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated

universe u

open CategoryTheory Simplicial

namespace SSet.Stratified

/-- The forgetful functor `(−)₀ : sSet⁺ ⥤ sSet` to the underlying simplicial set.

Regime: every marked simplicial set `X : Stratified.{u}`, in any universe `u`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Notation 1.3.2; Ozornova–Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621; Nguyen, Covariant & Contravariant Homotopy
Theories, arXiv:1908.06879, 4.22.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set-2. -/
def forget : Stratified.{u} ⥤ SSet.{u} := { obj := toSSet, map := Hom.hom }

/-- `(−)♭ : sSet ⥤ sSet⁺`, the minimal marking `minimal X` (only the degenerate simplices thin, in
every positive dimension), acting on maps by the same simplicial map.

Regime: every simplicial set `X : SSet.{u}`, in any universe `u`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Notation 1.3.2; Ozornova–Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621; Nguyen, Covariant & Contravariant Homotopy
Theories, arXiv:1908.06879, 4.22.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set-2. -/
def minimalFunctor : SSet.{u} ⥤ Stratified.{u} where
  obj := minimal
  map f := ⟨f, fun _ _ h ↦ degenerate_app_apply h f⟩

/-- `(−)♯ : sSet ⥤ sSet⁺`, the maximal marking `maximal X` (every positive-dimensional simplex
thin), acting on maps by the same simplicial map.

Regime: every simplicial set `X : SSet.{u}`, in any universe `u`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Notation 1.3.2; Ozornova–Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621; Nguyen, Covariant & Contravariant Homotopy
Theories, arXiv:1908.06879, 4.22.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set-2. -/
def maximalFunctor : SSet.{u} ⥤ Stratified.{u} where
  obj := maximal
  map f := ⟨f, fun _ _ _ ↦ trivial⟩

/-- The core functor `sSet⁺ ⥤ sSet`: `X` goes to the underlying simplicial set of its `0`-core,
the subcomplex `coreSubcomplex 0 X` of the simplices all of whose positive-dimensional faces are
thin; a map acts by restriction.

Regime: every marked simplicial set `X : Stratified.{u}`, in any universe `u`; the core has every
vertex of `X`. On a `1`-trivial `X` the core is the edge core `SSet.Marked.core` of the thin
edges of `X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.2.5.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set-2. -/
def coreFunctor : Stratified.{u} ⥤ SSet.{u} := core 0 ⋙ forget

end SSet.Stratified
