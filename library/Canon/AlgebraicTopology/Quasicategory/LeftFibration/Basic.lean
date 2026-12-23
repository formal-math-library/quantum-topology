import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Left fibrations and the spaces of maps over a simplicial set

## Main definitions

* `SSet.leftFibrations`: the maps with the right lifting property against the left horns.
* `SSet.overSHom`: the simplicial set of maps over a base between two simplicial sets over it.
-/

namespace SSet

universe u

open CategoryTheory Simplicial MonoidalCategory

/-- The left horn inclusions `Λ[n, i] ⟶ Δ[n]`, `0 ≤ i < n`. These are the inner horn inclusions of
Mathlib and the inclusions of the horns `Λ[n, 0]` (`SSet.leftHornInclusions_eq_sup`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
inductive leftHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (hn : i < Fin.last (n + 1)) :
    leftHornInclusions Λ[n + 1, i].ι

/-- Left fibrations: right lifting property against the left horn inclusions. These are the inner
fibrations of Mathlib that also lift against the horns `Λ[n, 0]`
(`SSet.leftFibrations_iff_innerFibrations`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration.

See more: lurie-htt p.71 -/
def leftFibrations : MorphismProperty SSet.{u} := leftHornInclusions.rlp

variable {C : SSet.{u}}

/-- The mapping space of `SSet/C` from `p : X ⟶ C` to `q : Y ⟶ C`, as a subcomplex of
`sHom X Y`: the fibre of `sHom X Y ⟶ sHom X C` over the vertex `p`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
def overSHomFibre (X Y : Over C) : Subfunctor (SimplicialCategory.sHom X.left Y.left) where
  obj _ := {σ | ∀ m f, σ.app m f ≫ Y.hom.app m = X.hom.app m}
  map _ _ hσ _ _ := hσ _ _

/-- The mapping space `Map_C(X, Y)` of `SSet/C`, the fibre `overSHomFibre X Y` as a simplicial
set. It is the pullback of `Hom(X, Y) ⟶ Hom(X, C)` along the vertex of `Hom(X, C)` that is the map
`X ⟶ C`: `SSet.isPullback_overSHom`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.157.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.1 ;
lurie-htt p.88; Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500;
Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 2.1.6
Convention: the natural simplicial structure of simplicial sets over C, strict maps over C. -/
abbrev overSHom (X Y : Over C) : SSet.{u} := (overSHomFibre X Y).toFunctor

end SSet
