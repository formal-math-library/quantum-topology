import Canon.AlgebraicTopology.Quasicategory.Presentable.TensorProduct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

section

universe w u

/-- The *Lurie tensor product* on `Pr^L`, its closed symmetric monoidal structure, given by
corepresenting objects: for presentable `C`, `D` a presentable `C ⊗ D` with a universal functor
`C × D ⟶ C ⊗ D` (`SSet.IsLurieTensorProduct`), and a unit `S` with an object corepresenting
evaluation (`SSet.IsLurieTensorUnit`). The tensor product of morphisms, the associativity, unit
and symmetry constraints and the internal hom `Fun^L(C, -)` are determined by these up to
equivalence.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (paragraphs opening the discussion of PrL).
See more: Groth, A short course on ∞-categories, Theorem 5.31.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 22, prose
(recalled before Definition 3.1.24).
Catalogue: ht-thm-symmetric-monoidal-structure-on-presentable-categories. -/
structure PrL.LurieTensorStructure where
  /-- The tensor product `C ⊗ D`. -/
  tensorObj : PrL.{w, u} → PrL.{w, u} → PrL.{w, u}
  /-- The universal functor `C × D ⟶ C ⊗ D`, `(c, d) ↦ c ⊠ d`. -/
  pair (X Y : PrL.{w, u}) : X.obj.obj ⊗ Y.obj.obj ⟶ (tensorObj X Y).obj.obj
  isLurieTensorProduct (X Y : PrL.{w, u}) : IsLurieTensorProduct.{w} (pair X Y)
  /-- The unit: the ∞-category of spaces `S` in the sources' regime `u ≥ w + 1`; at `u = w`,
  where presentable objects are (up to equivalence) complete lattices, `Δ[1]` at its top vertex. -/
  unit : PrL.{w, u}
  /-- The object of the unit corepresenting evaluation (the point of `S`). -/
  unitObj : unit.obj.obj _⦋0⦌
  isLurieTensorUnit : IsLurieTensorUnit.{w} unitObj

end

end SSet
