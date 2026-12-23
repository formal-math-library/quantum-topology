import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
/-!
# Localisations of symmetric monoidal ∞-categories

The Dwyer–Kan localisation of a symmetric monoidal ∞-category at a class of edges.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {O C : SSet.{u}}

/-- The *Dwyer–Kan localization* `C[W⁻¹]^⊗`: a categorical fibration
`C[W⁻¹]^⊗ ⟶ N(Fin∗)` with a map `i : C^⊗ ⟶ C[W⁻¹]^⊗` over `N(Fin∗)`, exhibiting
it as the localization at `W^⊗`.
The categorical fibration is rendered as an isofibration. The localization clause is stated in
homotopy-category form through `IsLocalizationAt`; between quasi-categories it is the universal
property of HA Definition 1.3.4.1, by
`InfinityCat.isLocalizationAt_iff_isEquivalence_restriction`.
That `total` is a quasi-category is the lemma
`SSet.SymmetricMonoidalLocalization.quasicategory_total`.
A term of this structure is one choice of localization. For symmetric monoidal `p` one exists
and any two are equivalent over `N(Fin∗)` up to natural equivalence.

See more: nikolaus-scholze-tc p.133
Convention: the map `p` is any map to `N(Fin∗)`; being symmetric monoidal is left to users as a hypothesis. A categorical fibration over `N(Fin∗)` is taken as an isofibration (equivalent by `FoundationalLemmas.Joyal.fibrations_iff_isIsofibration_finPointedNerve`). -/
structure SymmetricMonoidalLocalization (p : O ⟶ finPointedNerve.{u})
    (W : (underlyingCategory p) _⦋1⦌ → Prop) where
  /-- `C[W⁻¹]^⊗`. -/
  total : SSet.{u}
  /-- `C[W⁻¹]^⊗ ⟶ N(Fin∗)`. -/
  proj : total ⟶ finPointedNerve.{u}
  /-- `i : C^⊗ ⟶ C[W⁻¹]^⊗`. -/
  loc : O ⟶ total
  loc_proj : loc ≫ proj = p
  isIsofibration : IsIsofibration proj
  isLocalization : IsLocalizationAt (IsTensorWeakEquivalence p W) loc

end SSet
