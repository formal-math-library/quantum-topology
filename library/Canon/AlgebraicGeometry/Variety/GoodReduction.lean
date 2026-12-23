import Canon.AlgebraicGeometry.DeRham.Comparison
import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Canon.NumberTheory.GaloisRepresentation.Purity.EtaleAction
import Canon.NumberTheory.PAdicHodge.SemistableComparison
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] {K : Type u} [Field K] [Algebra R K] {X : Scheme.{u}}

/-- An integral model of a `K`-scheme `f : X ⟶ Spec K` (a model over `R = O_K`): a proper
`R`-scheme `𝒳` together with an isomorphism of `K`-schemes from its generic fibre
`𝒳 ⊗_R K = 𝒳 ×_{Spec R} Spec K` onto `X`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.1.4, unnumbered (p. 172).
Catalogue: nt-def-integral-model-2. -/
structure IntegralModel (f : X ⟶ Spec (.of K)) where
  /-- The scheme `𝒳` over `R`. -/
  model : Scheme.{u}
  /-- The structure morphism `𝒳 ⟶ Spec R`. -/
  hom : model ⟶ Spec (.of R)
  /-- `𝒳` is proper over `R`. -/
  isProper : IsProper hom
  /-- The isomorphism from the generic fibre `𝒳 ⊗_R K` onto `X`. -/
  genericFiberIso : pullback hom (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ X
  /-- The isomorphism is one of `K`-schemes. -/
  genericFiberIso_hom_comp : genericFiberIso.hom ≫ f = pullback.snd _ _

/-- A `K`-variety `X` has good reduction (over `R = O_K`) if it has an integral model which is
smooth over `R`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.1.4, unnumbered (p. 172).
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Corollary 4.7; Poonen,
Lectures on rational points on curves, Definition 1.7.9; Morel, Shimura varieties, arXiv:2310.16184.
Catalogue: nt-def-good-reduction-3. -/
def HasGoodReduction (f : X ⟶ Spec (.of K)) : Prop :=
  ∃ 𝒳 : IntegralModel R f, Smooth 𝒳.hom

/-- A `K`-variety `X` has potentially good reduction if for some finite extension `L ⊆ K̄` of `K`
the base change `X_L = X ⊗_K L` has good reduction over `O_L`, the integral closure of `R` in `L`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.1.5, unnumbered (p. 173).
Catalogue: nt-def-potentially-good-reduction-2. -/
def HasPotentiallyGoodReduction (f : X ⟶ Spec (.of K)) : Prop :=
  ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
    HasGoodReduction (integralClosure R L)
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L))))

variable {R} (p : ℕ) [Fact p.Prime]

attribute [local instance] HasDerivedCategory.standard

/-- The filtered de Rham cohomology and the `p`-adic étale cohomology of a proper smooth
`K`-variety `f : X ⟶ Spec K`, in each degree `m`:
* the `K`-vector space `H^m_dR(X)`, the hypercohomology of the algebraic de Rham complex
  `Ω^•_{X/K}`, with its Hodge filtration;
* the representation of `G_K = Gal(K̄/K)` on the `ℚ_p`-vector space `H^m_ét(X_K̄, ℚ_p)`, on which an
  automorphism of `K̄` acts by the pullback along the automorphism of `X_K̄` which it gives.

Each of them is determined by `X` up to isomorphism. Here `K` is any field; the source takes a
`p`-adic field. For `X` proper and smooth these spaces are finite-dimensional and `G_K` acts
continuously; these are theorems and no part of the definition.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.1.1, unnumbered (p. 171).
Catalogue: nt-con-filtered-de-rham-cohomology-and-p-adic-tale-cohomology-of-a. -/
structure DeRhamEtaleCohomology (f : X ⟶ Spec (.of K)) [IsProper f] [Smooth f] where
  /-- The de Rham complex `Ω^•_{X/K}`. -/
  deRhamComplex : Scheme.DeRhamComplex f
  /-- The de Rham cohomology `H^m_dR(X)`. -/
  deRham : ℕ → ModuleCat.{u + 1} K
  /-- It is the hypercohomology of the de Rham complex. -/
  deRhamEquiv : ∀ m, deRham m ≃ₗ[K] deRhamComplex.cohomology m
  /-- The Hodge filtration `Fil^i H^m_dR(X)`. -/
  hodgeFil : ∀ m, ℤ → Submodule K (deRham m)
  /-- The step `Fil^i` is the image of the hypercohomology of the part of the de Rham complex in
  degrees `≥ i`; it is everything for `i ≤ 0`. -/
  map_hodgeFil : ∀ m i, (hodgeFil m i).map (deRhamEquiv m).toLinearMap =
    deRhamComplex.hodgeFiltration i.toNat m
  /-- The étale cohomology `H^m_ét(X_K̄, ℚ_p)` with the action of `G_K`. -/
  etale : ℕ → Rep.{u} ℚ_[p] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  /-- It is the representation of `G_K` by pullbacks. -/
  etaleIso : ∀ m, etale m ≅ .of (ComplementaryLemmas.EtaleAction.galoisRep f p m)

end AlgebraicGeometry
