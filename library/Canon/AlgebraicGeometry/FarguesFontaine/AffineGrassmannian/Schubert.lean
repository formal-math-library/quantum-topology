import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian
import Canon.LinearAlgebra.RootSystem.Chamber
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

universe u v w

open CategoryTheory Opposite PeriodSheaf

noncomputable section

namespace CategoryTheory.PresheafOfGroups

variable {C : Type u} [Category.{v} C]

/-- A torsor under a presheaf of groups `𝒢` on a site `(C, J)`, in the cohomological sense: a
`J`-sheaf of sets `Q` with a left action of `𝒢` compatible with restriction, simply transitive
on each `Q(U)`, such that `Q` is locally nonempty. When `𝒢` is a `J`-sheaf this says that `Q`
is, locally for `J`, equivariantly isomorphic to `𝒢` acting on itself by left translation
(`SheafTorsor.locallyIsoSelf`, `SheafTorsor.ofLocallyIsoSelf`). The cohomological `G`-torsors
on `X` of the source are the case of the étale site of `X` and the sheaf of groups
`U ↦ G(𝒪(U))`.
See more: scholze-weinstein-berkeley, Appendix to Lecture 19, unnumbered
(p. 189, before Theorem 19.5.2).
Catalogue: nt-def-g-torsor. -/
structure SheafTorsor (J : GrothendieckTopology C) (𝒢 : Cᵒᵖ ⥤ GrpCat.{w}) where
  /-- The underlying presheaf of sets `Q`. -/
  obj : Cᵒᵖ ⥤ Type w
  isSheaf : Presheaf.IsSheaf J obj
  /-- The action of `𝒢(U)` on `Q(U)`. -/
  [mulAction : ∀ U, MulAction (𝒢.obj U) (obj.obj U)]
  map_smul {U V : Cᵒᵖ} (f : U ⟶ V) (g : 𝒢.obj U) (q : obj.obj U) :
    obj.map f (g • q) = (𝒢.map f).hom g • obj.map f q
  isPretransitive (U : Cᵒᵖ) : MulAction.IsPretransitive (𝒢.obj U) (obj.obj U)
  eq_one_of_smul_eq {U : Cᵒᵖ} (g : 𝒢.obj U) (q : obj.obj U) : g • q = q → g = 1
  locallyNonempty (X : C) : Sieve.generate (fun Y _ => Nonempty (obj.obj (op Y))) ∈ J X

attribute [instance] SheafTorsor.mulAction

end CategoryTheory.PresheafOfGroups

namespace AlgebraicGroup

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)

/-- The loop group at `U`: `LG(U) = G(B_dR(U))`; `Gr_G = LG / L⁺G`.
See more: scholze-weinstein-berkeley, §19.1, unnumbered (p. 170, prose).
Catalogue: nt-def-loop-group-2. -/
abbrev loopGroup : GrpCat.{u} := G.obj (CommAlgCat.of k (BdR θ ξ))

/-- The positive loop group at `U`: `L⁺G(U) = G(B_dR⁺(U))`, mapping to `LG(U)` by
`G(B_dR⁺ → B_dR)`.
See more: scholze-weinstein-berkeley, §19.1, unnumbered (p. 170, prose).
Catalogue: nt-def-loop-group-2. -/
abbrev positiveLoopGroup : GrpCat.{u} := G.obj (CommAlgCat.of k (BdRPlus θ))

/-- The Bruhat (dominance) order on cocharacters: `µ' ≤ µ` iff `µ - µ'` is a sum of positive
coroots from `Φ`, i.e. a nonnegative integer combination of them. `Φ` is free and the relation
lives on all of `Λ`: it is the printed Bruhat order only for `Φ` the positive coroots, on the
dominant cone (for `Λ = ℤ`, `Φ = {1, -1}` it relates everything).
See more: scholze-weinstein-berkeley, Definition 19.2.2.
Catalogue: nt-def-schubert-variety. -/
def BruhatLE {Λ : Type*} [AddCommGroup Λ] (Φ : Set Λ) (μ' μ : Λ) : Prop :=
  μ - μ' ∈ AddSubmonoid.closure Φ

variable {θ ξ}

variable (θ ξ)

/-- Auxiliary: the chains of the Demazure resolution for a free `ξ ∈ A`, not tied to `θ`:
`M_K ⊆ ⋯ ⊆ M₀ = B_dR⁺(U)ⁿ` (`K = max kᵢ`, `µ = (k₁, …, kₙ)`, `kᵢ ≥ 0`) with `ξ Mᵢ ⊆ Mᵢ₊₁ ⊆ Mᵢ`
and `Mᵢ / Mᵢ₊₁` finite projective over `B_dR⁺/ξ` of constant rank `#{j | kⱼ > i}`. `µ` need not
be sorted.
See more: scholze-weinstein-berkeley, Definition 19.3.1 (auxiliary; the printed notion is
`DemazureResolutionOfKer`).
Catalogue: nt-con-demazure-resolution. -/
structure DemazureResolution (n : ℕ) (μ : Fin n → ℕ) where
  /-- The lattice `Mᵢ ⊆ B_dR⁺(U)ⁿ`. -/
  lattice : Fin (Finset.univ.sup μ + 1) → Submodule (BdRPlus θ) (Fin n → BdRPlus θ)
  lattice_zero : lattice 0 = ⊤
  lattice_succ_le (i : Fin (Finset.univ.sup μ)) : lattice i.succ ≤ lattice i.castSucc
  isTorsionBy (i : Fin (Finset.univ.sup μ)) : Module.IsTorsionBySet (BdRPlus θ)
    (lattice i.castSucc ⧸ (lattice i.succ).comap (lattice i.castSucc).subtype)
    ↑(Ideal.span {algebraMap A (BdRPlus θ) ξ})
  finite_projective_rank (i : Fin (Finset.univ.sup μ)) :
    letI := (isTorsionBy i).module
    Module.Finite (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
        (lattice i.castSucc ⧸ (lattice i.succ).comap (lattice i.castSucc).subtype) ∧
      Module.Projective (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
        (lattice i.castSucc ⧸ (lattice i.succ).comap (lattice i.castSucc).subtype) ∧
      ∀ p : PrimeSpectrum (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}),
        Module.rankAtStalk
          (lattice i.castSucc ⧸ (lattice i.succ).comap (lattice i.castSucc).subtype) p =
            (Finset.univ.filter fun j => (i : ℕ) < μ j).card

/-- The Demazure resolution `G̃r^µ` of `Gr^{≤µ}` for `GL_n` at `U`, `µ = (k₁, …, kₙ)`, `kᵢ ≥ 0`,
for `ξ` a generator of `ker θ` whose image in `B_dR⁺(U)` is a non-zero-divisor, and `θ` onto, so
that `B_dR⁺(U)/ξ` is the printed `R^♯`: chains `M_K ⊆ ⋯ ⊆ M₀ = B_dR⁺(U)ⁿ` (`K = max kᵢ`) with
`ξ Mᵢ ⊆ Mᵢ₊₁ ⊆ Mᵢ` and `Mᵢ / Mᵢ₊₁` finite projective over `B_dR⁺/ξ` of constant rank
`#{j | kⱼ > i}`. `µ` need not be sorted. Not claimed: only the points at one `U` are rendered,
with no functoriality in `U` and no map to `Gr^{≤µ}`.
See more: scholze-weinstein-berkeley, Definition 19.3.1.
Catalogue: nt-con-demazure-resolution. -/
structure DemazureResolutionOfKer (_hξ : Ideal.span {ξ} = RingHom.ker θ)
    (_hreg : algebraMap A (BdRPlus θ) ξ ∈ nonZeroDivisors (BdRPlus θ))
    (_hθ : Function.Surjective θ) (n : ℕ) (μ : Fin n → ℕ) where
  /-- The chain `M_K ⊆ ⋯ ⊆ M₀`. -/
  toDemazureResolution : DemazureResolution θ ξ n μ

/-- The `m`-fold convolution affine Grassmannian at `U`: tuples `(gᵢ) ∈ LG(U)ᵐ`, `gᵢ` the
isomorphism `Pᵢ ≅ Pᵢ₋₁` over `B_dR` of trivial torsors (`P₀` trivial), modulo changing the
trivialisation of `Pᵢ` by `hᵢ ∈ L⁺G(U)`: `gᵢ ↦ hᵢ₋₁⁻¹ gᵢ hᵢ`, `h₀ = 1`.
See more: scholze-weinstein-berkeley, Definition 20.1.1.
Catalogue: nt-def-convolution-affine-grassmannian. -/
def ConvolutionAffineGrassmannian (m : ℕ) : Type u :=
  Quot fun g g' : Fin m → G.obj (CommAlgCat.of k (BdR θ ξ)) =>
    ∃ h : Fin m → G.obj (CommAlgCat.of k (BdRPlus θ)), ∀ i, g' i = ((G.map (bdRPlusToBdR k θ ξ)).hom
      ((Fin.cons 1 h : Fin (m + 1) → G.obj (CommAlgCat.of k (BdRPlus θ))) i.castSucc))⁻¹ *
        g i * (G.map (bdRPlusToBdR k θ ξ)).hom (h i)

variable {θ ξ}

end AlgebraicGroup
