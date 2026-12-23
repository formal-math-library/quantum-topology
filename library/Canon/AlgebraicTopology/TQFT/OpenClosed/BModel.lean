import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Complex.Basic

open CategoryTheory Limits Abelian

universe w u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- A vector bundle on `X`: an `𝒪_X`-module that is locally free and of finite type (locally
free of finite rank); the zero module is one (rank `0`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, eqs. 6.12-6.13.
Catalogue: qt-def-the-ext-category-v-x-of-vector-bundles-on-x. -/
def IsVectorBundle : ObjectProperty X.Modules := fun E =>
  SheafOfModules.IsLocallyFree E ∧ SheafOfModules.IsFiniteType.{u} E

/-- The objects of `V_X`: the vector bundles on `X`, with `𝒪_X`-linear maps between them.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, eqs. 6.12-6.13.
Catalogue: qt-def-the-ext-category-v-x-of-vector-bundles-on-x. -/
abbrev VectorBundle : Type _ := (IsVectorBundle X).FullSubcategory

variable [HasExt.{w} X.Modules]

/-- The Frobenius structure of the Ext-category `V_X` of dimension `d`: the morphisms of degree
`n` from `E` to `F` are `O_EF^n = Ext^n_X(E, F)`, composed by the Yoneda product, and
`θ_E : Ext^d(E, E) → ℂ` is the trace of degree `-d` (`θ_E(Ψ) = ∫_X Tr(Ψ) ∧ Ω`). It is
graded-symmetric, `θ_E(b ∘ a) = (-1)^{ij} θ_F(a ∘ b)`, and the pairing
`Ext^i(E, F) × Ext^{d-i}(F, E) → ℂ` is non-degenerate (Serre duality with `K_X ≅ 𝒪_X`).
The traces are additive law-carrying data, not the integral. By Serre duality the families
`θ^Ω` coming from some `Ω` are exactly the non-degenerate ones that are (1) `ℂ`-linear and
(2) of the form `θ_E = θ_𝒪 ∘ Tr_E` with `Tr_E : Ext^d(E, E) → Ext^d(𝒪, 𝒪)`; neither (1) nor (2)
is imposed here (no `Linear ℂ` instance on `X.Modules` is built, so `Ext` carries no
`ℂ`-module structure). Composing every `θ_E` with an injective additive `φ : ℂ → ℂ` (complex
conjugation, a non-`ℂ`-linear `ℚ`-linear map) gives another `ExtCategoryTrace`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, eqs. 6.12-6.13.
Catalogue: qt-def-the-ext-category-v-x-of-vector-bundles-on-x. -/
structure ExtCategoryTrace (d : ℕ) where
  /-- The trace `θ_E : Ext^d_X(E, E) → ℂ`. -/
  trace : ∀ E : X.VectorBundle, Ext.{w} E.obj E.obj d →+ ℂ
  /-- Graded symmetry of the trace pairing. -/
  trace_comp_comm : ∀ {E F : X.VectorBundle} {i j : ℕ} (a : Ext.{w} E.obj F.obj i)
    (b : Ext.{w} F.obj E.obj j) (h : i + j = d),
    trace E (a.comp b h) = (-1 : ℂ) ^ (i * j) * trace F (b.comp a (by omega))
  /-- Non-degeneracy: `a` pairing to zero with all of `Ext^{d-i}(F, E)` is zero. -/
  nondegenerate : ∀ {E F : X.VectorBundle} {i j : ℕ} (a : Ext.{w} E.obj F.obj i)
    (h : i + j = d), (∀ b : Ext.{w} F.obj E.obj j, trace E (a.comp b h) = 0) → a = 0

variable {X}

/-- The first-jet sequence `0 → E ⊗ T*_X → J¹E → E → 0` of an `𝒪_X`-module `E`, as a short exact
sequence whose kernel `twist` stands for `E ⊗ T*_X` and middle term `jet` for `J¹E`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, unnumbered,
p. 44 prose and footnote 16.
Catalogue: qt-def-atiyah-class. -/
structure JetSequence (E : X.Modules) where
  /-- `E ⊗ T*_X`. -/
  twist : X.Modules
  /-- `J¹E`. -/
  jet : X.Modules
  /-- `E ⊗ T*_X → J¹E`. -/
  ι : twist ⟶ jet
  /-- `J¹E → E`, the 0-jet. -/
  π : jet ⟶ E
  /-- `ι ≫ π = 0`. -/
  zero : ι ≫ π = 0
  /-- The sequence is short exact. -/
  shortExact : (ShortComplex.mk ι π zero).ShortExact

/-- The Atiyah class `a_E ∈ Ext^1_X(E, E ⊗ T*_X)`: the class of the first-jet extension. It
vanishes exactly when `J¹E → E` splits, i.e. when `E` has a connection. As `JetSequence` does not
pin its terms, this is the class of whatever extension `S` is (so `a_𝒪 = 0` is not a theorem).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, unnumbered,
p. 44 prose and footnote 16.
Catalogue: qt-def-atiyah-class. -/
noncomputable def JetSequence.atiyahClass {E : X.Modules} (S : JetSequence E) :
    Ext.{w} E S.twist 1 :=
  S.shortExact.extClass

/-- The endomorphism `e_η = ι_η(a_E) ∈ Ext^{1+q}(E, E)` obtained by contracting the Atiyah class
with `η ∈ Ext^q(E ⊗ T*_X, E)`; for a holomorphic vector field `ξ` (`q = 0`),
`η = Ext.mk₀ (1_E ⊗ ι_ξ)` and `e_ξ ∈ Ext^1(E, E)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, unnumbered,
p. 44 prose.
Catalogue: qt-con-endomorphisms-of-e-from-contracting-powers-of-the-atiyah-cla. -/
noncomputable def JetSequence.contract {E : X.Modules} (S : JetSequence E) {q : ℕ}
    (η : Ext.{w} S.twist E q) : Ext.{w} E E (1 + q) :=
  S.atiyahClass.comp η rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

/-- The B-model of a complex variety `X` of dimension `d` with trivialised canonical bundle:
`X → Spec ℂ` smooth of relative dimension `d` and proper, with the Frobenius structure of the
Ext-category `V_X` that `Ω` induces (its boundary conditions are the vector bundles on `X`).
`X` is nonempty (the empty scheme is smooth and proper of every relative dimension) but may be
disconnected. The `N = 2` sigma model itself is not a mathematical object; this is its
topological content on the open sector only: no closed state space `H^{0,*}(X; Λ* T_X)`, no
open-closed maps, and `Ω` replaced by the traces it induces.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, unnumbered,
p. 43 prose.
Catalogue: qt-def-b-model-topological-string-theory. -/
structure BModel (X : Scheme.{0}) [HasExt.{w} X.Modules] (d : ℕ) where
  /-- The structure morphism `X → Spec ℂ`. -/
  toSpec : X ⟶ Spec (CommRingCat.of ℂ)
  /-- `X` is nonempty. -/
  nonempty : Nonempty X
  /-- `X` is smooth of dimension `d` over `ℂ`. -/
  smoothOfRelativeDimension : SmoothOfRelativeDimension d toSpec
  /-- `X` is proper over `ℂ` (needed for `∫_X`). -/
  isProper : IsProper toSpec
  /-- The traces `θ_E` induced by `Ω`. -/
  frobenius : ExtCategoryTrace X d

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- A stand-in for the enlarged category of the B-model: the objects of `D(𝒪_X-Mod)` isomorphic to
a bounded complex of vector bundles on the scheme `X` (the complexes `E*` by which the source
resolves a coherent sheaf).
In §6.3, p. 44 (with `A = Ω^{0,*}(X)`), the source defines the enlarged category as the category
of finitely generated projective dg `A`-modules, and then explains how a complex of vector bundles
resolving a coherent sheaf gives such a module. That definition is NOT formalised: no dg algebra
`Ω^{0,*}(X)` and no dg module over it is declared in this library. This declaration is a stand-in
for it: its objects are the bounded complexes of vector bundles, which the source feeds into the
construction of such modules, taken up to isomorphism in the derived category, on any scheme `X`.
The source does not specify the length of the complex; that the complex is bounded
(`IsStrictlyGE a`, `IsStrictlyLE b`) is imposed by this library.
No comparison of this subcategory with the source's category of dg modules is a declaration of
this library, and a result of the source about the enlarged category is not a result about this
declaration.
INFORMAL CONSEQUENCE, not formalised: the last sentence of the passage is a gloss on
the result (hedged with "essentially"), not the definition; it is not formalised, because the
category it speaks of (that of the dg modules) is not declared. The library's `D^b(Coh X)` is
another declaration, `Scheme.boundedCoherent` (bounded cohomology with finitely presented
cohomology sheaves): a different object property of the same derived category.
A remark, not proved in this library: the two properties are expected to agree on a regular
noetherian scheme with enough vector bundles (a smooth quasi-projective variety) and to differ on
singular schemes; that agreement is a statement not posed here.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, unnumbered,
p. 44 prose.
Catalogue: qt-con-bounded-derived-category-of-coherent-sheaves. -/
def boundedVectorBundleComplexes : ObjectProperty (DerivedCategory X.Modules) := fun K =>
  ∃ (L : CochainComplex X.Modules ℤ) (a b : ℤ), L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
    (∀ n, X.IsVectorBundle (L.X n)) ∧ Nonempty (K ≅ DerivedCategory.Q.obj L)

/-- The stand-in `boundedVectorBundleComplexes` for the enlarged category, as a full subcategory
of `D(𝒪_X-Mod)`: bounded complexes of vector bundles, not the page's finitely generated projective
dg `Ω^{0,*}(X)`-modules, which are not declared (see `boundedVectorBundleComplexes`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.3, unnumbered,
p. 44 prose.
Catalogue: qt-con-bounded-derived-category-of-coherent-sheaves. -/
abbrev BoundedVectorBundleComplexes : Type _ := (boundedVectorBundleComplexes.{w} X).FullSubcategory

end AlgebraicGeometry.Scheme
