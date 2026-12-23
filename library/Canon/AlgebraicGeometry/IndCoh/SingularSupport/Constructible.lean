import Canon.AlgebraicGeometry.IndCoh.SingularSupport
import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Codifferential
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Singular support of constructible sheaves on affine schemes that need not be smooth

Let `Y` be an affine scheme of finite type over `ℂ`. The singular support of a constructible complex
on `Y(ℂ)` is read off from the closed embeddings of `Y` in affine spaces: it is the set of covectors
of `Y` whose inverse image is the micro-support of the direct image.
-/

universe w u

open CategoryTheory MvPolynomial Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.AffineScheme

open AlgebraicGeometry (conormal)

variable {σ τ : Type u} (I : Ideal (MvPolynomial σ ℂ))

/-- The complex points of `Y = V(I) ⊆ 𝔸^σ`, with the topology of `ℂ^σ`. -/
abbrev complexPoints : TopCat.{u} := TopCat.of (zeroLocus ℂ I)

/-- The subsets of `Y(ℂ)` that are locally closed in the Zariski topology. -/
def zariskiLocallyClosed : Set (Set (complexPoints I)) :=
  {S | ∃ J K : Ideal (MvPolynomial σ ℂ), S = {y | y.1 ∈ zeroLocus ℂ J \ zeroLocus ℂ K}}

/-- The category `Shv(Y)^constr` of bounded complexes of sheaves of `e`-vector spaces on
`Y(ℂ)` with cohomology constructible for a finite partition in Zariski-locally closed subsets. -/
abbrev ConstructibleComplex (e : Type u) [Field e]
    [HasDerivedCategory.{w} ((complexPoints I).Sheaf (ModuleCat.{u} e))] : Type _ :=
  (TopCat.Sheaf.IsAnalyticConstructible (k := e) (zariskiLocallyClosed I)).FullSubcategory

/-- The map `Y(ℂ) → ℂ^τ` with coordinates the polynomials `φ t`. -/
def pointMap (φ : τ → MvPolynomial σ ℂ) : complexPoints I ⟶ TopCat.of (τ → ℂ) :=
  TopCat.ofHom ⟨fun y t => eval y.1 (φ t), continuous_pi fun t =>
    (MvPolynomial.continuous_eval (φ t)).comp continuous_subtype_val⟩

/-- The functions `φ t` embed `Y` in `𝔸^τ` as a closed subscheme, that is, they generate the
algebra of functions on `Y`. -/
def IsAffineEmbedding (φ : τ → MvPolynomial σ ℂ) : Prop :=
  Function.Surjective ((Ideal.Quotient.mkₐ ℂ I).comp (aeval φ))

theorem isClosed_zeroLocus : IsClosed (zeroLocus ℂ I) := by
  rw [show zeroLocus ℂ I = ⋂ p ∈ I, {x | eval x p = 0} by ext; simp [aeval_eq_eval]]
  exact isClosed_biInter fun p _ => isClosed_eq (continuous_eval p) continuous_const

variable {I}

/-- An embedding of `Y` in `𝔸^τ` has a polynomial inverse on its image. -/
theorem IsAffineEmbedding.exists_inverse {φ : τ → MvPolynomial σ ℂ} (h : IsAffineEmbedding I φ) :
    ∃ ψ : σ → MvPolynomial τ ℂ, ∀ (y : zeroLocus ℂ I) i, eval (pointMap I φ y) (ψ i) = y.1 i := by
  choose ψ hψ using fun i => h (Ideal.Quotient.mk I (X i))
  refine ⟨ψ, fun y i => ?_⟩
  have h1 : aeval φ (ψ i) - X i ∈ I := Ideal.Quotient.eq.1 (hψ i)
  have h2 := y.2 _ h1
  rwa [map_sub, aeval_X, sub_eq_zero, comp_aeval_apply] at h2

theorem IsAffineEmbedding.isClosedEmbedding {φ : τ → MvPolynomial σ ℂ}
    (h : IsAffineEmbedding I φ) : IsClosedEmbedding (pointMap I φ) := by
  obtain ⟨ψ, hψ⟩ := h.exists_inverse
  have hg : Continuous fun v : τ → ℂ => fun i => eval v (ψ i) :=
    continuous_pi fun i => continuous_eval (ψ i)
  have hgf : (fun v : τ → ℂ => fun i => eval v (ψ i)) ∘ pointMap I φ = Subtype.val :=
    funext fun y => funext (hψ y)
  have hv := (isClosed_zeroLocus I).isClosedEmbedding_subtypeVal
  exact .of_continuous_injective_isClosedMap (pointMap I φ).hom.continuous
    (Function.Injective.of_comp (f := fun v : τ → ℂ => fun i => eval v (ψ i))
      (hgf ▸ Subtype.val_injective))
    (isProperMap_of_comp_of_t2 (pointMap I φ).hom.continuous hg (hgf ▸ hv.isProperMap)).isClosedMap

/-- The map `dj* : T*_{j(y)} 𝔸^τ → T*_y Y` of `j = (φ t)ₜ`, where `T*_{j(y)} 𝔸^τ` is `ℂ^τ`
and `T*_y Y` is the quotient of `ℂ^σ` by the conormal space: it takes `ξ` to `∑ₜ ξₜ dφₜ`. -/
def codifferential [Finite σ] [Fintype τ] (I : Ideal (MvPolynomial σ ℂ))
    (φ : τ → MvPolynomial σ ℂ) (y : σ → ℂ) : (τ → ℂ) →ₗ[ℂ] (σ → ℂ) ⧸ conormal I y :=
  (conormal I y).mkQ ∘ₗ Fintype.linearCombination ℂ fun t i => eval y (pderiv i (φ t))

/-- The real covector `v ↦ Re (∑ₜ ξₜ vₜ)` on `ℂ^τ` given by a complex covector `ξ`. -/
def realCovector [Fintype τ] (ξ : τ → ℂ) : (τ → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM ∘L ∑ t, ContinuousLinearMap.mul ℝ ℂ (ξ t) ∘L ContinuousLinearMap.proj t

end ComplementaryLemmas.AffineScheme

namespace AlgebraicGeometry

open ComplementaryLemmas.AffineScheme MicrolocalSheaf

variable {σ : Type u} [Finite σ] {I : Ideal (MvPolynomial σ ℂ)} {e : Type u} [Field e]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} e))]

/-- A singular support of a constructible complex `F` on `Y(ℂ)`, for an affine scheme `Y = V(I)` of
finite type over `ℂ` that need not be smooth: a subset `SingSupp(F)` of the cotangent space
`T*(Y)`, whose fibre at a point `y` is the quotient of `ℂ^σ` by the conormal space, such that
`(dj*)⁻¹(SingSupp(F)) = SingSupp(j_*(F))` for every closed embedding `j` of `Y` in an affine space.
On the affine space the singular support is the micro-support of Kashiwara and Schapira, a complex
covector being read as the real one given by its real part. Each `F` has exactly one such subset.

This is the source's notion for sheaves in the classical topology alone, and for affine `Y`, to
which the source reduces the general case. The source also has étale sheaves and D-modules, over
other fields, and it allows for every smooth affine scheme in place of the affine space. That the
singular support is closed in the Zariski topology and half-dimensional is a theorem, not asked for
here.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §E.6.4.
Catalogue: rt-con-singular-support. -/
structure EmbeddedSingularSupport (F : ConstructibleComplex.{w} I e) where
  /-- The covectors of `Y` at the point `y` that lie in `SingSupp(F)`. -/
  singSupp (y : zeroLocus ℂ I) : Set ((σ → ℂ) ⧸ conormal I y)
  /-- For every closed embedding `j = (φ t)ₜ` of `Y` in an affine space, the inverse image of
  `SingSupp(F)` under `dj*` is the micro-support of `j_*(F)`. -/
  codifferential_mem_singSupp_iff {τ : Type u} [Fintype τ] {φ : τ → MvPolynomial σ ℂ}
    (hφ : IsAffineEmbedding I φ) (y : zeroLocus ℂ I) (ξ : τ → ℂ) :
    codifferential I φ y ξ ∈ singSupp y ↔
      (⟨pointMap I φ y, realCovector ξ⟩ : Manifold.CotangentBundle 𝓘(ℝ, τ → ℂ) (τ → ℂ)) ∈
        microSupport 𝓘(ℝ, τ → ℂ) ((derivedClosedPushforward e hφ.isClosedEmbedding).obj F.obj)

end AlgebraicGeometry
