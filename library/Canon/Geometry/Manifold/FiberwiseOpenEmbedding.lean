/-
The site `FEmb_d` of submersions with `d`-dimensional fibers and fiberwise open embeddings.
-/
import Mathlib.CategoryTheory.Sites.Precoverage
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The site of fiberwise open embeddings

Fix `d : ℕ`.  The site `FEmb_d` of Grady–Pavlov parametrizes the families of `d`-dimensional
manifolds over cartesian spaces; a fiberwise `d`-dimensional geometric structure is a simplicial
presheaf on it.

* A *cartesian space* is an open subset of some `ℝⁿ` that is diffeomorphic to `ℝⁿ`; the maps of
  cartesian spaces are all the smooth maps.
* An object of `FEmb_d` is a smooth submersion `p : M → U` with `d`-dimensional fibers from a
  smooth manifold to a cartesian space.
* A morphism from `p : M → U` to `q : N → V` is a smooth bundle map `(f, g)`, `q ∘ f = g ∘ p`,
  that restricts to an open embedding of every fiber of `p` into a fiber of `q`.
* A covering family of `p : M → U` is a family of morphisms into `p` whose maps of total spaces
  are open embeddings with images covering `M`.

## Main definitions

* `Manifold.FEmb.IsFiberwiseOpenEmbedding IM IN IU p q f g`: `(f, g)` is a bundle map from `p` to
  `q` and, for every `u`, the restriction of `f` to the fiber `p⁻¹(u)` is an open embedding into
  the fiber `q⁻¹(g u)`.
* `Manifold.FEmb d`: the objects of `FEmb_d`, a category whose morphisms are `Manifold.FEmb.Hom`.
* `Manifold.FEmb.precoverage d`: the covering families, which make `FEmb d` a site.
-/

namespace Manifold

open Set Topology CategoryTheory
open scoped Manifold ContDiff

namespace FEmb

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN) {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] {HU : Type*}
  [TopologicalSpace HU] (IU : ModelWithCorners ℝ EU HU) {U : Type*} [TopologicalSpace U]
  [ChartedSpace HU U]
  {V : Type*}

/-- A bundle map `(f, g)` from `p : M → U` to `q : N → V`, that is `q ∘ f = g ∘ p`, is a
*fiberwise open embedding* when for every `u : U` the restriction of `f` to the fiber `p⁻¹(u)`
is an open embedding into the fiber `q⁻¹(g u)`.  Open embeddings of manifolds are meant: the
restriction is a homeomorphism onto an open subset of the fiber `q⁻¹(g u)`, and `f` is an
immersion along the fibers, that is, its derivative is injective on the vectors tangent to the
fibers of `p` (the kernel of the derivative of `p`, for a submersion `p`). -/
def IsFiberwiseOpenEmbedding (p : M → U) (q : N → V) (f : M → N) (g : U → V) : Prop :=
  ∃ h : ∀ x, q (f x) = g (p x),
    (∀ u, IsOpenEmbedding
      (MapsTo.restrict f (p ⁻¹' {u}) (q ⁻¹' {g u}) fun x hx => (h x).trans (congrArg g hx))) ∧
    ∀ (x : M) (v : TangentSpace IM x), mfderiv IM IU p x v = 0 → mfderiv IM IN f x v = 0 → v = 0

variable {IM IN IU}

/-- The identity is a fiberwise open embedding from `p` to itself. -/
theorem isFiberwiseOpenEmbedding_id (p : M → U) :
    IsFiberwiseOpenEmbedding IM IM IU p p id id := by
  refine ⟨fun _ => rfl, fun u => IsOpenEmbedding.id, fun x v _ hv => ?_⟩
  rw [mfderiv_id] at hv
  exact hv

/-- Fiberwise open embeddings compose: if `(f, g)` is one from `p` to `q` and `(f', g')` is one
from `q` to `r`, all the maps being differentiable, then `(f' ∘ f, g' ∘ g)` is one from `p` to
`r`. -/
theorem IsFiberwiseOpenEmbedding.comp
    {EN' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] {HN' : Type*}
    [TopologicalSpace HN'] {IN' : ModelWithCorners ℝ EN' HN'} {N' : Type*} [TopologicalSpace N']
    [ChartedSpace HN' N']
    {EV : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] {HV : Type*}
    [TopologicalSpace HV] {IV : ModelWithCorners ℝ EV HV} {V : Type*} [TopologicalSpace V]
    [ChartedSpace HV V] {V' : Type*}
    {p : M → U} {q : N → V} {r : N' → V'} {f : M → N} {g : U → V} {f' : N → N'} {g' : V → V'}
    (h' : IsFiberwiseOpenEmbedding IN IN' IV q r f' g')
    (h : IsFiberwiseOpenEmbedding IM IN IU p q f g)
    (hp : MDifferentiable IM IU p) (hq : MDifferentiable IN IV q) (hf : MDifferentiable IM IN f)
    (hg : MDifferentiable IU IV g) (hf' : MDifferentiable IN IN' f') :
    IsFiberwiseOpenEmbedding IM IN' IU p r (f' ∘ f) (g' ∘ g) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  refine ⟨fun x => (h₁' (f x)).trans (congrArg g' (h₁ x)), fun u => (h₂' (g u)).comp (h₂ u),
    fun x v hv hv' => ?_⟩
  rw [mfderiv_comp x (hf' (f x)) (hf x)] at hv'
  have hc : mfderiv IN IV q (f x) (mfderiv IM IN f x v) = 0 := by
    have A : HasMFDerivAt IM IV (q ∘ f) x ((mfderiv IN IV q (f x)).comp (mfderiv IM IN f x)) :=
      (hq (f x)).hasMFDerivAt.comp x (hf x).hasMFDerivAt
    have B : HasMFDerivAt IM IV (g ∘ p) x ((mfderiv IU IV g (p x)).comp (mfderiv IM IU p x)) :=
      (hg (p x)).hasMFDerivAt.comp x (hp x).hasMFDerivAt
    have B' := B.congr_of_eventuallyEq (f₁ := q ∘ f) (Filter.Eventually.of_forall h₁)
    have := congrArg (fun L : TangentSpace IM x →L[ℝ] TangentSpace IV ((q ∘ f) x) => L v)
      (hasMFDerivAt_unique A B')
    exact this.trans ((congrArg (mfderiv IU IV g (p x)) hv).trans (map_zero _))
  exact h₃ x v hv (h₃' (f x) _ hc hv')

end FEmb

/-- An object of the site `FEmb_d`: a smooth submersion `p : M → U` with `d`-dimensional fibers
from a smooth manifold `M` to a cartesian space `U`, that is, to an open subset `U` of some `ℝⁿ`
that is diffeomorphic to `ℝⁿ`.

The manifold `M` is Hausdorff and second countable, of dimension `n + d`, so that the fibers of
the submersion `p` have dimension `d`.  The map `p` need not be surjective: some fibers, or `M`
itself, may be empty.

See more: grady-pavlov-geometric-cobordism-hypothesis p.14 -/
structure FEmb (d : ℕ) : Type 1 where
  /-- The dimension of the base. -/
  n : ℕ
  /-- The base `U`, an open subset of `ℝⁿ`. -/
  base : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))
  /-- The base is a cartesian space: it is diffeomorphic to `ℝⁿ`. -/
  base_diffeo : Nonempty (base ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))
  /-- The total space `M`. -/
  total : Type
  [topologicalSpace : TopologicalSpace total]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + d))) total]
  [isManifold : IsManifold (𝓡 (n + d)) ∞ total]
  [t2Space : T2Space total]
  [secondCountableTopology : SecondCountableTopology total]
  /-- The projection `p : M → U`. -/
  proj : total → base
  /-- The projection is smooth. -/
  contMDiff_proj : ContMDiff (𝓡 (n + d)) (𝓡 n) ∞ proj
  /-- The projection is a submersion. -/
  surjective_mfderiv_proj : ∀ x, Function.Surjective (mfderiv (𝓡 (n + d)) (𝓡 n) proj x)

namespace FEmb

variable {d : ℕ}

instance (p : FEmb d) : TopologicalSpace p.total := p.topologicalSpace

instance (p : FEmb d) : ChartedSpace (EuclideanSpace ℝ (Fin (p.n + d))) p.total := p.chartedSpace

instance (p : FEmb d) : IsManifold (𝓡 (p.n + d)) ∞ p.total := p.isManifold

instance (p : FEmb d) : T2Space p.total := p.t2Space

instance (p : FEmb d) : SecondCountableTopology p.total := p.secondCountableTopology

/-- A morphism of the site `FEmb_d` from `p : M → U` to `q : N → V`: a smooth bundle map, that
is, a smooth map `f : M → N` of total spaces together with a smooth map `g : U → V` of bases
such that `q ∘ f = g ∘ p`, which is a fiberwise open embedding: for every `u : U` the
restriction of `f` to the fiber `p⁻¹(u)` is an open embedding into the fiber `q⁻¹(g u)`.

Convention: an open embedding of manifolds is a topological open embedding that is an immersion; the tangent space of the fiber of `p` at `x` is the kernel of the derivative of `p` at `x`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.14 -/
@[ext]
structure Hom (p q : FEmb d) where
  /-- The map `f` of total spaces. -/
  total : p.total → q.total
  /-- The map `g` of bases. -/
  base : p.base → q.base
  /-- The map of total spaces is smooth. -/
  contMDiff_total : ContMDiff (𝓡 (p.n + d)) (𝓡 (q.n + d)) ∞ total
  /-- The map of bases is smooth. -/
  contMDiff_base : ContMDiff (𝓡 p.n) (𝓡 q.n) ∞ base
  /-- The two maps form a bundle map which is a fiberwise open embedding. -/
  isFiberwiseOpenEmbedding :
    IsFiberwiseOpenEmbedding (𝓡 (p.n + d)) (𝓡 (q.n + d)) (𝓡 p.n) p.proj q.proj total base

/-- The category `FEmb_d`: bundle maps compose by composing the maps of total spaces and the
maps of bases. -/
instance : Category (FEmb d) where
  Hom := Hom
  id p :=
    { total := id
      base := id
      contMDiff_total := contMDiff_id
      contMDiff_base := contMDiff_id
      isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_id p.proj }
  comp {p q r} φ ψ :=
    { total := ψ.total ∘ φ.total
      base := ψ.base ∘ φ.base
      contMDiff_total := ψ.contMDiff_total.comp φ.contMDiff_total
      contMDiff_base := ψ.contMDiff_base.comp φ.contMDiff_base
      isFiberwiseOpenEmbedding := ψ.isFiberwiseOpenEmbedding.comp φ.isFiberwiseOpenEmbedding
        (p.contMDiff_proj.mdifferentiable (by simp)) (q.contMDiff_proj.mdifferentiable (by simp))
        (φ.contMDiff_total.mdifferentiable (by simp))
        (φ.contMDiff_base.mdifferentiable (by simp))
        (ψ.contMDiff_total.mdifferentiable (by simp)) }

/-- The site `FEmb_d`, for an integer `d ≥ 0`: the category `FEmb d` with its covering families.

* Its objects are the smooth submersions `p : M → U` with `d`-dimensional fibers from a smooth
  manifold `M` to a cartesian space `U`, an open subset of some `ℝⁿ` diffeomorphic to `ℝⁿ`;
  `p` need not be surjective.
* Its morphisms from `p : M → U` to `q : N → V` are the smooth bundle maps `(f, g)`,
  `q ∘ f = g ∘ p`, that are fiberwise open embeddings: `f` restricts to an open embedding of
  the fiber `p⁻¹(u)` into the fiber `q⁻¹(g u)`, for every `u : U`.
* A covering family of `p : M → U` is a family of morphisms `(f_α, g_α)` from objects
  `p_α : M_α → U_α` to `p` such that the `M_α` form an open cover of `M`: the maps `f_α` of
  total spaces are open embeddings whose images together cover `M`.

Convention: an open embedding of manifolds is a topological open embedding that is an immersion.

See more: grady-pavlov-geometric-cobordism-hypothesis p.14; grady-pavlov-geometric-cobordism-hypothesis p.14 -/
def precoverage (d : ℕ) : Precoverage (FEmb d) where
  coverings p := {R |
    (∀ ⦃q : FEmb d⦄ ⦃φ : q ⟶ p⦄, R φ → IsOpenEmbedding φ.total ∧
      ∀ x, Function.Injective (mfderiv (𝓡 (q.n + d)) (𝓡 (p.n + d)) φ.total x)) ∧
    ∀ x : p.total, ∃ (q : FEmb d) (φ : q ⟶ p), R φ ∧ x ∈ range φ.total}

end FEmb

end Manifold
