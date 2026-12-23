import Canon.Topology.VectorBundle.Constructions
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Bundle Set
open scoped ContDiff Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A manifold `M` is *parallelizable* if its tangent bundle is trivial: some trivialization of
`τ_M` over all of `M` is linear on the fibres. Equivalently, `E(τ_M)` is homeomorphic to
`M × E` over `M` by a map that is linear on each fibre, where `E` is the model fibre (any real
normed space; ℝⁿ in the sources); smoothness, finite dimension and boundarylessness are not
assumed; the trivialization need not be smooth; M is only C¹ (`IsManifold I 1 M`). The empty
manifold is parallelizable.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Cohen, Bundles, Manifolds, and Homotopy, Ch. 3, §2.2; Cohen, Bundles, Homotopy, and
Manifolds.
See more: May, A concise course in algebraic topology, §23.3, unnumbered, prose (p. 192).
Catalogue: ht-def-parallelizable-manifold. -/
def IsParallelizable [IsManifold I 1 M] : Prop :=
  ∃ e : Trivialization E (π E (TangentSpace I : M → Type _)), e.baseSet = univ ∧ e.IsLinear ℝ

variable {M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
  [TopologicalSpace G] (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N]

/-- A map `f : M → N` of manifolds is an *immersion* if it is smooth (`C^∞`) and its differential
`Df_x : T_xM → T_{f x}N` is injective at every `x`. It may fail to be injective, since immersed
images can cross themselves. Mathlib's `Manifold.IsImmersion` instead asks for the local normal
form `u ↦ (u, 0)` in charts. The two agree for finite-dimensional manifolds without boundary, but
Mathlib does not yet prove this.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 30.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §2.3; Ranicki, Algebraic and
Geometric Surgery.
Catalogue: ht-def-immersion. -/
def IsSmoothImmersion (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ x, Function.Injective (mfderiv I J f x)

variable [RiemannianBundle (fun y : N => TangentSpace J y)]

/-- The *normal space* at `x` of a map `f : M → N` into a Riemannian manifold: the subspace of
`T_{f x}N` of the vectors orthogonal to every vector of the image `Df_x(T_xM)` of the
differential. It is the fibre over `x` of the normal bundle `ν_f` (`Manifold.NormalBundle`). If
`N` has finite dimension, `T_{f x}N` is the direct sum of `Df_x(T_xM)` and the normal space, and
for an immersion the normal space has dimension `dim N - dim M`.

See more: standard textbooks
Convention: `f` may be any map, where the source takes an immersion: at a point where `f` is not differentiable the differential is `0` by default, so the normal space is all of `T_{f x}N`. The metric of `N` is an inner product on each tangent space (`RiemannianBundle`), no continuity asked. -/
noncomputable def normalSpace (f : M → N) (x : M) : Submodule ℝ (TangentSpace J (f x)) :=
  Bundle.orthogonalComplement (E := fun y : M => TangentSpace J (f y))
    (fun y : M => LinearMap.range (mfderiv I J f y : TangentSpace I y →ₗ[ℝ] TangentSpace J (f y))) x

/-- The *normal bundle* `ν_f` of a map `f : M → N` into a Riemannian manifold: the orthogonal
complement, inside the pullback `f*TN`, of the images `Df_x(T_xM)` of the differential. Its fibre
over `x` is the normal space `Manifold.normalSpace I J f x`, with the inner product of `T_{f x}N`;
the total space, the pairs `(x, v)` with `v` normal at `x`, has the topology of a subspace of the
total space of `f*TN` (the instance below). For an immersion in finite dimension this is the
normal bundle of the source. The fibres and the topology are given here; in finite dimension,
for an immersion into a manifold whose metric depends continuously on the point
(`IsContinuousRiemannianBundle`), as the metric of a Euclidean space does, the bundle is a vector
bundle of rank the codimension
(`Manifold.exists_vectorBundle_normalBundle_of_isContinuousRiemannianBundle`), and its Whitney
sum with `TM` is `f*TN`
(`Manifold.exists_homeomorph_tangentSpace_prod_normalBundle_of_isContinuousRiemannianBundle`).

See more: standard textbooks
Convention: `f` is any map (source: an immersion; else ranks may jump); where not differentiable its differential is `0`, the fibre all of `T_{f x}N`; bundles are named by fibres: the total space's topology is an instance, local triviality a theorem; the metric is a `RiemannianBundle` inner product. -/
abbrev NormalBundle (f : M → N) : M → Type _ :=
  Bundle.OrthogonalComplement (E := fun y : M => TangentSpace J (f y)) F
    (fun y : M => LinearMap.range (mfderiv I J f y : TangentSpace I y →ₗ[ℝ] TangentSpace J (f y)))

/-- The topology of the total space of the normal bundle `ν_f`: the one induced by the inclusion
`(x, v) ↦ (x, v)` (`Bundle.OrthogonalComplement.inclusion`) into the total space of the pullback
`f*TN`, which has Mathlib's topology of a pullback bundle. -/
noncomputable instance NormalBundle.TotalSpace.topologicalSpace [IsManifold J 1 N] {F' : Type*}
    (f : M → N) :
    TopologicalSpace (TotalSpace F' (NormalBundle I J f)) :=
  @Bundle.OrthogonalComplement.TotalSpace.topologicalSpace M (fun y : M => TangentSpace J (f y))
    _ _ F _ F'
    (inferInstanceAs (TopologicalSpace (TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)))))

/-- The *normal bundle* `ν` of a smooth manifold `M ⊂ ℝⁿ`, where `ι : M → ℝⁿ` is the inclusion:
the fibre at `x` is `{v ∈ ℝⁿ | v ⊥ DM_x}`, with `DM_x = Dι_x(T_xM)` and the standard inner
product on `T_{ι x}ℝⁿ = ℝⁿ`. Its total space is `{(x, v) | v ⊥ DM_x} ⊆ M × ℝⁿ`, and
`π(x, v) = x`. This is the normal bundle `ν_ι` of the immersion `ι` for the standard metric on
`ℝⁿ`. The declaration itself takes an arbitrary map `ι`, with no smoothness, immersion or
embedding hypothesis, so the inclusion above is only the intended case. Where `ι` is not
differentiable, `mfderiv` takes the junk value `0`, so `DM_x = 0` and the fibre is all
of `ℝⁿ`.
Original citation: Milnor, Stasheff, Characteristic Classes, Example 3.
See more: Cohen, Bundles, Manifolds, and Homotopy, Ch. 6, §4.3; Ranicki, Algebraic and Geometric
Surgery, Definition 5.49.
Catalogue: ht-con-normal-bundle. -/
abbrev EuclideanNormalBundle (n : ℕ) (ι : M → EuclideanSpace ℝ (Fin n)) : M → Type :=
  NormalBundle I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The *induced Riemannian metric* on `M` along `f : M → V`, for `V` a real inner product space
(`V = ℝⁿ` with its standard metric in the usual case). At `x` it is the bilinear form
`(v, w) ↦ ⟨Df_x v, Df_x w⟩` on `T_xM`, the standard metric of `τ_V` restricted along `Df`. For an
immersion, for instance the inclusion of `M ⊂ ℝⁿ`, it is symmetric and positive definite and makes
`M` a Riemannian manifold. For other maps it may be degenerate.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Example 4.1.4.
Catalogue: ht-con-induced-pullback-riemannian-metric-on-a-submanifold-of-eucli. -/
noncomputable def inducedMetric (f : M → V) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((innerSL ℝ (E := V) : V →L[ℝ] V →L[ℝ] ℝ).bilinearComp (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V)
    (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ)

end Manifold
