import Canon.Bordism.Higher.VerticalSpace
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Basic

/-!
# Simplices of the spaces of embedded bordisms with a tangential structure

Let `E` be a real vector bundle over a space `X`.  An `(X, E)`-structure on a family `M` of
embedded bordisms over an extended simplex is a map from `M` to `X` together with an isomorphism
from the vertical tangent bundle of the family, the kernel of the derivative of the projection to
the simplex, onto the pullback of `E`.  This file adds such a structure to the simplices of
`Canon.Bordism.Higher.PBordSimplex`, following Calaque and Scheimbauer; the vertical tangent
spaces are those of `Canon.Bordism.Higher.VerticalSpace`, and the simplicial structure maps are in
`Canon.Bordism.Higher.Structured`.

## Main definitions

* `HigherBord.verticalBundle M`: the total space of the vertical tangent bundle.
* `HigherBord.StrSimplex F E r n d k l`: the `l`-simplices of the level `k` of the space of
  embedded bordisms with an `(X, E)`-structure.
* `HigherBord.StrSimplex.total`: the map from the vertical tangent bundle to the total space of
  `E` given by a structured simplex.
-/

open Bundle

namespace HigherBord

variable {r d l : ℕ}

/-- The total space of the vertical tangent bundle of a family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e`: the
pairs of a point of `M` and a vertical tangent vector at that point, a subspace of
`(ℝ^r × ℝ^d × |Δ^l|_e) × (ℝ^r × ℝ^d)`. -/
def verticalBundle (M : Set (Total r d l)) : Set (Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) :=
  {p | p.1 ∈ M ∧ p.2 ∈ verticalSpace M p.1}

/-- An `l`-simplex of the level `k = (k_1, …, k_d)` of the `d`-uple simplicial space of
`n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` and equipped with an `(X, E)`-structure, for a
topological space `X` and a real vector bundle `E` over `X` with fibre `F`.  It consists of an
`l`-simplex of the space of embedded bordisms, with total space `M` over the extended simplex,
and of

* `base`: a map from `M` to `X`;
* `continuous_base`: this map is continuous;
* `triv`: for each point `x` of `M`, a linear isomorphism from the vertical tangent space of `M`
  at `x`, the kernel of the derivative of the projection of `M` to the extended simplex, onto the
  fibre of `E` over `base x`;
* `isHomeomorph_triv`: the map that these data define from the total space of the vertical
  tangent bundle of `M` to the total space of the pullback of `E` along `base` is a
  homeomorphism, so that it is an isomorphism of vector bundles.

For `l = 0` this is an embedded bordism `M` with a continuous map `f : M → X` and an isomorphism
of vector bundles from the tangent bundle of `M` to the pullback of `E` along `f`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.68
See more: lurie-classification-tft-cobordism-hypothesis p.45
Convention: E is a vector bundle in Mathlib's sense with model fibre a normed space F, which a non-empty structured simplex forces to have dimension n (the source's E has rank n, F = ℝ^n); the vertical tangent bundle is a subspace of M × (ℝ^r × ℝ^d); the pullback of E is Mathlib's Bundle.Pullback. -/
structure StrSimplex {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (r n d : ℕ) (k : Fin d → ℕ) (l : ℕ) extends PBordSimplex r n d k l where
  base : M → X
  continuous_base : Continuous base
  triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x)
  isHomeomorph_triv : IsHomeomorph fun p : verticalBundle M =>
    (TotalSpace.mk' F (⟨p.1.1, p.2.1⟩ : M) (triv ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :
      TotalSpace F (Bundle.Pullback base E))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The map from the total space of the vertical tangent bundle of a structured simplex to the
total space of the bundle `E`: a vertical tangent vector at `x` goes to its image under the
isomorphism `triv x`, in the fibre over `base x`. -/
noncomputable def StrSimplex.total {r n d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    (σ : StrSimplex F E r n d k l) (q : verticalBundle σ.M) : TotalSpace F E :=
  TotalSpace.mk' F (σ.base ⟨q.1.1, q.2.1⟩) (σ.triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)

end HigherBord
