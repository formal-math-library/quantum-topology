import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The normal bundle of a submanifold, as a quotient bundle

For a submanifold `V` of a smooth manifold `M`, with inclusion `i : V → M`, the derivative of
`i` makes the tangent bundle `TV` a subbundle of the pullback `i*(TM)`, and the normal bundle
of `V` in `M` is the quotient `ν(V ↪ M) = i*(TM)/TV` over `V`. Its fibre over `x` is the
quotient vector space `T_{i x}M / Di_x(T_xV)`.

## Main definitions

* `Manifold.quotientNormalBundle.tangent I J i x`: the image `Di_x(T_xV)` of `T_xV` in
  `T_{i x}M`.
* `Manifold.quotientNormalBundle.Space J i N`: the total space of the quotient of `i*(TM)` by
  a family `N` of subspaces of its fibres.
* `Manifold.quotientNormalBundle.mk J i N x w`: the class of the vector `w` of `T_{i x}M`.
* `Manifold.quotientNormalBundle.ofPullback J i N`: the quotient map from the total space of
  `i*(TM)`.
* `Manifold.quotientNormalBundle I J i`: the normal bundle, the pair of the subbundle `TV` of
  `i*(TM)` and the projection to `V` of the total space of the quotient.
-/

namespace Manifold

open Bundle
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

/-- The fibre at `x` of `TV` as a subbundle of `i*(TM)`: the image `Di_x(T_xV)` of the tangent
space of `V` at `x` under the derivative of `i`. -/
noncomputable def quotientNormalBundle.tangent (i : V → M) (x : V) :
    Submodule ℝ (TangentSpace J (i x)) :=
  LinearMap.range (mfderiv I J i x).toLinearMap

/-- The total space of the quotient of `i*(TM)` by a family `N` of subspaces of its fibres:
the pairs of a point `x` of `V` and an element of the quotient vector space `T_{i x}M / N x`,
the fibre over `x`. -/
noncomputable def quotientNormalBundle.Space (i : V → M)
    (N : ∀ x : V, Submodule ℝ (TangentSpace J (i x))) : Type _ :=
  Σ x : V, TangentSpace J (i x) ⧸ N x

/-- The class in the fibre over `x` of a vector `w` of `T_{i x}M`. -/
noncomputable def quotientNormalBundle.mk (i : V → M)
    (N : ∀ x : V, Submodule ℝ (TangentSpace J (i x))) (x : V) (w : TangentSpace J (i x)) :
    quotientNormalBundle.Space J i N :=
  ⟨x, Submodule.Quotient.mk w⟩

/-- The quotient map from the total space of the pullback `i*(TM)`: a vector `w` of `T_{i x}M`
over `x` goes to its class. -/
noncomputable def quotientNormalBundle.ofPullback (i : V → M)
    (N : ∀ x : V, Submodule ℝ (TangentSpace J (i x)))
    (p : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _))) : quotientNormalBundle.Space J i N :=
  quotientNormalBundle.mk J i N p.1 p.2

variable [IsManifold J 1 M]

/-- The total space of the quotient has the quotient topology of the total space of
`i*(TM)`. -/
noncomputable instance quotientNormalBundle.instTopologicalSpace (i : V → M)
    (N : ∀ x : V, Submodule ℝ (TangentSpace J (i x))) :
    TopologicalSpace (quotientNormalBundle.Space J i N) :=
  TopologicalSpace.coinduced (quotientNormalBundle.ofPullback J i N) inferInstance

/-- The normal bundle `ν(V ↪ M) = i*(TM)/TV` of a submanifold `V` of a smooth manifold `M`,
with inclusion `i : V → M`: the quotient of the pullback `i*(TM)` of the tangent bundle of `M`
by the tangent bundle `TV`, a subbundle by the derivative of `i`. It consists of the subbundle,
the images `N x = Di_x(T_xV)` of the tangent spaces of `V`, and of the projection
`(x, c) ↦ x` to `V` of the total space of the quotient: the pairs of a point `x` of `V` and
an element `c` of the fibre over `x`, the quotient vector space `T_{i x}M / N x`, with the
quotient topology of the total space of `i*(TM)`.

Convention: the bundle is given by its total space with the quotient topology of `i*(TM)`, its projection and its fibres, the quotient vector spaces; local triviality is a property of these data, no datum. `i` may be any map: where it is not differentiable its derivative is zero, outside the source's domain.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.208.
See more: Freed, Bordism: Old and New, (2.28)–(2.30); Crainic, Differential Geometry lecture notes,
Chapter 1; Friedl–Nagel–Orson–Powell, A survey of the foundations of four-manifold theory in the
topological category, arXiv:1910.07372, 6.3 -/
noncomputable def quotientNormalBundle (i : V → M) :
    (N : ∀ x : V, Submodule ℝ (TangentSpace J (i x))) × C(quotientNormalBundle.Space J i N, V) :=
  ⟨quotientNormalBundle.tangent I J i, ⟨fun p => p.1, continuous_coinduced_dom.2
    (Pullback.continuous_proj (F := F) (E := (TangentSpace J : M → Type _)) i)⟩⟩

end Manifold
