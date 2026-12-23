/-
Products with the circle, and the reduction along the circle of a field theory of dimension three
on extended surfaces.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Bordism.TQFT
import Canon.Surface.Torus
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Products with the circle and reduction along the circle

A topological quantum field theory `Z` of dimension three gives one of dimension two, its
reduction along the circle: a closed oriented 1-manifold `M` goes to the state space of the
surface `M × S¹`, and a surface `Y`, a bordism from `M` to `N`, goes to the linear map of the
3-manifold `Y × S¹`, a bordism from `M × S¹` to `N × S¹`.

For the theories with a framing anomaly, which are defined on extended surfaces and extended
bordisms (`BordismB.ExtendedTQFTB`), the product `M × S¹` has to carry a Lagrangian subspace.  The
one used here consists of the classes of the first cohomology of `M × S¹` whose restriction to
`M × {1}` vanishes.  In terms of homology it is spanned by the classes of the curves `C × {1}`,
`C` a component of `M`; for `M` the boundary circle of a disc `D` these are the classes of the
torus `M × S¹` which die in the solid torus `D × S¹`.  The products `Y × S¹` carry the weight `0`.

The definitions do not choose the products, so the reduced theory is defined up to isomorphism.
This file says when a given surface with a subspace of its cohomology, or a given extended
bordism, is such a product, through an identification which is part of the data, and when a given
two-dimensional theory is the reduction of `Z`.  That products and a reduction exist is proved in
`Canon.Lemmas.Bordism.CircleChart` and `Canon.Lemmas.Bordism.CircleReductionTheory`.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsCircleProduct S L M e`: the diffeomorphism `e` identifies the
  surface `S`, with the subspace `L` of its first cohomology, with `M × S¹` and its Lagrangian
  subspace.
* `BordismB.ExtendedBordismB.IsCircleProduct W Y e e'`: the extended bordism `W` is the product
  `Y × S¹`, its two ends being identified with products by `e` and `e'`.
* `BordismB.ExtendedTQFTB.IsCircleReduction Z R`: the two-dimensional theory `R` is the reduction
  of `Z` along the circle.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

/-- The diffeomorphism `e` identifies the closed oriented surface `S`, together with the subspace
`L` of its first real cohomology, with the product `M × S¹` of a closed oriented 1-manifold `M`
and the circle, together with the Lagrangian subspace of the product: `e` preserves orientation,
`M × S¹` having the product orientation with the counterclockwise circle as second factor, and
`L` consists of the classes of `S` which vanish on the copy `M × {1}` of `M`.

For `M` a circle, so that `M × S¹` is a torus, this is the line of the classes pulled back from
the second circle.

See more: standard textbooks
Convention: the circle is the second factor, `M × S¹`; as for `BordismB.ExtendedSurface`, a subspace of the first real homology is given by its Poincaré dual, and the classes of the curves `C × {1}` are dual to the cohomology classes that vanish on `M × {1}`. -/
def ClosedOrientedManifold.IsCircleProduct (S : ClosedOrientedManifold 2)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (M : ClosedOrientedManifold 1)
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) : Prop :=
  S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e ∧
    L = LinearMap.ker (singularCohomologyB.map ℝ ℝ 1
      (⟨fun x => e.symm (x, 1), e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
        C(M.carrier, S.carrier)))

/-- The extended bordism `W` from `T` to `T'` is the product `Y × S¹` of the oriented surface `Y`,
a bordism from the closed oriented 1-manifold `M` to `N`, with the circle; the maps `e` and `e'`
identify the ends `T` and `T'` of `W` with `M × S¹` and `N × S¹`.

This means: `W` has the weight `0`, and there is an orientation-preserving diffeomorphism `ψ`
from the 3-manifold of `W` onto `Y × S¹`, with the product orientation, which near the two ends
carries the collars of `W` to the collars of `Y` times the circle: for some `ε > 0`,
`ψ (inCollar (t, p)) = (inCollar (t, x), z)` if `e p = (x, z)` and `t < ε`, and likewise for the
outgoing collars and `e'`.

See more: standard textbooks
Convention: the circle is the second factor, `Y × S¹`, which is `S¹ × Y` up to the exchange of the factors, an orientation-preserving diffeomorphism; `e` and `e'` are maps of sets, injective by the condition on the collars, which are compared near the ends only, as in `BordismB.Equiv`. -/
def ExtendedBordismB.IsCircleProduct {M N : ClosedOrientedManifold 1} {T T' : ExtendedSurface}
    (W : ExtendedBordismB T T') (Y : BordismB M N) (e : T.surface.carrier → M.carrier × Circle)
    (e' : T'.surface.carrier → N.carrier × Circle) : Prop :=
  W.weight = 0 ∧
    ∃ ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ Y.carrier × Circle,
      W.toBordismB.orientation.Preserves (Y.orientation.prod Surface.circleOrientation) ψ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (p : T.surface.carrier), t.1 0 < ε →
        ψ (W.toBordismB.inCollar (t, p)) = (Y.inCollar (t, (e p).1), (e p).2)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : T'.surface.carrier), t.1 0 < ε →
        ψ (W.toBordismB.outCollar (t, q)) = (Y.outCollar (t, (e' q).1), (e' q).2)

/-- The two-dimensional theory `R` is the **reduction along the circle** of the theory `Z` on
extended surfaces, with the state spaces `V S`: `R(M) = V (M × S¹)` and `R(Y) = Z(Y × S¹)`, up to
an isomorphism of symmetric monoidal functors.

This means: there are linear isomorphisms `ι : R(M) ≅ V T`, one for every closed oriented
1-manifold `M` and every extended surface `T` identified with `M × S¹` and its Lagrangian subspace
by a diffeomorphism `e` (`BordismB.ClosedOrientedManifold.IsCircleProduct`), such that

* `Z(W) ∘ ι = ι ∘ R(Y)`, for the map `Z(W)` of `W`, whenever the extended bordism `W` is the
  product `Y × S¹` of a surface `Y` with the circle
  (`BordismB.ExtendedBordismB.IsCircleProduct`), and
* `ι ∘ μ = tensor ∘ (ι ⊗ ι)` for the isomorphisms `μ : R(M) ⊗ R(N) ≅ R(M ⊔ N)` of `R` and
  `tensor : V T ⊗ V T' ≅ V (T ⊔ T')` of `Z`, whenever `T ⊔ T'` is identified with `(M ⊔ N) × S¹`
  by the disjoint union of the identifications of `T` with `M × S¹` and of `T'` with `N × S¹`.

See more: teleman-five-lectures-tft p.36
See more: carqueville-runkel-introductory-lectures-tqft p.14
See more: freed-remarks-chern-simons p.20
Convention: a relation between `Z` and a given two-dimensional theory, true of the reduced theory of the sources and of the theories isomorphic to it; the products with the circle are given by identifications, with the subspace of `BordismB.ClosedOrientedManifold.IsCircleProduct` and weight `0`. -/
def ExtendedTQFTB.IsCircleReduction {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] (Z : ExtendedTQFTB V) (R : TQFT 1 (ModuleCat.{0} ℂ)) : Prop :=
  ∃ ι : ∀ (M : ClosedOrientedManifold 1) (T : ExtendedSurface)
      (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle),
      T.surface.IsCircleProduct T.lagrangian M e → (R.obj M ≃ₗ[ℂ] V T),
    (∀ (M N : ClosedOrientedManifold 1) (T T' : ExtendedSurface)
      (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
      (e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle)
      (h : T.surface.IsCircleProduct T.lagrangian M e)
      (h' : T'.surface.IsCircleProduct T'.lagrangian N e') (Y : BordismB M N)
      (W : ExtendedBordismB T T'), W.IsCircleProduct Y e e' →
      Z.map W ∘ₗ (ι M T e h).toLinearMap =
        (ι N T' e' h').toLinearMap ∘ₗ (R.map (Hom.mk Y)).hom) ∧
    ∀ (M N : ClosedOrientedManifold 1) (T T' : ExtendedSurface)
      (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
      (e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle)
      (e'' : (T.sum T').surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (M.sum N).carrier × Circle)
      (h : T.surface.IsCircleProduct T.lagrangian M e)
      (h' : T'.surface.IsCircleProduct T'.lagrangian N e')
      (h'' : (T.sum T').surface.IsCircleProduct (T.sum T').lagrangian (M.sum N) e''),
      (∀ p : T.surface.carrier, e'' (Sum.inl p) = (Sum.inl (e p).1, (e p).2)) →
      (∀ q : T'.surface.carrier, e'' (Sum.inr q) = (Sum.inr (e' q).1, (e' q).2)) →
      (ι (M.sum N) (T.sum T') e'' h'').toLinearMap ∘ₗ
          (Functor.LaxMonoidal.μ R.toFunctor M N).hom =
        (Z.tensor T T').toLinearMap ∘ₗ
          TensorProduct.map (ι M T e h).toLinearMap (ι N T' e' h').toLinearMap

end BordismB
