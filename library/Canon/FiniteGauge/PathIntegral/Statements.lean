/-
Chern–Simons theory with a finite gauge group is a three-dimensional topological quantum field
theory on the oriented bordism category.
-/
import Canon.Bordism.TQFT
import Canon.FiniteGauge.ClosedAction
import Canon.FiniteGauge.InvariantSection
import Canon.FiniteGauge.PathIntegral
import Canon.FiniteGauge.RelativeBundle
import Canon.FiniteGauge.TensorSection
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Chern–Simons theory with a finite gauge group

For a finite group `Γ` and a level given by a circle-valued `3`-cocycle `ω`, the push-pull
quantization of Chern–Simons theory is rigorous: the push-forward is a finite sum over classes
of bundles weighted by the inverse orders of their automorphism groups, and the resulting
theory is a three-dimensional topological quantum field theory on the oriented bordism
category.
-/

universe u

namespace FiniteGauge

open CategoryTheory MonoidalCategory BordismB

/-- **Chern–Simons theory with a finite gauge group (Freed; Freed–Quinn).**  Let `Γ` be a
finite group and `ω` a `3`-cocycle of `Γ` with values in the circle group, the level.  The
fields on a manifold are the principal `Γ`-bundles.

* Over a closed manifold (compact, Hausdorff, locally Euclidean) the principal `Γ`-bundles form
  a groupoid with finitely many isomorphism classes, each bundle having finitely many
  automorphisms.
* A closed oriented `3`-manifold `X` has cycles that represent its fundamental class.  The
  exponentiated action `⟨P^*ω(S), x⟩` of a bundle `P` over `X`, computed with a choice `S` of a
  point in every fibre of `P`, which gives the classifying map, and on such a cycle `x`,
  depends only on the isomorphism class of `P`: not on `S` and not on `x`.
* A closed oriented surface `Y` has cycles that represent its fundamental class, and for each
  of them the hermitian spaces that `ω` attaches to the bundles over `Y` are lines: a hermitian
  line bundle over the groupoid of bundles.
* On a `3`-manifold with boundary the exponentiated action of a bundle `P` is an element of
  unit norm of the hermitian line of the restriction of `P` to the boundary: for closed
  oriented surfaces `Y₀` and `Y₁` mapped to the space `X` of `P`, with cycles that represent
  their fundamental classes, and a chain `z` of `X` from the image of the cycle of `Y₀` to the
  image of the cycle of `Y₁`, the action is a norm-preserving linear map from the line of `P`
  over `Y₀` to the line of `P` over `Y₁`.  It is compatible with gluing: when a chain from `Y₀`
  to `Y₂` is the sum of a chain from `Y₀` to `Y₁` and a chain from `Y₁` to `Y₂`, as the chain
  of a manifold cut along `Y₁` is the sum of the chains of the two pieces, its action is the
  composition of the actions of the two.
* The push-forward is a finite sum: for a bordism `W` between closed oriented surfaces, any
  cycles that represent the fundamental classes of the two ends are joined by a chain that
  represents the fundamental class of `W`, and for a bundle `Q` on the outgoing end and a map
  `f` of the outgoing end into `W`, such as its inclusion, along which the path integral
  restricts the bundles, the bundles on `W` with the restriction along `f` identified with `Q`
  have finitely many isomorphism classes and finite automorphism groups.
* There is a three-dimensional topological quantum field theory `Z` on the oriented bordism
  category, a symmetric monoidal functor from closed oriented surfaces and classes of oriented
  `3`-dimensional bordisms to complex vector spaces, with these properties.  For every closed
  oriented surface `Y` and every cycle `y` that represents its fundamental class, the space
  `Z Y` is identified, by an isomorphism `τ`, with the space of invariant sections of the
  hermitian line bundle over the groupoid of bundles on `Y`.  The identification is compatible
  with the tensor products: for cycles that represent the fundamental classes of `Y`, of `Y'`
  and of `Y ⊔ Y'`, `τ` carries the image of `x ⊗ x'`, under the identification of
  `Z Y ⊗ Z Y'` with `Z (Y ⊔ Y')` that belongs to `Z`, to the product of the sections of `x`
  and of `x'`: the section whose value at a bundle `Q` over `Y ⊔ Y'` and a choice of a point in
  every fibre of `Q` is the product of the values of the two sections at the restrictions of
  `Q` to `Y` and to `Y'`.  And for every bordism `W` from `Y₀` to `Y₁`, every pair of cycles
  that represent the fundamental classes of `Y₀` and `Y₁` and every chain `z` between them that
  represents the fundamental class of `W`, the map `Z W` corresponds under `τ` to the push-pull
  map: the value at a bundle `Q` over `Y₁` of the image of a section `v` is the sum, over the
  classes of bundles `P` on `W` with the restriction to `Y₁` identified with `Q`, weighted by
  the inverse orders of the automorphism groups, of the action of `P`, an element of the line
  of the restriction of `P` to the boundary, applied to `v` at the restriction of `P` to `Y₀`.
  In particular, for a closed oriented `3`-manifold `W`, a bordism from the empty surface to
  itself, this is the sum of the actions of the bundles on `W`, weighted in the same way.

The bordism category is that of oriented manifolds: no further structure on the bordisms, such
as a `p₁`-structure, enters.

Catalogue: qt-thm-dijkgraaf-witten-theory-finite-gauge-group-chern-simons
Convention: the level is a circle-valued 3-cocycle of the group, on the simplicial model of the classifying space; oriented manifolds enter through the singular cycles and chains that represent their fundamental classes, whose existence is part of the statement, and every clause holds for all of them.
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology; Freed, Quinn (1993), Chern-Simons theory with finite gauge group. -/
theorem exists_tqft_pathIntegral (Γ : Type) [Group Γ] [Finite Γ] (ω : Γ → Γ → Γ → Circle)
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    (∀ (d : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) X],
        IsGroupoid (PrincipalBundleB Γ X) ∧
          Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) ∧
          ∀ P : PrincipalBundleB Γ X, Finite (Aut P)) ∧
      (∀ X : ClosedOrientedManifold 3,
        Nonempty (FundamentalCycle X) ∧
          ∀ (x x' : FundamentalCycle X) (P P' : PrincipalBundleB Γ X.carrier)
            (S : ∀ p, P.proj ⁻¹' {p}) (S' : ∀ p, P'.proj ⁻¹' {p}),
            Nonempty (P ≅ P') → P.closedAction ω hω S x = P'.closedAction ω hω S' x') ∧
      (∀ Y : ClosedOrientedManifold 2,
        Nonempty (FundamentalCycle Y) ∧
          ∀ (y : FundamentalCycle Y) (Q : PrincipalBundleB Γ Y.carrier),
            Module.finrank ℂ ((lineBundle ω hω y).obj Q) = 1) ∧
      (∀ {X : Type} [TopologicalSpace X] {Y₀ Y₁ Y₂ : ClosedOrientedManifold 2}
        {ι₀ : C(Y₀.carrier, X)} {ι₁ : C(Y₁.carrier, X)} {ι₂ : C(Y₂.carrier, X)}
        {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} {y₂ : FundamentalCycle Y₂}
        (z : AlgebraicTopology.ChainBetween (y₀.push ι₀) (y₁.push ι₁))
        (z' : AlgebraicTopology.ChainBetween (y₁.push ι₁) (y₂.push ι₂))
        (z'' : AlgebraicTopology.ChainBetween (y₀.push ι₀) (y₂.push ι₂))
        (P : PrincipalBundleB Γ X),
        (∀ l, ‖P.chainAction ω hω z l‖ = ‖l‖) ∧
          (z''.chain = z.chain + z'.chain →
            P.chainAction ω hω z'' = P.chainAction ω hω z' ∘ₗ P.chainAction ω hω z)) ∧
      (∀ {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁),
        (∀ (y₀ : FundamentalCycle Y₀) (y₁ : FundamentalCycle Y₁),
            Nonempty (W.FundamentalChain y₀ y₁)) ∧
          ∀ (f : C(Y₁.carrier, W.carrier)) (Q : PrincipalBundleB Γ Y₁.carrier),
            Finite (Quotient (isIsomorphicSetoid (RelativeBundle f Q))) ∧
              ∀ a : RelativeBundle f Q, Finite (Aut a)) ∧
      ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
        (τ : ∀ (Y : ClosedOrientedManifold 2) (y : FundamentalCycle Y),
            (Z.obj Y ≃ₗ[ℂ] {s : ∀ Q : PrincipalBundleB Γ Y.carrier,
              (lineBundle ω hω y).obj Q // IsInvariantSection (lineBundle ω hω y) s})),
        (∀ (Y Y' : ClosedOrientedManifold 2) (y : FundamentalCycle Y)
          (y' : FundamentalCycle Y') (y'' : FundamentalCycle (Y ⊗ Y')) (x : Z.obj Y)
          (x' : Z.obj Y'),
          IsTensorSection ω hω (τ Y y x) (τ Y' y' x')
            (τ (Y ⊗ Y') y'' ((Functor.LaxMonoidal.μ Z.toFunctor Y Y').hom (x ⊗ₜ[ℂ] x')))) ∧
        ∀ {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁) (y₀ : FundamentalCycle Y₀)
          (y₁ : FundamentalCycle Y₁) (z : W.FundamentalChain y₀ y₁) (x : Z.obj Y₀)
          (Q : PrincipalBundleB Γ Y₁.carrier),
          (τ Y₁ y₁ ((Z.map (Hom.mk W)).hom x)).1 Q = pathIntegral ω hω z (τ Y₀ y₀ x) Q :=
  sorry

end FiniteGauge
