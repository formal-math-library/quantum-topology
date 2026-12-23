/-
Spin topological quantum field theories on surfaces and bordisms with p₁-structure.
-/
import Canon.Bordism.SpinP1Bordism
import Canon.Manifold.SpinCovering
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Spin topological quantum field theories on bordisms with p₁-structure

A spin topological quantum field theory in dimension three has a framing anomaly, which a
p₁-structure removes.  It is a symmetric monoidal functor from surfaces and bordisms that carry a
spin structure and a p₁-structure to finite-dimensional complex super vector spaces: spaces graded
modulo two, even linear maps, and the symmetry with the sign rule of Koszul.  It takes reversal of
orientation to duality.

## Main definitions

* `BordismB.SpinP1TQFT`: the theories.
* `BordismB.SpinP1TQFT.closedValue Z X`: the number of a closed manifold.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

/-- A **spin topological quantum field theory** in dimension three on the category of closed
oriented surfaces and compact oriented 3-dimensional bordisms with a spin structure and a
p₁-structure, given on representatives of the morphisms.

It consists of a complex vector space `space S` of finite dimension for every surface `S`, with an
involution `parity S` whose eigenspaces for `1` and `-1` are the even and the odd part; an even
linear map `map W` for every bordism, the same for bordisms that represent one morphism, with gluing
going to composition and the product cylinder to the identity; and even isomorphisms `tensor : space
S ⊗ space S' ≃ space (S ⊔ S')` and `unit : space ∅ ≃ ℂ`, natural and compatible with associativity,
the units and the symmetry, which puts the sign `(-1)^(ab)` on vectors of degrees `a` and `b`.  The
bent product cylinder pairs the space of the reversed surface perfectly with `space S`, so that
reversal of orientation goes to the dual.

See more: ohtsuki-problems-invariants p.123
See more: rowell-wang-math-tqc p.42
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the projective functor of p.42 made a functor by the p₁-structures, as Blanchet and Masbaum do; an involution grades, not asked to be the action of the spin flip; canonical isomorphisms of disjoint unions enter by their mapping cylinders; duality is perfection of the pairing of the bent cylinder. -/
structure SpinP1TQFT where
  /-- The space of a surface. -/
  space : SpinP1Surface → Type
  /-- The additive group of a space. -/
  [addCommGroup : ∀ S, AddCommGroup (space S)]
  /-- The scalar multiplication of a space. -/
  [module : ∀ S, Module ℂ (space S)]
  /-- The spaces have finite dimension. -/
  finiteDimensional : ∀ S, FiniteDimensional ℂ (space S)
  /-- The involution that gives the grading. -/
  parity : ∀ S, space S →ₗ[ℂ] space S
  /-- The linear map of a bordism. -/
  map : ∀ {S T : SpinP1Surface}, SpinP1Bordism S T → (space S →ₗ[ℂ] space T)
  /-- The isomorphism for a disjoint union of two surfaces. -/
  tensor : ∀ (S S' : SpinP1Surface) σ α, S.IsSum S' σ α →
    space S ⊗[ℂ] space S' ≃ₗ[ℂ] space ⟨S.manifold.sum S'.manifold, α, σ⟩
  /-- The isomorphism for the empty surface. -/
  unit : space SpinP1Surface.empty ≃ₗ[ℂ] ℂ
  /-- The parity is an involution. -/
  parity_parity : ∀ S x, parity S (parity S x) = x
  /-- The space of the empty surface is even. -/
  parity_empty : ∀ x, parity SpinP1Surface.empty x = x
  /-- The maps are even. -/
  map_parity : ∀ {S T : SpinP1Surface} (W : SpinP1Bordism S T) (x : space S),
    map W (parity S x) = parity T (map W x)
  /-- The isomorphisms for disjoint unions are even. -/
  tensor_parity : ∀ (S S' : SpinP1Surface) σ α (h : S.IsSum S' σ α) (x : space S) (y : space S'),
    tensor S S' σ α h (parity S x ⊗ₜ[ℂ] parity S' y) = parity _ (tensor S S' σ α h (x ⊗ₜ[ℂ] y))
  /-- The map depends only on the morphism that the bordism represents. -/
  map_congr : ∀ {S T : SpinP1Surface} (W W' : SpinP1Bordism S T), W.Equiv W' → map W = map W'
  /-- Gluing goes to composition. -/
  map_gluing : ∀ {S S' S'' : SpinP1Surface} (W₁ : SpinP1Bordism S S') (W₂ : SpinP1Bordism S' S'')
    (X : SpinP1Bordism S S'') (j₁ : W₁.bordism.carrier → X.bordism.carrier)
    (j₂ : W₂.bordism.carrier → X.bordism.carrier),
    W₁.IsGluing W₂ X j₁ j₂ → map X = map W₂ ∘ₗ map W₁
  /-- The product cylinder goes to the identity. -/
  map_cylinder : ∀ S : SpinP1Surface, ∃ W : SpinP1Bordism S S,
    W.IsMappingCylinder (Diffeomorph.refl _ _ _) (preserves_refl S.manifold) ∧ map W = LinearMap.id
  /-- The isomorphisms for disjoint unions are natural. -/
  map_sum : ∀ {S T S' T' : SpinP1Surface} (W : SpinP1Bordism S T) (W' : SpinP1Bordism S' T')
    (σ₀ α₀) (h₀ : S.IsSum S' σ₀ α₀) (σ₁ α₁) (h₁ : T.IsSum T' σ₁ α₁)
    (X : SpinP1Bordism ⟨S.manifold.sum S'.manifold, α₀, σ₀⟩
      ⟨T.manifold.sum T'.manifold, α₁, σ₁⟩),
    W.IsSum W' X → ∀ (x : space S) (y : space S'),
      map X (tensor S S' σ₀ α₀ h₀ (x ⊗ₜ[ℂ] y)) =
        tensor T T' σ₁ α₁ h₁ (map W x ⊗ₜ[ℂ] map W' y)
  /-- Compatibility with the associativity isomorphisms. -/
  map_associator : ∀ (S S' S'' : SpinP1Surface) σ α (h : S.IsSum S' σ α) σ' α'
    (h' : S'.IsSum S'' σ' α') τ β
    (k : SpinP1Surface.IsSum ⟨S.manifold.sum S'.manifold, α, σ⟩ S'' τ β) τ' β'
    (k' : S.IsSum ⟨S'.manifold.sum S''.manifold, α', σ'⟩ τ' β'),
    ∃ W : SpinP1Bordism ⟨_, β, τ⟩ ⟨_, β', τ'⟩,
      W.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold)
        (ClosedOrientedManifold.preserves_sumAssoc S.manifold S'.manifold S''.manifold) ∧
      ∀ (x : space S) (y : space S') (z : space S''),
        map W (tensor _ S'' τ β k (tensor S S' σ α h (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
          tensor S _ τ' β' k' (x ⊗ₜ[ℂ] tensor S' S'' σ' α' h' (y ⊗ₜ[ℂ] z))
  /-- Compatibility with the left unit isomorphisms. -/
  map_leftUnitor : ∀ (S : SpinP1Surface) σ α (h : SpinP1Surface.empty.IsSum S σ α),
    ∃ W : SpinP1Bordism ⟨_, α, σ⟩ S,
      W.IsMappingCylinder (ClosedOrientedManifold.emptySum S.manifold)
        (ClosedOrientedManifold.preserves_emptySum S.manifold) ∧
      ∀ (v : space SpinP1Surface.empty) (x : space S),
        map W (tensor _ S σ α h (v ⊗ₜ[ℂ] x)) = unit v • x
  /-- Compatibility with the right unit isomorphisms. -/
  map_rightUnitor : ∀ (S : SpinP1Surface) σ α (h : S.IsSum SpinP1Surface.empty σ α),
    ∃ W : SpinP1Bordism ⟨_, α, σ⟩ S,
      W.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.manifold)
        (ClosedOrientedManifold.preserves_sumEmpty S.manifold) ∧
      ∀ (x : space S) (v : space SpinP1Surface.empty),
        map W (tensor S _ σ α h (x ⊗ₜ[ℂ] v)) = unit v • x
  /-- Compatibility with the symmetries, with the sign rule of Koszul. -/
  map_braiding : ∀ (S S' : SpinP1Surface) σ α (h : S.IsSum S' σ α) σ' α' (h' : S'.IsSum S σ' α'),
    ∃ W : SpinP1Bordism ⟨_, α, σ⟩ ⟨_, α', σ'⟩,
      W.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S'.manifold)
        (ClosedOrientedManifold.preserves_sumComm S.manifold S'.manifold) ∧
      ∀ (a b : ZMod 2) (x : space S) (y : space S'),
        x ∈ Module.End.involutionGrading (parity S) a →
        y ∈ Module.End.involutionGrading (parity S') b →
        map W (tensor S S' σ α h (x ⊗ₜ[ℂ] y)) =
          (-1 : ℂ) ^ (a.val * b.val) • tensor S' S σ' α' h' (y ⊗ₜ[ℂ] x)
  /-- Reversal of orientation is duality, by the bent product cylinder. -/
  isPerfPair_pairing : ∀ S : SpinP1Surface, ∃ σbar αbar σ α,
    ∃ (h : SpinP1Surface.IsSum ⟨S.manifold.reverse, αbar, σbar⟩ S σ α)
    (W : SpinP1Bordism ⟨S.manifold.reverse.sum S.manifold, α, σ⟩ SpinP1Surface.empty),
    S.IsEvaluation W ∧ LinearMap.IsPerfPair (TensorProduct.curry
      (unit.toLinearMap ∘ₗ map W ∘ₗ
        (tensor ⟨S.manifold.reverse, αbar, σbar⟩ S σ α h).toLinearMap))

namespace SpinP1TQFT

instance (Z : SpinP1TQFT) (S : SpinP1Surface) : AddCommGroup (Z.space S) := Z.addCommGroup S

instance (Z : SpinP1TQFT) (S : SpinP1Surface) : Module ℂ (Z.space S) := Z.module S

/-- The **number** of the closed spin 3-manifold with p₁-structure `X`, a bordism from the empty
surface to itself: the image of `1` under its map.

See more: ohtsuki-problems-invariants p.123
Convention: the invariant of a closed manifold in a theory, read through `unit : space ∅ ≃ ℂ`. -/
def closedValue (Z : SpinP1TQFT) (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) : ℂ :=
  Z.unit (Z.map X (Z.unit.symm 1))

end SpinP1TQFT

end BordismB
