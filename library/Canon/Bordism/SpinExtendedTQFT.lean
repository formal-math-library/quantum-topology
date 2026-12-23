/-
Topological quantum field theories on spin surfaces and spin bordisms.
-/
import Canon.Bordism.SpinBordism
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.Lemmas.FurtherTheory.SpinWeight
import Canon.Manifold.SpinCovering
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Spin topological quantum field theories

A spin topological quantum field theory in dimension three is a symmetric monoidal projective
functor from spin surfaces and spin bordisms to finite-dimensional complex super vector spaces:
spaces graded modulo two, even linear maps, and the symmetry with the sign rule of Koszul.  It is
given here as an honest functor on spin surfaces and spin bordisms with Walker's extension data,
a Lagrangian subspace and a weight; changing the weight changes a map by a nonzero scalar only.

## Main definitions

* `BordismB.SpinFunctor`: the symmetric monoidal functors.
* `BordismB.SpinExtendedTQFT`: the theories.
* `BordismB.SpinExtendedTQFT.closedValue Z X n`: the number of a closed spin 3-manifold with the
  weight `n`.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

/-- A **symmetric monoidal functor on spin bordisms**, with values in complex super vector spaces
with the Koszul sign rule, given on representatives.

It consists of a space `space S` with an involution `parity S`, whose eigenspaces for `1` and
`-1` are the even and the odd part, for every spin surface `S` with a Lagrangian subspace; an even
linear map `map W` for every spin bordism with a weight, the same for diffeomorphic ones, with
gluing going to composition, the product cylinder to the identity and a change of the weight to a
nonzero scalar, so that on spin bordisms without weights the functor is projective; and even
isomorphisms `tensor : space S ⊗ space S' ≃ space (S ⊔ S')` and `unit : space ∅ ≃ ℂ`, natural and
compatible with associativity, the units and the symmetry, which puts the sign `(-1)^(ab)` on
vectors of degrees `a` and `b`; this rule determines the involution.  The monoidal unit is the empty
spin surface, which has no points.  The elementary examples forget the spin structure; one whose
numbers depend on it is the theorem of Blanchet and Masbaum, `WRT.exists_spin_tqft`.

See more: standard textbooks
See more: rowell-wang-math-tqc p.42
See more: ohtsuki-problems-invariants p.123
Convention: the sources' projective functor on spin surfaces and bordisms, made a functor by giving these Walker's Lagrangians and weights for p1-structures, weights acting by nonzero scalars; an involution grades, not asked to be the action of the spin flip; no finite dimension here; canonical isomorphisms of sums enter by their mapping cylinders. -/
structure SpinFunctor where
  /-- The space of a spin surface. -/
  space : ExtendedSpinSurface → Type
  /-- The additive group of a space. -/
  [addCommGroup : ∀ S, AddCommGroup (space S)]
  /-- The scalar multiplication of a space. -/
  [module : ∀ S, Module ℂ (space S)]
  /-- The involution that gives the grading. -/
  parity : ∀ S, space S →ₗ[ℂ] space S
  /-- The linear map of a spin bordism. -/
  map : ∀ {S S' : ExtendedSpinSurface}, ExtendedSpinBordism S S' → (space S →ₗ[ℂ] space S')
  /-- The isomorphism for a disjoint union of two spin surfaces. -/
  tensor : ∀ (S S' : ExtendedSpinSurface) (σ : Manifold.RigidSpinStructure
    (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation), SpinSurface.IsSum S S' σ →
    space S ⊗[ℂ] space S' ≃ₗ[ℂ] space ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩
  /-- The isomorphism for the empty spin surface. -/
  unit : space ExtendedSpinSurface.empty ≃ₗ[ℂ] ℂ
  /-- The parity is an involution. -/
  parity_parity : ∀ S x, parity S (parity S x) = x
  /-- The space of the empty surface is even. -/
  parity_empty : ∀ x, parity ExtendedSpinSurface.empty x = x
  /-- The maps are even. -/
  map_parity : ∀ {S S' : ExtendedSpinSurface} (W : ExtendedSpinBordism S S') (x : space S),
    map W (parity S x) = parity S' (map W x)
  /-- The isomorphisms for disjoint unions are even. -/
  tensor_parity : ∀ (S S' : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S S' σ) (x : space S) (y : space S'),
    tensor S S' σ h (parity S x ⊗ₜ[ℂ] parity S' y) =
      parity ⟨_, σ⟩ (tensor S S' σ h (x ⊗ₜ[ℂ] y))
  /-- Diffeomorphic spin bordisms have the same map. -/
  map_congr : ∀ {S S' : ExtendedSpinSurface} (W W' : ExtendedSpinBordism S S')
    (ψ : W.toExtendedBordismB.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      W'.toExtendedBordismB.toBordismB.carrier),
    W.toExtendedBordismB.toBordismB.orientation.Preserves
      W'.toExtendedBordismB.toBordismB.orientation ψ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.inCollar p) =
        W'.toExtendedBordismB.toBordismB.inCollar p) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.outCollar p) =
        W'.toExtendedBordismB.toBordismB.outCollar p) →
    W.toExtendedBordismB.weight = W'.toExtendedBordismB.weight →
    W.spin.IsPullback ψ W'.spin W.toExtendedBordismB.toBordismB.endFrames → map W = map W'
  /-- Gluing goes to composition. -/
  map_gluing : ∀ {S S' S'' : ExtendedSpinSurface} (W₁ : ExtendedSpinBordism S S') (W₂ : ExtendedSpinBordism S' S'')
    (X : ExtendedSpinBordism S S'')
    (j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier)
    (j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier),
    W₁.IsGluing W₂ X j₁ j₂ → map X = map W₂ ∘ₗ map W₁
  /-- The product cylinder goes to the identity. -/
  map_cylinder : ∀ S : ExtendedSpinSurface, ∃ W : ExtendedSpinBordism S S, W.IsCylinder ∧ map W = LinearMap.id
  /-- The isomorphisms for disjoint unions are natural. -/
  map_sum : ∀ {S S' T T' : ExtendedSpinSurface} (W : ExtendedSpinBordism S T) (W' : ExtendedSpinBordism S' T')
    (σ₀ : Manifold.RigidSpinStructure
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation) (h₀ : SpinSurface.IsSum S S' σ₀)
    (σ₁ : Manifold.RigidSpinStructure
      (T.toExtendedSurface.sum T'.toExtendedSurface).surface.orientation) (h₁ : SpinSurface.IsSum T T' σ₁)
    (q : Manifold.RigidSpinStructure
      (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation) hin hout,
    W.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inl q W.toExtendedBordismB.toBordismB.endFrames →
    W'.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inr q W'.toExtendedBordismB.toBordismB.endFrames →
    ∀ (x : space S) (y : space S'),
      map (⟨W.toExtendedBordismB.sum W'.toExtendedBordismB, q, hin, hout⟩ :
          ExtendedSpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩) (tensor S S' σ₀ h₀ (x ⊗ₜ[ℂ] y)) =
        tensor T T' σ₁ h₁ (map W x ⊗ₜ[ℂ] map W' y)
  /-- A change of the weight of a spin bordism multiplies its map by a nonzero scalar, so that the
  functor is a projective one on spin bordisms.  This follows from the laws above. -/
  map_weight : ∀ {S S' : ExtendedSpinSurface} (W : SpinBordism S.toSpinSurface S'.toSpinSurface)
    (n n' : ℤ), ∃ c : ℂ, c ≠ 0 ∧ map (ExtendedSpinBordism.ofSpinBordism W n') =
      c • map (ExtendedSpinBordism.ofSpinBordism W n) :=
    FurtherTheory.SpinWeight.exists_map_eq_smul unit map_cylinder map_sum
  /-- Compatibility with the associativity isomorphisms. -/
  map_associator : ∀ (S S' S'' : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S S' σ) σ' (h' : SpinSurface.IsSum S' S'' σ')
    ρ (k : SpinSurface.IsSum ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ S'' ρ)
    ρ' (k' : SpinSurface.IsSum S ⟨S'.toExtendedSurface.sum S''.toExtendedSurface, σ'⟩ ρ'),
    ∃ W : ExtendedSpinBordism ⟨_, ρ⟩ ⟨_, ρ'⟩,
      W.IsMappingCylinder
        (ClosedOrientedManifold.sumAssoc S.toExtendedSurface.surface S'.toExtendedSurface.surface
          S''.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_sumAssoc S.toExtendedSurface.surface
          S'.toExtendedSurface.surface S''.toExtendedSurface.surface) ∧
      ∀ (x : space S) (y : space S') (z : space S''),
        map W (tensor _ S'' ρ k (tensor S S' σ h (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
          tensor S _ ρ' k' (x ⊗ₜ[ℂ] tensor S' S'' σ' h' (y ⊗ₜ[ℂ] z))
  /-- Compatibility with the left unit isomorphisms. -/
  map_leftUnitor : ∀ (S : ExtendedSpinSurface) σ (h : SpinSurface.IsSum ExtendedSpinSurface.empty S σ),
    ∃ W : ExtendedSpinBordism ⟨_, σ⟩ S,
      W.IsMappingCylinder (ClosedOrientedManifold.emptySum S.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_emptySum S.toExtendedSurface.surface) ∧
      ∀ (v : space ExtendedSpinSurface.empty) (x : space S),
        map W (tensor _ S σ h (v ⊗ₜ[ℂ] x)) = unit v • x
  /-- Compatibility with the right unit isomorphisms. -/
  map_rightUnitor : ∀ (S : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S ExtendedSpinSurface.empty σ),
    ∃ W : ExtendedSpinBordism ⟨_, σ⟩ S,
      W.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_sumEmpty S.toExtendedSurface.surface) ∧
      ∀ (x : space S) (v : space ExtendedSpinSurface.empty),
        map W (tensor S _ σ h (x ⊗ₜ[ℂ] v)) = unit v • x
  /-- Compatibility with the symmetries, with the sign rule of Koszul. -/
  map_braiding : ∀ (S S' : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S S' σ) σ' (h' : SpinSurface.IsSum S' S σ'),
    ∃ W : ExtendedSpinBordism ⟨_, σ⟩ ⟨_, σ'⟩,
      W.IsMappingCylinder
        (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface S'.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
          S'.toExtendedSurface.surface) ∧
      ∀ (a b : ZMod 2) (x : space S) (y : space S'),
        x ∈ Module.End.involutionGrading (parity S) a →
        y ∈ Module.End.involutionGrading (parity S') b →
        map W (tensor S S' σ h (x ⊗ₜ[ℂ] y)) =
          (-1 : ℂ) ^ (a.val * b.val) • tensor S' S σ' h' (y ⊗ₜ[ℂ] x)

namespace SpinFunctor

instance (Z : SpinFunctor) (S : ExtendedSpinSurface) : AddCommGroup (Z.space S) := Z.addCommGroup S

instance (Z : SpinFunctor) (S : ExtendedSpinSurface) : Module ℂ (Z.space S) := Z.module S

end SpinFunctor

/-- A **spin topological quantum field theory** in dimension three: a symmetric monoidal functor
from spin surfaces and spin bordisms to complex super vector spaces (`BordismB.SpinFunctor`)
whose spaces have finite dimension and which takes reversal of orientation to duality: for every
`S` the bent product cylinder pairs the space of the reversed spin surface it starts from
perfectly with `space S`, so that each is the dual of the other.  Theories on extended surfaces are
examples that forget the spin structure; that there are theories whose numbers depend on it is the
theorem of Blanchet and Masbaum, `WRT.exists_spin_tqft`.

See more: ohtsuki-problems-invariants p.123
See more: standard textbooks
See more: freed-teleman-gapped-boundary-3d p.3
Convention: the extension data are Walker's weights and Lagrangian subspaces, in place of p1-structures; duality is perfection of the pairing of the bent cylinder, of weight `0`. -/
structure SpinExtendedTQFT extends SpinFunctor where
  /-- The spaces have finite dimension. -/
  finiteDimensional : ∀ S, @FiniteDimensional ℂ (space S) _ (addCommGroup S) (module S)
  /-- Reversal of orientation is duality, by the bent product cylinder. -/
  isPerfPair_pairing : ∀ S : ExtendedSpinSurface,
    ∃ (σbar : Manifold.RigidSpinStructure S.toExtendedSurface.reverse.surface.orientation)
      (σ : Manifold.RigidSpinStructure
        (S.toExtendedSurface.reverse.sum S.toExtendedSurface).surface.orientation)
      (h : SpinSurface.IsSum ⟨S.toExtendedSurface.reverse, σbar⟩ S σ)
      (q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation),
      ∃ h₀ h₁, IsProductSpin S.spin q ∧
      LinearMap.IsPerfPair (TensorProduct.curry
        (unit.toLinearMap ∘ₗ
          map (S := ⟨_, σ⟩) (S' := ExtendedSpinSurface.empty)
            ⟨ExtendedBordismB.evaluation S.toExtendedSurface, q, h₀, h₁⟩ ∘ₗ
          (tensor ⟨S.toExtendedSurface.reverse, σbar⟩ S σ h).toLinearMap))

namespace SpinExtendedTQFT

/-- The number of the closed spin 3-manifold `X`, a spin bordism from the empty spin surface to
itself, with the weight `n`: the image of `1` under its map.

See more: ohtsuki-problems-invariants p.123
Convention: the invariant of a closed spin manifold in a theory, read through `unit : space ∅ ≃ ℂ`; a weight `n` for a p1-structure is part of the input, as the projective functor of the source fixes the number only up to a scalar. -/
def closedValue (Z : SpinExtendedTQFT) (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    (n : ℤ) : ℂ :=
  Z.unit (Z.map (ExtendedSpinBordism.ofSpinBordism
    (S := ExtendedSpinSurface.empty) (T := ExtendedSpinSurface.empty) X n) (Z.unit.symm 1))

end SpinExtendedTQFT

end BordismB
