/-
Topological quantum field theories with framed links on bordisms with p₁-structure.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.P1.Coherence
import Canon.Skein.FramedLink
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Topological quantum field theories on bordisms with `p₁`-structure

The closed oriented surfaces and the compact oriented 3-dimensional bordisms, all with
`p₁`-structures, form the symmetric monoidal category `BordismB.P1Surface.symmetricCategory`.  The
field theories here are functors on the larger category whose bordisms have framed links in them.

## Main definitions

* `BordismB.P1LinkTQFT V`: the structure of a field theory with framed links on the spaces `V S`.
-/

open scoped Manifold ContDiff TensorProduct
open Manifold BordismB.ClosedOrientedManifold

noncomputable section

namespace BordismB

/-- A **topological quantum field theory with framed links on bordisms with `p₁`-structure**, with
the state spaces `V S`: a symmetric monoidal functor to complex vector spaces, with the tensor
product, from the category whose objects are the closed oriented surfaces with `p₁`-structure and
whose morphisms are the compact oriented bordisms with `p₁`-structure and a framed link in them,
with the disjoint union.  It is given on representatives, as `BordismB.ExtendedLinkTQFT` is for
bordisms with weights:

* a linear map for every bordism with a framed link, the same for two of them if a diffeomorphism
  that agrees with the collars near the ends carries link to link and the `p₁`-structure to one
  homotopic to that of the other relative to the boundary;
* gluing, with the union of the links, goes to composition, and the cylinder to the identity;
* isomorphisms `tensor S S' : V S ⊗ V S' ≃ V (S ⊔ S')` and `unit : V ∅ ≃ ℂ`, natural for disjoint
  unions of bordisms with framed links and compatible with the associativity, unit and symmetry
  isomorphisms, which are the mapping cylinders of the canonical diffeomorphisms. -/
structure P1LinkTQFT (V : P1Surface → Type*) [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)] where
  /-- The linear map of a bordism with a framed link in it. -/
  map : ∀ {S T : P1Surface} (W : P1Cobordism S T),
    Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier → (V S →ₗ[ℂ] V T)
  /-- The isomorphism for a disjoint union of two surfaces. -/
  tensor : ∀ S S' : P1Surface, V S ⊗[ℂ] V S' ≃ₗ[ℂ] V (S.sum S')
  /-- The isomorphism for the surface without points. -/
  unit : V P1Surface.empty ≃ₗ[ℂ] ℂ
  /-- Diffeomorphic bordisms with `p₁`-structure and links have the same map. -/
  map_congr : ∀ {S T : P1Surface} (W W' : P1Cobordism S T)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier)
    (K' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.bordism.carrier)
    (ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier),
    W.bordism.orientation.Preserves W'.bordism.orientation ψ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.inCollar p) = W'.bordism.inCollar p) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.outCollar p) = W'.bordism.outCollar p) →
    (∃ φ : P1Structure W.bordism.orientation 0,
      (∀ (x : W.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x),
        φ.toFun x u = W'.p1Structure.toFun (ψ x) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2)) ∧
      W.p1Structure.Homotopic φ) →
    (K' : Set W'.bordism.carrier) = ψ '' (K : Set W.bordism.carrier) → map W K = map W' K'
  /-- Gluing goes to composition: the link of the gluing is the union of the two links. -/
  map_gluing : ∀ {S T U : P1Surface} (W₁ : P1Cobordism S T)
    (K₁ : Skein.FramedLink (𝓡∂ (2 + 1)) W₁.bordism.carrier) (W₂ : P1Cobordism T U)
    (K₂ : Skein.FramedLink (𝓡∂ (2 + 1)) W₂.bordism.carrier) (X : P1Cobordism S U)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier)
    (j₁ : W₁.bordism.carrier → X.bordism.carrier) (j₂ : W₂.bordism.carrier → X.bordism.carrier),
    W₁.IsGluing W₂ X j₁ j₂ → (K : Set X.bordism.carrier) =
      j₁ '' (K₁ : Set W₁.bordism.carrier) ∪ j₂ '' (K₂ : Set W₂.bordism.carrier) →
    map X K = map W₂ K₂ ∘ₗ map W₁ K₁
  /-- The cylinder goes to the identity. -/
  map_cylinder : ∀ S : P1Surface, map (P1Cobordism.cylinder S) ∅ = LinearMap.id
  /-- The isomorphisms for disjoint unions are natural. -/
  map_sum : ∀ {S T S' T' : P1Surface} (W : P1Cobordism S T)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier) (W' : P1Cobordism S' T')
    (K' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.bordism.carrier)
    (K'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').bordism.carrier),
    (K'' : Set (W.sum W').bordism.carrier) =
      Sum.inl '' (K : Set W.bordism.carrier) ∪ Sum.inr '' (K' : Set W'.bordism.carrier) →
    ∀ (x : V S) (y : V S'), map (W.sum W') K'' (tensor S S' (x ⊗ₜ[ℂ] y)) =
      tensor T T' (map W K x ⊗ₜ[ℂ] map W' K' y)
  /-- Compatibility with the associativity isomorphisms. -/
  map_associator : ∀ (S S' S'' : P1Surface) (x : V S) (y : V S') (z : V S''),
    map ((P1Cobordism.cylinder (S.sum (S'.sum S''))).relabelIn (M' := (S.sum S').sum S'')
        (sumAssoc S.manifold S'.manifold S''.manifold) (P1Surface.preserves_sumAssoc S S' S'')) ∅
      (tensor (S.sum S') S'' (tensor S S' (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
    tensor S (S'.sum S'') (x ⊗ₜ[ℂ] tensor S' S'' (y ⊗ₜ[ℂ] z))
  /-- Compatibility with the left unit isomorphisms. -/
  map_leftUnitor : ∀ (S : P1Surface) (v : V P1Surface.empty) (x : V S),
    map ((P1Cobordism.cylinder S).relabelIn (M' := P1Surface.empty.sum S)
        (emptySum S.manifold) (P1Surface.preserves_emptySum S)) ∅
      (tensor P1Surface.empty S (v ⊗ₜ[ℂ] x)) = unit v • x
  /-- Compatibility with the right unit isomorphisms. -/
  map_rightUnitor : ∀ (S : P1Surface) (x : V S) (v : V P1Surface.empty),
    map ((P1Cobordism.cylinder S).relabelIn (M' := S.sum P1Surface.empty)
        (sumEmpty S.manifold) (P1Surface.preserves_sumEmpty S)) ∅
      (tensor S P1Surface.empty (x ⊗ₜ[ℂ] v)) = unit v • x
  /-- Compatibility with the symmetries. -/
  map_braiding : ∀ (S S' : P1Surface) (x : V S) (y : V S'),
    map ((P1Cobordism.cylinder (S'.sum S)).relabelIn (M' := S.sum S')
        (sumComm S.manifold S'.manifold) (P1Surface.preserves_sumComm S S')) ∅
      (tensor S S' (x ⊗ₜ[ℂ] y)) = tensor S' S (y ⊗ₜ[ℂ] x)

end BordismB

end
