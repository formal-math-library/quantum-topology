/-
Coboundary structures on Hopf algebras, over the representations of `Canon.Hopf.Representation`.
-/
import Canon.Hopf.Representation

/-!
# Coboundary Hopf algebras

A coboundary structure on a Hopf algebra `A` over `k` is a natural family of homomorphisms of
representations `b_{V,W} : V ⊗ W → W ⊗ V`, indexed by the pairs of representations of `A`, that is
involutive and satisfies the coboundary (cactus) identity. A Hopf algebra equipped with one is a
coboundary Hopf algebra.

## Main definitions

* `Hopf.CoboundaryStructure k A`: the coboundary structures on `A`.
-/

open scoped TensorProduct

universe w u v

namespace Hopf

/-- A coboundary structure on a Hopf algebra `A` over `k`: for every pair of representations of
`A` on `k`-modules `V` and `W` a homomorphism of representations `b_{V,W} : V ⊗ W → W ⊗ V`, where
`A` acts on tensor products through the coproduct, such that the family is natural in `V` and in
`W`, `b_{V,W} ∘ b_{W,V} = id`, and
`a_{W,V,U} ∘ (b_{V,W} ⊗ id_U) ∘ b_{U,V⊗W} ∘ a_{U,V,W} = (id_W ⊗ b_{U,V}) ∘ b_{U⊗V,W}` as maps
`(U ⊗ V) ⊗ W → W ⊗ (V ⊗ U)`, with `a` the associativity isomorphism. A Hopf algebra equipped with
such a family is a coboundary Hopf algebra.

See more: egno-tensor-categories p.219
See more: egno-tensor-categories p.219
Convention: a representation is an algebra homomorphism `A →ₐ[k] Module.End k V`, and the
family runs over the representations on the modules of one universe. -/
structure CoboundaryStructure (k : Type u) (A : Type v) [CommRing k] [Ring A]
    [HopfAlgebra k A] where
  /-- The map `b_{V,W} : V ⊗ W → W ⊗ V` of a pair of representations. -/
  b : ∀ {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W],
    (A →ₐ[k] Module.End k V) → (A →ₐ[k] Module.End k W) → V ⊗[k] W →ₗ[k] W ⊗[k] V
  /-- `b_{V,W}` is a homomorphism of representations from `V ⊗ W` to `W ⊗ V`. -/
  isRepHom : ∀ {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
    IsRepHom (tensorRep ρ σ) (tensorRep σ ρ) (b ρ σ)
  /-- The family is natural: `b_{V',W'} ∘ (f ⊗ g) = (g ⊗ f) ∘ b_{V,W}` for homomorphisms of
  representations `f : V → V'` and `g : W → W'`. -/
  natural : ∀ {V W V' W' : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    {ρ' : A →ₐ[k] Module.End k V'} {σ' : A →ₐ[k] Module.End k W'}
    (f : V →ₗ[k] V') (g : W →ₗ[k] W'), IsRepHom ρ ρ' f → IsRepHom σ σ' g →
      b ρ' σ' ∘ₗ TensorProduct.map f g = TensorProduct.map g f ∘ₗ b ρ σ
  /-- `b_{V,W} ∘ b_{W,V} = id`. -/
  comp_swap : ∀ {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
    b ρ σ ∘ₗ b σ ρ = LinearMap.id
  /-- `a_{W,V,U} ∘ (b_{V,W} ⊗ id_U) ∘ b_{U,V⊗W} ∘ a_{U,V,W} = (id_W ⊗ b_{U,V}) ∘ b_{U⊗V,W}`. -/
  cactus : ∀ {U V W : Type w} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V)
    (τ : A →ₐ[k] Module.End k W),
    (TensorProduct.assoc k W V U).toLinearMap ∘ₗ (b σ τ).rTensor U ∘ₗ b ρ (tensorRep σ τ) ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap =
      (b ρ σ).lTensor W ∘ₗ b (tensorRep ρ σ) τ

end Hopf
