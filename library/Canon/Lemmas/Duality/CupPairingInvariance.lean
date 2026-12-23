/-
Pull-backs of cochains along continuous maps: values on chains, cup products, cocycles on a set,
compact supports.
-/
import Canon.Lemmas.Duality.CupPairing

/-!
# Pull-backs of cochains

This file collects the compatibilities of the pull-back of singular cochains along a continuous
map `f` with the notions entering the cup pairing of an oriented manifold: the value on a chain,
the cup product, cocycles on a set, and, for a homeomorphism, cochains and cocycles with compact
support.  They give the invariance of the cup pairing under
orientation-preserving homeomorphisms
(`AlgebraicTopology.Oriented.cupPairing_singularCochainMap`).

## Main results

* `AlgebraicTopology.linearCombination_singularCochainMap_eq`: the value of a pull-back cochain
  on a chain.
* `AlgebraicTopology.singularCochainMap_cochainCupAux`: the pull-back of cochains is compatible
  with cup products.
* `AlgebraicTopology.singularCochainMap_mem_cocyclesOn`,
  `AlgebraicTopology.singularCochainMap_mem_compactSupportCocycles`: pull-backs of cocycles on a
  set, and of cocycles with compact support.
-/

open CategoryTheory Simplicial Opposite

universe u v v' v'' w

noncomputable section

namespace AlgebraicTopology

section Naturality

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type w} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The value of the pull-back of a cochain on a chain is the value of the cochain on the
push-forward of the chain. -/
theorem linearCombination_singularCochainMap_eq (k : ℕ) (f : C(X, Y))
    (θ : singularCochain Y A k) (z : singularChain X k) :
    Finsupp.linearCombination ℤ (singularCochainMap R A k f θ) z =
      Finsupp.linearCombination ℤ θ (singularChainPush k f z) := by
  rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

variable {B : Type v'} [AddCommGroup B] [Module R B] {C : Type v''} [AddCommGroup C] [Module R C]

/-- The pull-back of cochains along a continuous map is compatible with cup products. -/
theorem singularCochainMap_cochainCupAux (m : A →ₗ[R] B →ₗ[R] C) (p q n : ℕ) (f : C(X, Y))
    (ψ : singularCochain Y A p) (φ : singularCochain Y B q) :
    singularCochainMap R C n f (cochainCupAux m p q n ψ φ) =
      cochainCupAux m p q n (singularCochainMap R A p f ψ) (singularCochainMap R B q f φ) := by
  funext σ
  show m (ψ ((TopCat.toSSet.obj (TopCat.of Y)).map (frontFace p n).op
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ)))
      (φ ((TopCat.toSSet.obj (TopCat.of Y)).map (backFace q n).op
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ))) =
    m (ψ ((TopCat.toSSet.map (TopCat.ofHom f)).app _
        ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op σ)))
      (φ ((TopCat.toSSet.map (TopCat.ofHom f)).app _
        ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op σ)))
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]

end Naturality

section Pullback

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pull-back along a continuous map `f` of a cocycle on `W` is a cocycle on the preimage of
`W`. -/
theorem singularCochainMap_mem_cocyclesOn (f : C(X, Y)) {W : Set Y} {j : ℕ}
    {ψ : singularCochain Y ℚ j} (hψ : ψ ∈ cocyclesOn W j) :
    singularCochainMap ℚ ℚ j f ψ ∈ cocyclesOn (f ⁻¹' W) j := by
  rw [mem_cocyclesOn, ← singularCochainMap_singularCoboundary]
  exact IsVanishingOn.singularCochainMap ℚ f hψ

/-- The pull-back along a homeomorphism `f` of a cochain with compact support in `W` has compact
support in the preimage of `W`. -/
theorem singularCochainMap_mem_compactSupportCochains (f : X ≃ₜ Y) {W : Set Y} {q : ℕ}
    {φ : singularCochain Y ℚ q} (hφ : φ ∈ compactSupportCochains W q) :
    singularCochainMap ℚ ℚ q (f : C(X, Y)) φ ∈ compactSupportCochains (f ⁻¹' W) q := by
  obtain ⟨K, hK, hKW, hφK⟩ := hφ
  exact ⟨f ⁻¹' K, f.isCompact_preimage.2 hK, Set.preimage_mono hKW,
    IsVanishingOn.singularCochainMap ℚ (f : C(X, Y)) hφK⟩

/-- The pull-back along a homeomorphism `f` of a cocycle with compact support in `W` is a cocycle
with compact support in the preimage of `W`. -/
theorem singularCochainMap_mem_compactSupportCocycles (f : X ≃ₜ Y) {W : Set Y} {q : ℕ}
    {φ : singularCochain Y ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    singularCochainMap ℚ ℚ q (f : C(X, Y)) φ ∈ compactSupportCocycles (f ⁻¹' W) q :=
  mem_compactSupportCocycles.2 ⟨singularCochainMap_mem_compactSupportCochains f hφ.1, by
    rw [← singularCochainMap_singularCoboundary, (mem_compactSupportCocycles.1 hφ).2, map_zero]⟩

end Pullback

end AlgebraicTopology
