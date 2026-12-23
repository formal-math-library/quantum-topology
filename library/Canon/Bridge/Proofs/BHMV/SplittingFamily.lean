/-
The skeins of a surface with several components give all endomorphisms of the tensor product of
the spaces of splittings along the components.
-/
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Lemmas.WRT.SkeinOperatorFamily

/-!
# Surjectivity of the operators of a family of splittings

At a primitive root of unity of order `2p`, `p ≥ 3`, the space of each splitting is an image of a
finite dimensional state space, so the endomorphisms of their tensor product are spanned by tensor
products of endomorphisms, and those of each factor are operators of skeins.

## Main results

* `WRT.HeegaardSplitting.exists_surjective_algHom_family`: the operators of a surface with several
  components form a surjective homomorphism of algebras.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Skein Skein.OtherBridge Canon

namespace WRT.HeegaardSplitting

/-- **The operators of a surface with several components form a surjective homomorphism of
algebras** onto the endomorphisms of the tensor product of the spaces of the components. -/
theorem exists_surjective_algHom_family {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F]
    [T2Space F] {oF : Manifold.Orientation (𝓡 2) F} {ι : Type*} [Finite ι]
    {U : ι → TopologicalSpace.Opens F}
    {oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)} {g : ι → ℕ} (hU : ∀ x : F, ∃! i, x ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val) (s : ∀ i, HeegaardSplitting (oU i) (g i))
    {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ ρ : Skein.SkeinModule (thickenedOrientation oF) ℂ A →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A),
      (∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
        ρ (Skein.SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
          PiTensorProduct.map fun i => skeinOperator (s i) ℂ A
            (Skein.SkeinModule.mk (thickenedOrientation (oU i)) ℂ A (L.clopenPart hU i))) ∧
      Function.Surjective ρ := by
  have : ∀ i, CompactSpace (U i) := fun i => isCompact_iff_compactSpace.1
    (Skein.isClopen_of_partition hU i).isClosed.isCompact
  have : ∀ i, Module.Finite ℂ (BHMVSpace (s i) ℂ A) := fun i => (s i).finite_bhmvSpace hp hA
  obtain ⟨ρ, hρ⟩ := exists_algHom_skeinOperator_family hU hoU s ℂ A
  refine ⟨ρ, hρ, surjective_of_surjective_parts hU hoU s hρ fun i => ?_⟩
  obtain ⟨ρi, hρi, hsurj⟩ := (s i).exists_surjective_algHom_skeinOperator hp hA
  exact funext hρi ▸ hsurj

end WRT.HeegaardSplitting

end
