/-
Proof that the operator of a Morse decomposition does not depend on the Morse function and
defines a two-dimensional field theory.
-/
import Canon.Bordism.Morse.Statements
import Canon.Lemmas.Bordism.ElementarySlab
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.MorseStateSum
import Canon.Lemmas.Bordism.StateSumOrdering
import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Lemmas.Bordism.TrivialCobordism

/-!
# Commutative Frobenius algebras give two-dimensional field theories: proof
-/

open scoped TensorProduct Manifold
open CategoryTheory MonoidalCategory PiTensorProduct

universe u

namespace BordismB

/-- **Moore–Segal, Appendix A.1**, proved.

Route: the source takes from Morse theory, without proof, that a Morse function exists, that the
levels are unions of circles and that the slabs are elementary cobordisms of the four forms. What
stands for this here:

* a Morse function and its slicings: `BordismB.nonempty_adaptedMorseFunction` and
  `BordismB.AdaptedMorseFunction.nonempty_slicing`;
* the components of a level are circles, by the classification of compact one-manifolds:
  `BordismB.AdaptedMorseFunction.Slicing.nonempty_circle_homeomorph`;
* without critical points the surface is a union of cylinders, by the regular interval theorem:
  `BordismB.AdaptedMorseFunction.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint`;
* a slab has the form given by the index of its critical point:
  `BordismB.AdaptedMorseFunction.Slicing.exists_isElementaryOfIndex`, from the Morse chart and a
  gradient-like flow.

Departure: for the independence the source joins two Morse functions by a generic path of functions
and looks at the finitely many parameters where the function is not Morse. No path is used here; the
operator of any slicing is computed as the state sum of the surface
(`BordismB.morseOperator_eq_stateSumMap`), by peeling off the slabs one at a time
(`BordismB.IsMorseOn.exists_isGluing_of_level`, `BordismB.stateSumMap_comp`). So it depends neither
on the function nor on the slicing (`BordismB.morseOperator_eq_morseOperator`), and the field theory
is `BordismB.stateSumTQFT`, with the reindexing of tensor factors along the orderings of the
components as identification (`BordismB.reindex_symm_comp_stateSumUnitEquiv`,
`BordismB.reindex_symm_comp_stateSumTensorEquiv`). -/
theorem morseOperator_eq_and_exists_tqft_proved (k : Type u) (C : Type u) [Field k] [CommRing C]
    [Algebra k C] [Coalgebra k C] [FrobeniusAlgebra k C] :
    (∀ {S₀ S₁ : ClosedOrientedManifold 1} (W : BordismB S₀ S₁) {p q : ℕ}
        (oin : Fin p ≃ ConnectedComponents S₀.carrier)
        (oout : Fin q ≃ ConnectedComponents S₁.carrier),
        (Nonempty (AdaptedMorseFunction W) ∧
            ∀ f : AdaptedMorseFunction W, Nonempty (f.Slicing oin oout)) ∧
          (∀ (f : AdaptedMorseFunction W) (s : f.Slicing oin oout),
            (∀ i a, Nonempty (s.circle i a ≃ₜ Circle)) ∧
              ((∀ x, ¬ Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) →
                IsTrivialBetween W f.toFun 0 1) ∧
              ((∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) →
                ∀ i : Fin s.slabs,
                  (s.count i.succ = s.count i.castSucc + 1 ∨
                    s.count i.succ + 1 = s.count i.castSucc) ∧
                  ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x ∧
                    IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) x
                      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x))) ∧
          ∀ (f₀ f₁ : AdaptedMorseFunction W) (s₀ : f₀.Slicing oin oout)
            (s₁ : f₁.Slicing oin oout), morseOperator s₀ k C = morseOperator s₁ k C) ∧
      ∃ (Z : TQFT 1 (ModuleCat.{u} k))
        (τ : ∀ (S : ClosedOrientedManifold 1) (p : ℕ),
          Fin p ≃ ConnectedComponents S.carrier → (Z.obj S ≃ₗ[k] ⨂[k]^p C)),
        (∀ o : Fin 0 ≃ ConnectedComponents (𝟙_ (ClosedOrientedManifold 1)).carrier,
          (τ (𝟙_ (ClosedOrientedManifold 1)) 0 o).toLinearMap ∘ₗ
              (Functor.LaxMonoidal.ε Z.toFunctor).hom =
            (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap) ∧
        (∀ (S S' : ClosedOrientedManifold 1) {p p' : ℕ}
          (o : Fin p ≃ ConnectedComponents S.carrier)
          (o' : Fin p' ≃ ConnectedComponents S'.carrier)
          (o'' : Fin (p + p') ≃ ConnectedComponents (S ⊗ S').carrier),
          (∀ i, o'' (Fin.castAdd p' i) = continuous_inl.connectedComponentsMap (o i)) →
          (∀ j, o'' (Fin.natAdd p j) = continuous_inr.connectedComponentsMap (o' j)) →
          (τ (S ⊗ S') (p + p') o'').toLinearMap ∘ₗ
              (Functor.LaxMonoidal.μ Z.toFunctor S S').hom =
            TensorPower.mulEquiv.toLinearMap ∘ₗ
              TensorProduct.map (τ S p o).toLinearMap (τ S' p' o').toLinearMap) ∧
        ∀ {S₀ S₁ : ClosedOrientedManifold 1} (W : BordismB S₀ S₁) {p q : ℕ}
          (oin : Fin p ≃ ConnectedComponents S₀.carrier)
          (oout : Fin q ≃ ConnectedComponents S₁.carrier) (f : AdaptedMorseFunction W)
          (s : f.Slicing oin oout),
          (τ S₁ q oout).toLinearMap ∘ₗ (Z.map (Hom.mk W)).hom =
            morseOperator s k C ∘ₗ (τ S₀ p oin).toLinearMap := by
  refine ⟨fun W p q oin oout => ⟨⟨nonempty_adaptedMorseFunction W,
    fun f => f.nonempty_slicing oin oout⟩,
    fun f s => ⟨fun i a => s.nonempty_circle_homeomorph i a,
      fun h => f.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint h,
      fun hc i => ?_⟩,
    fun f₀ f₁ s₀ s₁ => morseOperator_eq_morseOperator genusData k C s₀ s₁⟩,
    stateSumTQFT genusData k C, fun S p o => (reindex k (fun _ => C) o).symm,
    fun o => ?_, fun S S' p p' o o' o'' h h' => ?_, fun W p q oin oout f s => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hc
    obtain ⟨x, hx⟩ := s.exists_isElementaryOfIndex
      ⟨x₀, hx₀.2.1⟩ i
    obtain ⟨hdisc, hcap, hpants, hcopants⟩ := s.count_succ_of_isElementaryBetween i x
    refine ⟨?_, x, f.nondegenerate x hx.2.2.1, hx⟩
    rcases hx.2.2.2.2.2.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩
    · exact Or.inl (hdisc h)
    · exact Or.inr (hcap h)
    · exact Or.inr (hpants h)
    · exact Or.inl (hcopants h)
  · exact reindex_symm_comp_stateSumUnitEquiv k C o
  · exact reindex_symm_comp_stateSumTensorEquiv k C S S' o o' o'' h h'
  · have h1 : (reindex k (fun _ : Fin p => C) oin).toLinearMap ∘ₗ
        (reindex k (fun _ : Fin p => C) oin).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => (reindex k (fun _ : Fin p => C) oin).apply_symm_apply x
    rw [morseOperator_eq_stateSumMap genusData k C s]
    change (reindex k (fun _ : Fin q => C) oout).symm.toLinearMap ∘ₗ
        stateSumMap genusData k C W =
      ((reindex k (fun _ : Fin q => C) oout).symm.toLinearMap ∘ₗ stateSumMap genusData k C W ∘ₗ
        (reindex k (fun _ : Fin p => C) oin).toLinearMap) ∘ₗ
        (reindex k (fun _ : Fin p => C) oin).symm.toLinearMap
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, h1, LinearMap.comp_id]

end BordismB
