import Canon.Bridge.Proofs.HigherCat.Morita.PredicateFamily
import Canon.Bridge.Proofs.HigherCat.Morita.UpleSpaces
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Homotopy
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Uple spaces of composite algebras along categorical equivalences

A categorical equivalence over `N((Δⁿ)ᵒᵖ)` matches the stability of composite algebras under
restriction and induces a levelwise weak equivalence of their uple spaces.

## Main results

* `HigherCat.Bridge.predStable_isComposite_iff_of_isCategoricalEquivalence`
* `HigherCat.Bridge.isWeakEquivalence_predUpleMap_of_isCategoricalEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n : ℕ} {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} [InnerFibration p] {f : C' ⟶ C}
  [InnerFibration (f ≫ p)] (hf : IsCategoricalEquivalence_o f)
include hf

/-- Stability of composite algebras corresponds along a categorical equivalence over the base. -/
theorem predStable_isComposite_iff_of_isCategoricalEquivalence :
    PredStable (f ≫ p) (DeltaAlg.IsComposite (f ≫ p)) ↔ PredStable p (DeltaAlg.IsComposite p) := by
  refine ⟨fun h => ?_, fun h => predStable_of_comp rfl h fun I M _ =>
    DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence p f hf I M⟩
  obtain ⟨P, σ, τ, c, hσ, hτ, hbase, -, -⟩ := exists_span_of_isCategoricalEquivalence p f hf
  have hP : PredStable (σ ≫ f ≫ p) (DeltaAlg.IsComposite (σ ≫ f ≫ p)) :=
    predStable_of_comp rfl h fun I M _ => DeltaAlg.isComposite_comp_iff_of_rlp hσ _ I M
  exact predStable_of_rlp hτ hbase hP fun I M _ => by
    rw [← hbase]
    exact DeltaAlg.isComposite_comp_iff_of_rlp hτ p I M

/-- A categorical equivalence over the base induces weak equivalences of the spaces of composite
algebras. -/
theorem isWeakEquivalence_predUpleMap_of_isCategoricalEquivalence
    (hQ : PredStable (f ≫ p) (DeltaAlg.IsComposite (f ≫ p)))
    (hP : PredStable p (DeltaAlg.IsComposite p))
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ f ≫ p = NDelta.overProj.{u} I →
      DeltaAlg.IsComposite (f ≫ p) I M → DeltaAlg.IsComposite p I (M ≫ f))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((predUpleMap f hQ hP rfl hQP).app K) := by
  obtain ⟨P, σ, τ, c, hσ, hτ, hbase, hcσ, hcτ⟩ := exists_span_of_isCategoricalEquivalence p f hf
  let R := DeltaAlg.IsComposite (σ ≫ f ≫ p)
  have cσ : ∀ I M, R I M ↔ DeltaAlg.IsComposite (f ≫ p) I (M ≫ σ) :=
    fun I M => DeltaAlg.isComposite_comp_iff_of_rlp hσ _ I M
  have cτ : ∀ I M, R I M ↔ DeltaAlg.IsComposite p I (M ≫ τ) := fun I M => by
    show DeltaAlg.IsComposite (σ ≫ f ≫ p) I M ↔ _
    rw [← hbase]
    exact DeltaAlg.isComposite_comp_iff_of_rlp hτ p I M
  have hR : PredStable (σ ≫ f ≫ p) R := predStable_of_comp rfl hQ fun I M _ => cσ I M
  have hc : c ≫ σ ≫ f ≫ p = f ≫ p := by rw [← Category.assoc, hcσ, Category.id_comp]
  have hQR : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ f ≫ p = NDelta.overProj.{u} I →
      DeltaAlg.IsComposite (f ≫ p) I M → R I (M ≫ c) := fun I M _ h => by
    rw [cσ, Category.assoc, hcσ, Category.comp_id]
    exact h
  let mσ := predUpleMap σ hR hQ rfl fun I M _ => (cσ I M).1
  let mτ := predUpleMap τ hR hP hbase fun I M _ => (cτ I M).1
  let c' := predUpleMap c hQ hR hc hQR
  have e₁ : c' ≫ mσ = 𝟙 _ := (cancel_mono (predUpleIncl hQ)).1 <| by
    rw [Category.assoc, predUpleMap_predUpleIncl, ← Category.assoc, predUpleMap_predUpleIncl,
      Category.assoc, ← Functor.map_comp, hcσ, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
  have e₂ : c' ≫ mτ = predUpleMap f hQ hP rfl hQP := (cancel_mono (predUpleIncl hP)).1 <| by
    rw [Category.assoc, predUpleMap_predUpleIncl, ← Category.assoc, predUpleMap_predUpleIncl,
      Category.assoc, ← Functor.map_comp, hcτ, predUpleMap_predUpleIncl]
  have wσ : IsWeakEquivalence (mσ.app K) :=
    (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp
      (rlp_predUpleMap σ hR hQ rfl hσ _ (fun I M _ => (cσ I M).2) K))
  have wτ : IsWeakEquivalence (mτ.app K) :=
    (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp
      (rlp_predUpleMap τ hR hP hbase hτ _ (fun I M _ => (cτ I M).2) K))
  have wc : IsWeakEquivalence (c'.app K) := by
    refine IsWeakEquivalence.of_comp_right wσ ?_
    rw [← NatTrans.comp_app, e₁]
    exact (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso _)
  rw [← e₂, NatTrans.comp_app]
  exact wc.comp wτ

end HigherCat.Bridge
