import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Weak equivalences detected on pieces

A map of Kan complexes is a weak equivalence as soon as every lifting problem against the
boundary of a simplex comes from one for a weak equivalence of Kan complexes that maps to it.
For a map that is natural in a diagram this reduces the question to small subdiagrams.

## Main results

* `CobordismLurie.AnyUniverse.isWeakEquivalence_of_factors`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.AnyUniverse

open HigherCat

/-- **Detection on pieces**: a map of Kan complexes is a weak equivalence when each of its lifting
problems against a boundary factors through one of a weak equivalence of Kan complexes. -/
theorem isWeakEquivalence_of_factors {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
    (f : A ⟶ B)
    (h : ∀ (l : ℕ) (σ : (∂Δ[l] : SSet.{u}) ⟶ A) (τ : Δ[l] ⟶ B), σ ≫ f = ∂Δ[l].ι ≫ τ →
      ∃ (A' B' : SSet.{u}) (_ : SSet.KanComplex A') (_ : SSet.KanComplex B') (f' : A' ⟶ B')
        (p : A' ⟶ A) (q : B' ⟶ B), IsWeakEquivalence f' ∧ p ≫ f = f' ≫ q ∧
        ∃ (σ' : (∂Δ[l] : SSet.{u}) ⟶ A') (τ' : Δ[l] ⟶ B'),
          σ' ≫ p = σ ∧ τ' ≫ q = τ ∧ σ' ≫ f' = ∂Δ[l].ι ≫ τ') :
    IsWeakEquivalence f := by
  rw [← HigherCat.Bridge.isWeakEquivalence_iff]
  refine Canon.isWeakEquivalence_of_deformed_lifts f (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) (whiskerRight_fst _ _) fun l σ τ w ↦ ?_
  obtain ⟨A', B', _, _, f', p, q, hf', hpq, σ', τ', hσ, hτ, w'⟩ := h l σ τ w
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f'
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have hp : Canon.IsWeakEquivalence d.p := by
    rw [HigherCat.Bridge.isWeakEquivalence_iff]
    exact HigherCat.IsWeakEquivalence.of_comp_left ((HigherCat.Bridge.isWeakEquivalence_iff d.i).1
      (Canon.IsWeakEquivalence.of_anodyne d.hi)) (d.fac.symm ▸ hf')
  obtain ⟨r, H, hr, H₀, H₁, Hrel⟩ := Canon.exists_deformation_retraction_of_anodyne d.hi
  have := Canon.IsWeakEquivalence.rlp_of_fibration hp
    (∂Δ[l] : (Δ[l] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (σ' ≫ d.i) ∂Δ[l].ι d.p τ' :=
    ⟨by rw [Category.assoc, d.fac, w']⟩
  refine ⟨sq.lift ≫ r ≫ p, sq.lift ▷ _ ≫ H ≫ d.p ≫ q, fst _ _ ≫ σ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SSet.ι₀, SSet.ι₁]
  · rw [sq.fac_left_assoc, Category.assoc, reassoc_of% hr, hσ]
    simp [SSet.ι₁]
  · rw [SSet.ι₀_comp_assoc, reassoc_of% H₀, sq.fac_right_assoc, hτ]
    simp [SSet.ι₁]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% H₁, reassoc_of% d.fac, ← hpq]
    simp only [Category.assoc]
  · rw [← comp_whiskerRight_assoc, sq.fac_left, comp_whiskerRight_assoc, reassoc_of% Hrel,
      whiskerRight_fst_assoc, reassoc_of% d.fac, Category.assoc, ← hpq, reassoc_of% hσ]

end CobordismLurie.AnyUniverse
