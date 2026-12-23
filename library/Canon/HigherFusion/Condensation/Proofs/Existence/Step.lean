import Canon.HigherFusion.Condensation.Proofs.Existence.Assembly
import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.Condensation.Proofs.Existence.MonoBase

/-!
# Splitting steps from steps for monomorphic monads

A splitting step for all monads follows from one for the monads which are monomorphisms out of one
injectively fibrant walking condensation monad: the base may be enlarged by a levelwise weak
equivalence with a section, and one model of the walking condensation suffices.

## Main results

* `HigherFusion.Condensation.exists_splitting_step_of_mono`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- **Monomorphic monads suffice for a splitting step.** -/
theorem exists_splitting_step_of_mono
    {R₀ : NUpleSimplicialSpace.{u} (n + 1)} {i₀ : condensationPresentation.{u} (n + 1) ⟶ R₀}
    (hi₀ : IsFreeOn i₀) (hR₀ : Canon.IsInjectivelyFibrant R₀)
    (hmono : ∀ B : NUpleSimplicialSpace.{u} (n + 1), IsCompleteNFoldSegal B →
      Canon.IsInjectivelyFibrant B → IsLocallyCondensationComplete B →
      ∃ (B' : NUpleSimplicialSpace.{u} (n + 1)) (g : B ⟶ B'), IsCompleteNFoldSegal B' ∧
        Canon.IsInjectivelyFibrant B' ∧ IsLocallyCondensationComplete B' ∧ IsFullyFaithful g ∧
        CondensatesExhaust g ∧ ∀ φ : modelMonad i₀ ⟶ B, Mono φ →
          SplitsIn i₀ (coherentNat.ofNatTrans (φ ≫ g)))
    (B : NUpleSimplicialSpace.{u} (n + 1)) (hB : IsCompleteNFoldSegal B)
    (fB : Canon.IsInjectivelyFibrant B) (lB : IsLocallyCondensationComplete B) :
    ∃ (B' : NUpleSimplicialSpace.{u} (n + 1)) (g : B ⟶ B'), IsCompleteNFoldSegal B' ∧
      Canon.IsInjectivelyFibrant B' ∧ IsLocallyCondensationComplete B' ∧ IsFullyFaithful g ∧
      CondensatesExhaust g ∧
      ∀ {R : NUpleSimplicialSpace.{u} (n + 1)} (i : condensationPresentation.{u} (n + 1) ⟶ R),
        IsFreeOn i → ∀ φ : (coherentNat (modelMonad i) B) _⦋0⦌,
          SplitsIn i ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ) := by
  obtain ⟨Bm, p, s, hBm, fBm, hp, hsp, hlift⟩ :=
    exists_monoBase (M := modelMonad i₀)
      ⟨⟨objMap i₀ (condensationPresentationX (n + 1)), fun v => by
        rw [hom_zeroIndex_ext v (𝟙 _), op_id, R₀.map_id]
        exact mem_componentsSubcomplex_zero.2 rfl⟩⟩ hB fB
  have hs : ∀ K, IsWeakEquivalence (s.app K) := fun K =>
    IsWeakEquivalence.of_comp_right (hp K) (by
      rw [show s.app K ≫ p.app K = 𝟙 (B.obj K) from congrArg (fun t => t.app K) hsp]
      exact isWeakEquivalence_id _)
  obtain ⟨B', g, hB', fB', lB', hg, hg', hsplit⟩ := hmono Bm hBm fBm
    ((isLocallyCondensationComplete_iff_of_levelwise p hBm hB hp).2 lB)
  obtain ⟨hf, hf'⟩ :=
    isFullyFaithful_condensatesExhaust_comp s g hB hBm hB' hs hg hg'
  refine ⟨B', s ≫ g, hB', fB', lB', hf, hf', fun i hi φ => ?_⟩
  refine splits_postcomp_of_fibrantModel (s ≫ g) fB hi₀ hR₀ (fun φ₀ => ?_) hi φ
  obtain ⟨α, hα⟩ := exists_ofNatTrans_eq fB (SSet.π₀.mk φ₀)
  obtain ⟨α', hα', hαp⟩ := hlift α
  refine SplitsIn.congr ?_ (hsplit α' hα')
  have h : SSet.π₀.mk (coherentNat.ofNatTrans (α ≫ s)) =
      SSet.π₀.mk (coherentNat.ofNatTrans α') := by
    refine (Bridge.isWeakEquivalence_postcomp _ hp fBm.kanComplex_obj
      fB.kanComplex_obj).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
      coherentNat.postcomp_ofNatTrans, Category.assoc, hsp, Category.comp_id, hαp]
  rw [← SSet.mapπ₀_mk (f := coherentNat.postcomp _ (s ≫ g)), ← hα, SSet.mapπ₀_mk,
    coherentNat.postcomp_ofNatTrans, ← Category.assoc, ← coherentNat.postcomp_ofNatTrans,
    ← coherentNat.postcomp_ofNatTrans (α ≫ s), ← SSet.mapπ₀_mk, ← h, SSet.mapπ₀_mk]

end HigherFusion.Condensation
