/-
Walker's correction term does not depend on the marking of the Heegaard splitting.
-/
import Canon.Casson.Walker.CorrectionTerm.Witnesses.Splitting
import Canon.Lemmas.Casson.AllMarkings
import Canon.Lemmas.Walker.Marking.Change

/-!
# The correction terms of two markings

Two markings of a Heegaard splitting may have their discs at different places of the Heegaard
surface, and different bases.  An isotopy of the surface carries one disc to the other.  So the
correction terms of the two markings agree.

## Main results

* `ComparisonTheorems.Walker.IsCorrectionTerm.of_isMarking`
-/

open Function Set SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {W₁ W₂ : Set M} {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}
  {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ} {hψ' : x₀ ∈ puncturedSurface W₁ W₂ ψ'}
  {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))} {ℓ' : C(Circle, ↥(puncturedSurface W₁ W₂ ψ'))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
  {c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ') ⟨x₀, hψ'⟩)}
  {x₁ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
  {x₂ x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}
  {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
    Matrix.specialUnitaryGroup (Fin 2) ℂ)}
  {v : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Circle} {r : ℝ}

/-- The correction terms of one marking are those of every other one with the same base point, when
the planes of adapted charts cover the surface. -/
theorem IsCorrectionTerm.of_isMarking (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    (hcov : ∀ y ∈ W₁ ∩ W₂, ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o W₁ W₂ φ ∧ y ∈ range φ)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hm' : IsMarking o W₁ W₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂')
    (hΦ : ∀ (s : ℝ) (a : Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (ρ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
      Φ s ((MulAut.conj a).toMonoidHom.comp ρ) = (MulAut.conj a).toMonoidHom.comp (Φ s ρ))
    (h : IsCorrectionTerm c
      (fun s => movedRestrictions
        (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
        (inclusionHom (A := W₁ ∩ W₂) inter_subset_left hx₀) (Φ s))
      (movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
        (inclusionHom (A := W₁ ∩ W₂) inter_subset_right hx₀) id)
      (v.comp (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)) r) :
    IsCorrectionTerm c'
      (fun s => movedRestrictions
        (inclusionHom (A := puncturedSurface W₁ W₂ ψ') sdiff_subset hψ')
        (inclusionHom (A := W₁ ∩ W₂) inter_subset_left hx₀) (Φ s))
      (movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ') sdiff_subset hψ')
        (inclusionHom (A := W₁ ∩ W₂) inter_subset_right hx₀) id)
      (v.comp (inclusionHom (A := puncturedSurface W₁ W₂ ψ') sdiff_subset hψ')) r := by
  obtain ⟨b, hb, hbc⟩ :=
    Casson.exists_isMarking_transport hs.isConnected_inter.isPreconnected hcov hm hm'
  let e := b.repr.trans c'.repr.symm
  have he (i) : c' i = e (b i) := (congrArg c'.repr.symm (b.repr_apply_coe i)).symm
  have hp : (inclusionHom (A := puncturedSurface W₁ W₂ ψ') sdiff_subset hψ').comp (e : _ →* _) =
      inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ :=
    b.ext_hom _ _ fun i => (congrArg _ (he i)).symm.trans (hbc i).symm
  have hQ {H : Set M} (hH : W₁ ∩ W₂ ⊆ H) (φ ρ) :
      ρ ∈ movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ') sdiff_subset hψ')
        (inclusionHom hH hx₀) φ ↔ ρ.comp (e : _ →* _) ∈
      movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
        (inclusionHom hH hx₀) φ := by
    rw [← hp]
    exact exists_congr fun σ => (MonoidHom.cancel_right e.surjective).symm
  refine isCorrectionTerm_of_mulEquiv e he (fun s => hQ inter_subset_left (Φ s))
    (hQ inter_subset_right id) ?_
  rw [MonoidHom.comp_assoc, hp]
  exact isCorrectionTerm_of_isConj (Casson.isConj_commutatorWord_of_isMarking hm hb)
    (fun s => comp_conj_mem_movedRestrictions_iff fun _ _ => hΦ s _ _)
    (comp_conj_mem_movedRestrictions_iff fun _ _ => rfl) h

end ComparisonTheorems.Walker
