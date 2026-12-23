/-
Walker's correction term changes its sign with the orientation of the manifold.
-/
import Canon.Casson.Walker.CorrectionTerm.Witnesses.Splitting
import Canon.Lemmas.Casson.ReversedMarking
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Walker.Frames.Symmetry

/-!
# The correction terms of the manifold with the opposite orientation

A marking of a Heegaard splitting becomes one for the opposite orientation of the manifold when the
chart is reflected, the basis of the punctured surface is listed in the reverse order, and the basis
of the first handlebody is replaced by the inverses.  This changes the sign of the correction terms.

## Main results

* `ComparisonTheorems.Walker.exists_isMarking_neg_isCorrectionTerm`
-/

open Casson Casson.IsCassonOrientation Set SU2Rep
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {W₁ W₂ : Set M} {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}

/-- A marking for the opposite orientation with the opposite correction terms. -/
theorem exists_isMarking_neg_isCorrectionTerm (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    ∃ (ψ' : EuclideanSpace ℝ (Fin 3) → M) (hψ' : x₀ ∈ puncturedSurface W₁ W₂ ψ')
      (ℓ' : C(Circle, ↥(puncturedSurface W₁ W₂ ψ')))
      (c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ') ⟨x₀, hψ'⟩))
      (x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)),
      IsMarking (-o) W₁ W₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂ ∧
      ∀ {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ)}, IsStratifiedIsotopy Φ →
        ∀ (χ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Circle) (r : ℝ),
          IsCorrectionTerm c
            (fun s => movedRestrictions
              (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ ⊆ W₁ ∩ W₂) hψ)
              (inclusionHom (inter_subset_left : W₁ ∩ W₂ ⊆ W₁) hx₀) (Φ s))
            (movedRestrictions
              (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ ⊆ W₁ ∩ W₂) hψ)
              (inclusionHom (inter_subset_right : W₁ ∩ W₂ ⊆ W₂) hx₀) id)
            (χ.comp (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ ⊆ W₁ ∩ W₂) hψ)) r →
          IsCorrectionTerm c'
            (fun s => movedRestrictions
              (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ' ⊆ W₁ ∩ W₂) hψ')
              (inclusionHom (inter_subset_left : W₁ ∩ W₂ ⊆ W₁) hx₀) (Φ s))
            (movedRestrictions
              (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ' ⊆ W₁ ∩ W₂) hψ')
              (inclusionHom (inter_subset_right : W₁ ∩ W₂ ⊆ W₂) hx₀) id)
            (χ.comp (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ' ⊆ W₁ ∩ W₂) hψ'))
            (-r) := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_reflection
  obtain ⟨x₁', hx₁'⟩ := exists_basis_inv x₁
  have key : ∀ (P : Set M) (_ : P = puncturedSurface W₁ W₂ ψ) (hx : x₀ ∈ P) (hP : P ⊆ W₁ ∩ W₂),
      ∃ (ℓ' : C(Circle, ↥P)) (c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥P ⟨x₀, hx⟩)),
        (∀ z, (ℓ' z : M) = boundaryLoop ψ z⁻¹) ∧
        FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (polygonLoop c').symm) ℓ' ∧
        IsPositiveBasis c' x₁' x₂ (inclusionHom (hP.trans inter_subset_left) hx)
          (inclusionHom (hP.trans inter_subset_right) hx) ∧
        ∀ {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
            Matrix.specialUnitaryGroup (Fin 2) ℂ)}, IsStratifiedIsotopy Φ →
          ∀ (χ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Circle) (r : ℝ),
            IsCorrectionTerm c
              (fun s => movedRestrictions
                (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ ⊆ W₁ ∩ W₂) hψ)
                (inclusionHom (inter_subset_left : W₁ ∩ W₂ ⊆ W₁) hx₀) (Φ s))
              (movedRestrictions
                (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ ⊆ W₁ ∩ W₂) hψ)
                (inclusionHom (inter_subset_right : W₁ ∩ W₂ ⊆ W₂) hx₀) id)
              (χ.comp (inclusionHom (sdiff_subset : puncturedSurface W₁ W₂ ψ ⊆ W₁ ∩ W₂) hψ)) r →
            IsCorrectionTerm c' (fun s => movedRestrictions (inclusionHom hP hx)
                (inclusionHom inter_subset_left hx₀) (Φ s))
              (movedRestrictions (inclusionHom hP hx) (inclusionHom inter_subset_right hx₀) id)
              (χ.comp (inclusionHom hP hx)) (-r) := by
    rintro _ rfl hx hP
    refine ⟨ℓ.comp ⟨fun z => z⁻¹, continuous_inv⟩, c.reindex Fin.revPerm, fun z => hm.2.1 _, ?_,
      ?_, fun _ χ r h => ?_⟩
    · rw [fromPath_symm_polygonLoop]
      exact (commutatorWord_rev c).symm ▸ hm.representsLoop_commutatorWord.inv fun z => rfl
    · have := isPositiveBasis_rev hx₁' hm.2.2.2
      exact this
    · first
        | exact h.rev
        | exact IsCorrectionNumber.rev h
  have hP := puncturedSurface_reflection (H₁ := W₁) (H₂ := W₂) (ψ := ψ) hs₁
  obtain ⟨ℓ', c', hℓ, hc, hpos, h⟩ := key _ hP (hP ▸ hψ) sdiff_subset
  have hm' : IsMarking (-o) W₁ W₂ x₀ hx₀ (ψ ∘ s) (hP ▸ hψ) ℓ' c' x₁' x₂ :=
    ⟨isDiscChart_reflection hs₁ hs₂ hm.1,
      fun z => (hℓ z).trans (boundaryLoop_reflection hs₁ z).symm, hc, hpos⟩
  exact ⟨ψ ∘ s, hP ▸ hψ, ℓ', c', x₁', hm', fun hΦ χ r h' => h hΦ χ r h'⟩

end ComparisonTheorems.Walker
