/-
The cover of an outer incidence locus by the pieces of a composite.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeIdeal

/-!
# The cover of an outer incidence locus by the pieces of a composite

If the middle chain of a composable triple is determined by the outer two and exists where they are
related, there is one function for each chart of the middle chains: they generate the unit ideal
with that of the outer locus, and over an intersection of middle charts the ring of the composite is
that of the outer locus with their product inverted.

## Main results

* `CautisKamnitzer.exists_tripleCover`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {R Q : Type} [CommRing R] [Algebra ℂ R] [CommRing Q] [Algebra ℂ Q]
  {N n N' n' N'' n'' : ℕ} {Rel₁ : ChainRelation N n N' n'} {Rel₂ : ChainRelation N' n' N'' n''}
  {Rel₃ : ChainRelation N n N'' n''} {M₀ : Chain R N n} {L₀ : Chain Q N'' n''}
  {S : Finset (Frame N n)} {U : Finset (Frame N'' n'')} {I₃ : Ideal (R ⊗[ℂ] Q)}

/-- **The pieces of a composite with a determined middle chain cover the outer locus.** -/
theorem exists_tripleCover (hR : M₀.IsUniversalFor S) (hQ : L₀.IsUniversalFor U)
    (hI₃ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I₃, φ x = 0) ↔ Rel₃ A (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (L₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
    (hm : n' ≤ N') (hnat₁ : Rel₁.IsNatural) (hnat₂ : Rel₂.IsNatural)
    (hcomp : ∀ (A : Type) [CommRing A] (M : Chain A N n) (K : Chain A N' n')
      (L : Chain A N'' n''), Rel₁ A M K → Rel₂ A K L → Rel₃ A M L)
    (huniq : ∀ (A : Type) [CommRing A] (M : Chain A N n) (K K' : Chain A N' n')
      (L : Chain A N'' n''), Rel₁ A M K → Rel₂ A K L → Rel₁ A M K' → Rel₂ A K' L → K = K')
    (hlift : ∀ (A : Type) [CommRing A] (M : Chain A N n) (L : Chain A N'' n''),
      (∀ s ∈ S, M.IsFramedBy s) → (∀ u ∈ U, L.IsFramedBy u) → Rel₃ A M L →
        ∃ K : Chain A N' n', Rel₁ A M K ∧ Rel₂ A K L ∧ ∃ s, K.IsFramedBy s) :
    ∃ g : Frame N' n' → R ⊗[ℂ] Q,
      Ideal.span (g '' Set.range fun w => stackFrame w hm) ⊔ I₃ = ⊤ ∧
      ∀ (P : Type) [CommRing P] [Algebra ℂ P] (K₀ : Chain P N' n') (T : Finset (Frame N' n'))
        (I₁ : Ideal (R ⊗[ℂ] P)) (I₂ : Ideal (P ⊗[ℂ] Q)),
        K₀.IsUniversalFor T →
        (∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
          (∀ x ∈ I₁, φ x = 0) ↔
            Rel₁ A (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
              (K₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) →
        (∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
          (∀ x ∈ I₂, φ x = 0) ↔
            Rel₂ A (K₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
              (L₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) →
        IsAwayPiece
          (Algebra.TensorProduct.includeRight : R ⊗[ℂ] Q →ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q)).toRingHom
          I₃ (∏ t ∈ T, g t) (tripleIdeal I₁ I₂) := by
  classical
  obtain ⟨M, L, hW, hM, hL⟩ := exists_isLocusRing_of_ideal hR hQ hI₃
  obtain ⟨K, h₁, h₂, s₀, hs₀⟩ := hlift _ M L hW.1 hW.2.1 hW.2.2.1
  obtain ⟨g₀, hg₀, hT⟩ := exists_isCompositeRing_away hnat₁ hnat₂ hcomp huniq hW h₁ h₂ hs₀
  choose g hg using fun t => Ideal.Quotient.mk_surjective (I := I₃) (g₀ t)
  obtain rfl : g₀ = fun t => Ideal.Quotient.mk I₃ (g t) := funext fun t => (hg t).symm
  refine ⟨g, ?_, fun P _ _ K₀ T I₁ I₂ hP h₁' h₂' => ?_⟩
  · have htop := span_eq_top_of_isFramedBy_iff hm K hg₀
      (Ts := Set.range fun w => stackFrame w hm) fun w => ⟨w, rfl⟩
    have hmap : (Ideal.span (g '' Set.range fun w => stackFrame w hm)).map
        (Ideal.Quotient.mk I₃) = ⊤ := by
      rw [Ideal.map_span, ← Set.image_comp]
      exact htop
    have h := congrArg (Ideal.comap (Ideal.Quotient.mk I₃)) hmap
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h
  · let L' := Localization.Away (∏ t ∈ T, Ideal.Quotient.mk I₃ (g t))
    have : IsLocalization.Away (Ideal.Quotient.mk I₃ (∏ t ∈ T, g t)) L' := by
      rw [map_prod]
      infer_instance
    refine exists_triplePieces h₁' h₂' hR hP hQ (∏ t ∈ T, g t) (L' := L') (hT T) ?_ ?_
    · rw [hM]
      exact map_map _ _ _
    · rw [hL]
      exact map_map _ _ _

end CautisKamnitzer

end
