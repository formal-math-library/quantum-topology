/-
Walker's correction term in terms of the fundamental groups of a Heegaard splitting.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.Published5.CassonConventions
import Canon.Lemmas.Walker.Assembly.MarkedCount

/-!
# The correction term and the fundamental groups

The handlebodies of a Heegaard splitting and a marking of it give two sets of representations of the
free group of the Heegaard surface minus a disc.  Walker's correction term at an abelian class is
the number that all choices of its logarithms give for these two sets.

## Main results

* `ComparisonTheorems.Walker.isCorrectionTerm_iff`
-/

open Function Set SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {W₁ W₂ : Set M} {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}

section Inclusions

variable (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)

include hs

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The Heegaard surface fills the loops of the first handlebody. -/
theorem surjective_inclusionHom_left : Surjective (inclusionHom inter_subset_left hx₀) :=
  FarTopology.SkeinFloer.Splitting.surjective_map_surface_fst hs ⟨x₀, hx₀⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The Heegaard surface fills the loops of the second handlebody. -/
theorem surjective_inclusionHom_right : Surjective (inclusionHom inter_subset_right hx₀) :=
  FarTopology.SkeinFloer.Splitting.surjective_map_surface_snd hs ⟨x₀, hx₀⟩

variable (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)

include hm

/-- The basis of a marking gives standard generators of the group of the Heegaard surface. -/
theorem isStandardGenerators_inclusionHom :
    IsStandardGenerators
      ((inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ : _ →*
        FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) ∘ evenTerms c)
      (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ ∘ oddTerms c) := by
  obtain ⟨ℓ', c', hℓ', hc', h⟩ : ∃ (ℓ' : C(Circle, ↥(puncturedSurface W₁ W₂ ψ)))
      (c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)),
      (∀ z, (ℓ' z : M) = boundaryLoop ψ z) ∧
        FundamentalGroup.RepresentsLoop (commutatorWord c') ℓ' ∧
        IsStandardGenerators
          (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ ∘ evenTerms c')
          (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ ∘ oddTerms c') := by
    rcases g.eq_zero_or_pos with rfl | hg
    · obtain ⟨ℓ', c', _, _, hm', h⟩ := Published5.exists_isMarking_genus_zero hs hm.1 hx₀ hψ
      exact ⟨ℓ', c', hm'.2.1, hm'.representsLoop_commutatorWord, h⟩
    · obtain ⟨ℓ', c', hℓ', hc', -, h⟩ :=
        Casson.exists_freeGroupBasis_puncturedSurface hs hg hm.1 hψ
      exact ⟨ℓ', c', hℓ', hc', h⟩
  obtain rfl : ℓ' = ℓ :=
    ContinuousMap.ext fun z => Subtype.ext ((hℓ' z).trans (hm.2.1 z).symm)
  exact Casson.isStandardGenerators_of_isConj _ _ (hc'.isConj hm.representsLoop_commutatorWord) _ h

/-- The surface minus a disc fills the loops of the surface. -/
theorem surjective_inclusionHom_sdiff :
    Surjective (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ : _ →*
      FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) :=
  (surjective_and_ker_eq_of_isStandardGenerators _ _ (isStandardGenerators_inclusionHom hs hm)).1

/-- The boundary of the disc is contractible in the surface. -/
theorem inclusionHom_commutatorProd :
    (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ : _ →*
      FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) (commutatorProd (evenTerms c) (oddTerms c) g) = 1 :=
  (map_commutatorProd _ _ _ _).trans
    (isStandardGenerators_inclusionHom hs hm).commutatorProd_eq_one

/-- **Walker's correction term** as the number that all choices of logarithms give. -/
theorem isCorrectionTerm_iff {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
      Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {χ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Circle} {r : ℝ} :
    r ∈ correctionValues c (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
        (inclusionHom inter_subset_left hx₀) (inclusionHom inter_subset_right hx₀) Φ
        (RepSpace.mk (abelianRep χ)) ↔
      IsCorrectionTerm c
        (fun s => movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
          (inclusionHom inter_subset_left hx₀) (Φ s))
        (movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
          (inclusionHom inter_subset_right hx₀) id)
        (χ.comp (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)) r :=
  mem_correctionValues_iff (c := c) (χ := χ) (r := r) hΦ
    (surjective_inclusionHom_sdiff hs hm) (surjective_inclusionHom_left hs)
    (surjective_inclusionHom_right hs) x₁ x₂

end Inclusions

end ComparisonTheorems.Walker
