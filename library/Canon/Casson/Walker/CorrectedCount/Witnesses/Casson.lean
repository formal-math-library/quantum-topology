/-
Walker's corrected count of an integral homology sphere is Casson's intersection number.
-/
import Canon.Casson.Walker.CorrectedCount.Witnesses.Central
import Canon.Lemmas.Published5.CassonConventions

/-!
# The corrected count of an integral homology sphere

The only abelian representation of an integral homology sphere is the trivial one, and its
correction term is zero.  So the corrected count is minus the intersection number of the
representation spaces of the two handlebodies, if these are transverse.

## Main results

* `ComparisonTheorems.Walker.isCorrectedCount_of_isCassonOrientation`
-/

open Casson.IsCassonOrientation Matrix Set SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {W₁ W₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂}

/-- **The corrected count of an integral homology sphere** is minus the intersection number of the
representation spaces of the two handlebodies, with the orientations of Casson's conventions. -/
theorem isCorrectedCount_of_isCassonOrientation (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    [HasTraceCharts (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6))
      (irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩))}
    (ho : Casson.IsCassonOrientation g o W₁ W₂ x₀ hx₀ hs o₁ o₂ oS)
    {r₁ : irreducibleLocus (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) →
      irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩)}
    {r₂ : irreducibleLocus (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) →
      irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩)}
    (hr₁ : IsMovedRestriction (inclusionHom inter_subset_left hx₀) id r₁)
    (hr₂ : IsMovedRestriction (inclusionHom inter_subset_right hx₀) id r₂)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    IsCorrectedCount o hs (-Manifold.intersectionNumber o₁ o₂ oS r₁ r₂) := by
  obtain ⟨hM, ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩, hall⟩ := ho
  obtain ⟨hor, hoS⟩ := hall ψ hψ ℓ c x₁ x₂ hm
  have h1 : Manifold3.firstHomologyOrder M = 1 := by
    have := hM.2.2.2.2.2
    exact Nat.card_unique
  have hπ := InstantonFloer.Closed.commutator_eq_top_of_isIntegralHomologySphere hM x₀
  have hj₁ := FarTopology.SkeinFloer.Splitting.surjective_map_surface_fst hs ⟨x₀, hx₀⟩
  have hj₂ := FarTopology.SkeinFloer.Splitting.surjective_map_surface_snd hs ⟨x₀, hx₀⟩
  obtain ⟨hp, -⟩ := surjective_and_ker_eq_of_isStandardGenerators c
    (inclusionHom sdiff_subset hψ) hoS.1
  have hA : ∀ χ, abelianRep χ ∈ movedRestrictions (inclusionHom sdiff_subset hψ)
      (inclusionHom inter_subset_left hx₀) id ∩ movedRestrictions (inclusionHom sdiff_subset hψ)
        (inclusionHom inter_subset_right hx₀) id → χ ^ 2 = 1 := fun χ hχ => by
    obtain ⟨χ₁, e₁⟩ := exists_comp_eq_of_abelianRep_mem hp hj₁ hχ.1
    obtain ⟨χ₂, e₂⟩ := exists_comp_eq_of_abelianRep_mem hp hj₂ hχ.2
    obtain ⟨rfl, -⟩ := Published5.eq_one_of_perfect hs hπ hx₀ χ₁ χ₂
      ((MonoidHom.cancel_right hp).1 (e₁.symm.trans e₂))
    exact (congrArg (· ^ 2) e₁).trans (one_pow 2)
  have key := fun (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) _) o₂ ho₁ ho₂ =>
    isCorrectedIntersection_neg_intersectionNumber (o₁ := o₁) (o₂ := o₂) (c := c)
      (p := inclusionHom sdiff_subset hψ) (x₁ := x₁) (x₂ := x₂) hj₁ hj₂ (fun f₁ f₂ hf =>
        AddMonoidHom.toMultiplicativeRight.injective (Published5.eq_one_of_perfect hs hπ hx₀
          (AddMonoidHom.toMultiplicativeRight f₁) (AddMonoidHom.toMultiplicativeRight f₂)
          (MonoidHom.ext hf)).1) hA hr₁ hr₂ ht ho₁ ho₂ hoS
  refine ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, fun _ => 1, hm, .one, ?_⟩
  rw [h1, Nat.cast_one, one_mul]
  rcases hor with ⟨ho₁, ho₂⟩ | ⟨ho₁, ho₂⟩
  · exact key _ _ ho₁ ho₂
  · have := key _ _ ho₁ ho₂
    rwa [Manifold.intersectionNumber_neg_left, Manifold.intersectionNumber_neg_right,
      neg_neg] at this

end ComparisonTheorems.Walker

end
