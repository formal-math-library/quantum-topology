/-
The corrected intersection number of the quaternion splitting.
-/
import Canon.Casson.Walker.CorrectedCount.Witnesses.Central
import Canon.Lemmas.Walker.Quaternion.Characters
import Canon.Lemmas.Walker.Quaternion.Number

/-!
# The corrected intersection number of the quaternion splitting

For the Heegaard splitting of genus two of a manifold with the quaternion group, one irreducible
class and the four characters with values `1` and `-1` come from both handlebodies.  The correction
terms of these characters are zero, so the corrected intersection number is `1`, whatever the
isotopy.

## Main results

* `ComparisonTheorems.Walker.isCorrectedIntersection_quaternion`
-/

open Casson.IsCassonOrientation Matrix SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
  {c : FreeGroupBasis (Fin (2 * 2)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {x₁ : FreeGroupBasis (Fin 2) G₁} {x₂ : FreeGroupBasis (Fin 2) G₂}

/-- **The corrected intersection number of the quaternion splitting** is `1`, for all isotopies. -/
theorem isCorrectedIntersection_quaternion [HasTraceCharts G₁ (3 * 2 - 3)]
    [HasTraceCharts G₂ (3 * 2 - 3)] [HasTraceCharts Γ (6 * 2 - 6)]
    (h : Quaternion.IsSplitting (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) j₁ j₂ x₁
      x₂) : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ (fun _ => 1) 1 ∧
    ∀ Φ w, IsStratifiedIsotopy Φ → IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w → w = 1 := by
  obtain ⟨hj₁, hj₂⟩ := h.surjective
  obtain ⟨o₁, ho₁⟩ := Casson.exists_isPresentationOrientation x₁
  obtain ⟨o₂, ho₂⟩ := Casson.exists_isPresentationOrientation x₂
  obtain ⟨oS, hoS⟩ := Casson.exists_isSymplecticOrientation h.gens
  obtain ⟨r₁, hr₁⟩ : ∃ r, IsMovedRestriction j₁ id r :=
    have ⟨_, h, _⟩ := IsStratifiedIsotopy.one.exists_isMovedRestriction (m := 3 * 2 - 3)
      (n := 6 * 2 - 6) hj₁ (hasTangentCharts_of_freeGroupBasis x₁)
    ⟨_, h 1⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, IsMovedRestriction j₂ id r :=
    have ⟨_, h, _⟩ := IsStratifiedIsotopy.one.exists_isMovedRestriction (m := 3 * 2 - 3)
      (n := 6 * 2 - 6) hj₂ (hasTangentCharts_of_freeGroupBasis x₂)
    ⟨_, h 1⟩
  have hA : ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ id ∩ movedRestrictions p j₂ id → χ ^ 2 = 1 := by
    rintro χ ⟨⟨σ₁, h₁⟩, σ₂, h₂⟩
    exact h.sq_eq_one h₁ h₂
  obtain ⟨ht, hn⟩ := h.transverse_and_intersectionNumber_eq ho₁ ho₂ hoS hr₁ hr₂
  refine ⟨?_, fun Φ w hΦ hw => ?_⟩
  · have := isCorrectedIntersection_neg_intersectionNumber hj₁ hj₂ (fun _ _ => h.eq_zero) hA hr₁
      hr₂ ht ho₁ ho₂ hoS
    rw [hn] at this
    simpa using this
  · obtain ⟨o₁, o₂, oS, ho₁, ho₂, hoS, rfl⟩ := hw.exists_eq_neg_intersectionNumber hj₁ hj₂
      (fun _ _ => h.eq_zero) hA hr₁ hr₂ ht hΦ
    rw [(h.transverse_and_intersectionNumber_eq ho₁ ho₂ hoS hr₁ hr₂).2]
    norm_num

end ComparisonTheorems.Walker

end
