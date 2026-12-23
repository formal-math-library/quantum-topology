/-
The corrected intersection number when all common characters have trivial square.
-/
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.Frames.Existence
import Canon.Lemmas.Walker.Passage.CleanIsotopy
import Canon.Lemmas.Walker.Turning.Handlebody

/-!
# Splittings whose common characters have trivial square

The common abelian representations of the two handlebodies are then central, and their correction
terms are zero.  If the representation spaces of the handlebodies are transverse, the corrected
intersection number is minus their intersection number, whatever the isotopy.

## Main results

* `ComparisonTheorems.Walker.isCorrectedIntersection_neg_intersectionNumber`
* `ComparisonTheorems.Walker.IsCorrectedIntersection.exists_eq_neg_intersectionNumber`
-/

open Casson.IsCassonOrientation Function Matrix SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
  [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
  {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
  (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
  (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
    (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
  (hA : ∀ χ : F →* Circle, abelianRep χ ∈ movedRestrictions p j₁ id ∩ movedRestrictions p j₂ id →
    χ ^ 2 = 1)
  (hr₁ : IsMovedRestriction j₁ id r₁) (hr₂ : IsMovedRestriction j₂ id r₂)
  (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂)

include hj₁ hj₂ hj hA hr₁ hr₂ ht

/-- Without an isotopy the corrected intersection number is minus the intersection number. -/
theorem isCorrectedIntersection_neg_intersectionNumber
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) oS) :
    IsCorrectedIntersection c p j₁ j₂ x₁ x₂ (fun _ => 1)
      (-Manifold.intersectionNumber o₁ o₂ oS r₁ r₂) := by
  obtain ⟨hp, -⟩ := surjective_and_ker_eq_of_isStandardGenerators c p hoS.1
  have hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1 := by
    rw [← hoS.1.commutatorProd_eq_one, map_commutatorProd]
  choose! J hJ using fun χ => exists_isCorrectionTerm .one c hp hR hj₁ hj₂ x₁ x₂ (s := 1) (χ := χ)
  refine ⟨o₁, o₂, oS, r₁, r₂, J, ho₁, ho₂, hoS, hr₁, hr₂, ht, fun χ hχ =>
    ⟨meetCleanly_movedRestrictions_of_sq_eq_one .one 1 x₁ x₂ hp hj₁ hj₂ hj (hA χ hχ) hχ, hJ χ hχ⟩,
    ?_⟩
  refine Eq.symm ((congrArg (fun s => s / 2 - _) (finsum_mem_eq_zero_of_forall_eq_zero
    fun χ hχ => (hJ χ hχ).eq_zero_of_sq_eq_one .one hp hR hj₁ hj₂ x₁ x₂ (hA χ hχ))).trans ?_)
  simp

/-- **The isotopy does not matter**: every corrected intersection number is minus the intersection
number of the representation spaces of the handlebodies. -/
theorem IsCorrectedIntersection.exists_eq_neg_intersectionNumber
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ) {w : ℝ}
    (h : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w) :
    ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁))
      (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂))
      (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)),
      IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
      IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∧
      IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) oS ∧
      w = -Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  obtain ⟨o₁, o₂, oS, r₁', r₂', J, ho₁, ho₂, hoS, hr₁', hr₂', ht', hJ, rfl⟩ := h
  obtain ⟨hp, -⟩ := surjective_and_ker_eq_of_isStandardGenerators c p hoS.1
  have hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1 := by
    rw [← hoS.1.commutatorProd_eq_one, map_commutatorProd]
  have hA' : ∀ s χ, abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
      χ ^ 2 = 1 := fun s χ hχ => hA χ ⟨by
    have := hχ.1
    rwa [← mul_one (Φ s), abelianRep_mem_movedRestrictions_mul_iff hp fun ρ => hΦ.map_reducible s]
      at this, hχ.2⟩
  obtain rfl := hr₂'.eq hr₂
  refine ⟨o₁, o₂, oS, ho₁, ho₂, hoS, ?_⟩
  rw [← intersectionNumber_eq_of_meetCleanly hΦ c x₁ x₂ hp hj₁ hj₂ hj (fun s _ χ hχ =>
    meetCleanly_movedRestrictions_of_sq_eq_one hΦ s x₁ x₂ hp hj₁ hj₂ hj (hA' s χ hχ) hχ) hr₁ hr₁'
    hr₂ ht ht']
  refine (congrArg (fun s => s / 2 - _) (finsum_mem_eq_zero_of_forall_eq_zero
    fun χ hχ => (hJ χ hχ).2.eq_zero_of_sq_eq_one hΦ hp hR hj₁ hj₂ x₁ x₂ (hA' 1 χ hχ))).trans ?_
  simp

end ComparisonTheorems.Walker

end
