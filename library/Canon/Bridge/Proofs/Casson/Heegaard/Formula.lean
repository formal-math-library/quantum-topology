import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Number
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingExists
import Canon.Bridge.Proofs.Casson.Heegaard.Sign.PointSign
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Lemmas.Manifold.IntersectionIsotopy
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Canon.Other.Proofs.Manifold.Casson.Heegaard.Proofs

/-!
# The count of a Heegaard splitting

For a marking with the words of a marking of the other part of the library the intersection number of the locus
of the second handlebody and that of the first is, up to the sign `(-1) ^ g`, twice the Casson
invariant.  The surface is oriented as the boundary of the first handlebody, and the locus of the
second one is moved into transverse position.

## Main results

* `Casson.HeegaardSign.exists_transverse_isotopy_snd`
* `Casson.HeegaardSign.neg_one_pow_mul_intersectionNumber_eq`
-/

noncomputable section

open Matrix SU2Rep Casson.IsCassonOrientation
open Casson.HeegaardLift Casson.HeegaardLocus
open Canon.CassonHeegaard (IsSplittingPair homologyMatrix)
open scoped Manifold ContDiff

namespace Casson.HeegaardSign

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
  {a b : Fin g → Γ} {c₁ : FreeGroupBasis (Fin g) G₁} {c₂ : FreeGroupBasis (Fin g) G₂}
  {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}

/-- A map onto whose target the words of generators are onto is surjective. -/
theorem surjective_of_surjective_lift_generatorWords
    (h : Function.Surjective (FreeGroup.lift (generatorWords a b c₁ j₁))) :
    Function.Surjective j₁ := by
  intro y
  obtain ⟨w, hw⟩ := h (c₁.repr y)
  refine ⟨FreeGroup.lift (letters a b) w, c₁.repr.injective ?_⟩
  rw [← hw]
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    (((c₁.repr : G₁ →* FreeGroup (Fin g)).comp j₁).comp (FreeGroup.lift (letters a b)))
    (FreeGroup.lift (generatorWords a b c₁ j₁)) fun k => by simp [generatorWords]) w

variable [HasTraceCharts Γ (6 * g - 6)] [HasTraceCharts G₁ (3 * g - 3)]
  [HasTraceCharts G₂ (3 * g - 3)] (hab : IsStandardGenerators a b)
  (hp : IsSplittingPair (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂))
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
  (hr₁ : ∀ x, RepSpace.IsRestriction j₁ x.1 (r₁ x).1)
  (hr₂ : ∀ x, RepSpace.IsRestriction j₂ x.1 (r₂ x).1)
  {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
  {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
  {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
  (ho : IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
    IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂))
  (hoS : IsSymplecticOrientation a b oS)

include hr₁ hr₂ in
/-- **The two loci change places.**  The intersection number of the moved locus of the second
handlebody and that of the first is `(-1) ^ (g + 1)` times the one of the locus of the first, moved
by the inverse, and that of the second. -/
theorem intersectionNumber_eq_neg_one_pow_mul (c : FreeGroupBasis (Fin g) G₁)
    {ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ) :
    Manifold.intersectionNumber o₂ o₁ oS (ψ 1 ∘ r₂) r₁ =
      (-1) ^ (g + 1) * Manifold.intersectionNumber o₁ o₂ oS ((ψ 1).symm ∘ r₁) r₂ := by
  rw [hψ.intersectionNumber_comp o₂ o₁ oS
    ((contMDiff_of_isRestriction hr₂).mdifferentiable (by simp))
    ((contMDiff_of_isRestriction hr₁).mdifferentiable (by simp)), finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : IsEmpty (irreducibleLocus G₁) := ⟨fun x => by
      obtain ⟨u, -⟩ := surjective_handlebodyClass c x
      exact absurd (two_le_of_isIrreducibleTuple u.2) (by norm_num)⟩
    rw [Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ isEmptyElim, mul_zero, mul_zero]
  · refine congrArg (· * _) (neg_one_pow_congr ?_)
    rw [show 3 * g - 3 = 3 * (g - 1) by omega, show g + 1 = g - 1 + 2 by omega]
    simp [parity_simps]

include hab hp hr₁ hr₂ ho hoS

/-- Some compactly supported isotopy of the locus of the surface makes the locus of the second
handlebody transverse to that of the first. -/
theorem exists_transverse_isotopy_snd :
    ∃ ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ,
      Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
        Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₂) r₁ := by
  have : T2Space (RepSpace Γ) := t2Space_repSpace
  obtain ⟨ψ, hψ, ht⟩ := exists_transverse_isotopy_loci hab hp hr₁ hr₂ ho hoS
  exact ⟨fun t => (ψ t).symm, hψ.symm, (Manifold.transverse_diffeomorph_comp_iff (ψ 1)
    ((contMDiff_of_isRestriction hr₁).mdifferentiable (by simp))
    ((contMDiff_of_isRestriction hr₂).mdifferentiable (by simp))).1 ht⟩

/-- A transverse isotopy and the count: twice the invariant of any count of the pair. -/
theorem neg_one_pow_mul_intersectionNumber_eq {k : ℤ}
    (hdet : 0 < (homologyMatrix (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂)).det)
    (hk : ∀ Φ n, Canon.CassonHeegaard.IsEquivariantIsotopy Φ →
      Canon.CassonHeegaard.HasIntersectionNumber (generatorWords a b c₁ j₁)
        (generatorWords a b c₂ j₂) Φ n → k = (-1) ^ g * n)
    {ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₂) r₁) :
    (-1) ^ g * Manifold.intersectionNumber o₂ o₁ oS (ψ 1 ∘ r₂) r₁ = k := by
  have : T2Space (RepSpace Γ) := t2Space_repSpace
  obtain ⟨Φ, hΦ⟩ := exists_hasIntersectionNumber_intersectionNumber hab hp hr₁ hr₂ ho hoS hψ.symm
    ((Manifold.transverse_diffeomorph_comp_iff (ψ 1)
      ((contMDiff_of_isRestriction hr₂).mdifferentiable (by simp))
      ((contMDiff_of_isRestriction hr₁).mdifferentiable (by simp))).1 ht)
  have h := hk Φ _ hΦ.2.1 hΦ
  rw [Int.sign_eq_one_of_pos hdet, one_mul] at h
  rw [h, intersectionNumber_eq_neg_one_pow_mul hr₁ hr₂ c₁ hψ]

end Casson.HeegaardSign

end
