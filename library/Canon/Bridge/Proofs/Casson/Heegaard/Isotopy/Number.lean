/-
The intersection number of the loci of a splitting as an intersection number of tuples.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Count
import Canon.Bridge.Proofs.Casson.Heegaard.Sign.PointSign

/-!
# Intersection numbers of the loci of a splitting

Let the handlebodies of a splitting be oriented by free bases, or both by the reversals, and the
surface by the symplectic form.  Then some compactly supported isotopy of the locus of the surface
makes the loci of the splitting transverse, and the intersection number after every such isotopy is
an intersection number of tuples, times the sign of homology and `(-1) ^ (g + 1)`.

## Main results

* `Casson.HeegaardLift.exists_transverse_isotopy_loci`
* `Casson.HeegaardLift.exists_hasIntersectionNumber_intersectionNumber`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open SU2Rep HeegaardLocus Casson.IsCassonOrientation
open Canon.CassonHeegaard (SUTwoTuple IsIrreducibleTuple IsSplittingPair surfaceRepresentations
  conjugate restriction IsEquivariantIsotopy HasLocalSign HasIntersectionNumber homologyMatrix)

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {g : ℕ} {a b : Fin g → Γ}
  [HasTraceCharts Γ (6 * g - 6)] [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]

variable (hab : IsStandardGenerators a b) {c₁ : FreeGroupBasis (Fin g) G₁}
  {c₂ : FreeGroupBasis (Fin g) G₂} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
  {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
  {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
  {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
  (hp : IsSplittingPair (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂))
  (hr₁ : ∀ x, RepSpace.IsRestriction j₁ x.1 (r₁ x).1)
  (hr₂ : ∀ x, RepSpace.IsRestriction j₂ x.1 (r₂ x).1)
  (ho : IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
    IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂))
  (hoS : IsSymplecticOrientation a b oS)
include hab hp hr₁ hr₂ ho hoS

/-- Some compactly supported isotopy of the locus of the surface makes the two loci transverse. -/
theorem exists_transverse_isotopy_loci :
    ∃ ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ,
      Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
        Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂ := by
  obtain ⟨ψ, Φ, k, hΦ, hψ, ⟨-, -, -, R, s, hR, hex, -⟩, hq⟩ :=
    (isClassMap_surfaceClass hab).exists_isotopy_hasIntersectionNumber hp
  refine ⟨ψ, hψ, fun A B hAB => ?_⟩
  obtain ⟨u, rfl⟩ := surjective_handlebodyClass c₁ A
  obtain ⟨v, rfl⟩ := surjective_handlebodyClass c₂ B
  change ψ 1 (r₁ (handlebodyClass c₁ u)) = r₂ (handlebodyClass c₂ v) at hAB
  rw [apply_handlebodyClass hab c₁ hp.handlebodyImage_left_subset hr₁,
    apply_handlebodyClass hab c₂ hp.handlebodyImage_right_subset hr₂, hq] at hAB
  obtain ⟨l, hl⟩ := ((isClassMap_surfaceClass hab).eq_iff _ _).1 hAB.symm
  have he : Φ 1 (restriction (generatorWords a b c₁ j₁) u.1) =
      restriction (generatorWords a b c₂ j₂) (conjugate l v.1) :=
    (Eq.trans (Canon.CassonHeegaard.wordMap_conjugate _ l v.1) hl).symm
  obtain ⟨p, ⟨hp', m, hm₁, hm₂⟩, -⟩ := hex u.1 (conjugate l v.1) u.2 (v.2.conj l) he
  obtain ⟨hpu, hpv, hps⟩ := hR p hp'
  have e₁ : handlebodyClass c₁ ⟨p.1, hpu⟩ = handlebodyClass c₁ u :=
    handlebodyClass_eq_of_conjugate c₁ ⟨p.1, hpu⟩ u m hm₁
  let v' : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} := ⟨conjugate l v.1, v.2.conj l⟩
  have e₂ : handlebodyClass c₂ ⟨p.2, hpv⟩ = handlebodyClass c₂ v :=
    (handlebodyClass_eq_of_conjugate c₂ ⟨p.2, hpv⟩ v' m hm₂).trans
      (handlebodyClass_eq_of_conjugate c₂ v v' l rfl).symm
  have h := HeegaardSign.intersectionSign_eq_of_hasLocalSign hab hp hr₁ hr₂ ho hoS hΦ
    (ψ 1).contMDiff hq (u := ⟨p.1, hpu⟩) (v := ⟨p.2, hpv⟩) hps.1 hps
  rw [e₁, e₂] at h
  by_contra hsurj
  rw [Manifold.intersectionSign_of_not_bijective fun hb => hsurj hb.2] at h
  obtain ⟨-, -, A', B', N', -, -, -, -, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := hps <;>
    exact absurd h.symm (by simp [e])

/-- The intersection number of the loci after a transverse compactly supported isotopy is an
intersection number of tuples, times the sign of homology and `(-1) ^ (g + 1)`. -/
theorem exists_hasIntersectionNumber_intersectionNumber
    {ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂) :
    ∃ Φ, HasIntersectionNumber (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂) Φ
      ((homologyMatrix (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂)).det.sign *
        ((-1) ^ (g + 1) * Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂)) := by
  obtain ⟨Φ, hΦ, hq, hnum⟩ := exists_hasIntersectionNumber_loci hab hp hr₁ hr₂ hψ ht
  refine ⟨Φ, hnum (fun p => Manifold.intersectionSign o₁ o₂ oS (ψ 1 ∘ r₁) r₂ p.1 p.2) _
    (fun p hne => Manifold.intersectionSign_of_ne hne) fun u v hu hv he => ?_⟩
  obtain ⟨s, hs⟩ := HeegaardSign.exists_hasLocalSign_of_transverse hab hp hr₁ hr₂ ho hoS hΦ
    (ψ 1).contMDiff hq (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he ht
  rw [HeegaardSign.intersectionSign_eq_of_hasLocalSign hab hp hr₁ hr₂ ho hoS hΦ
      (ψ 1).contMDiff hq (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he hs, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨g + 1, rfl⟩, one_mul]
  exact hs

end Casson.HeegaardLift

end
